"""Read and write typed model records in AYXG's indexed DAG-CBOR format.

Schemas are frozen dataclasses with resolved type annotations. A field may
declare an alternate wire name with ``metadata={"alias": "wire_name"}``.
Record variants use a shared field with a distinct one-value ``Literal`` in
each arm. ``TermSort`` uses its compact artifact map, and
``Annotated[TypedExpr, sort]`` checks an expression's sort.
The key ``$expr`` is reserved by the underlying artifact format.
"""
from __future__ import annotations

from dataclasses import Field, fields, is_dataclass
from functools import cache
from itertools import repeat
from os import PathLike, replace
from pathlib import Path
from tempfile import NamedTemporaryFile
from types import UnionType
from typing import (
    Annotated,
    Any,
    Literal,
    TypeVar,
    Union,
    cast,
    get_args,
    get_origin,
    get_type_hints,
)

from . import cbor_codec
from .expr import TermSort, TypedExpr

T = TypeVar("T")
_SCALARS = (bool, int, float, str, bytes, type(None))


@cache
def _record(model_type: type) -> tuple[tuple[str, Field, Any], ...]:
    if not isinstance(model_type, type) or not is_dataclass(model_type) or not model_type.__dataclass_params__.frozen:
        raise ValueError(f"{model_type!r} must be a frozen dataclass")
    hints = get_type_hints(model_type, include_extras=True)
    layout = []
    seen = set()
    for item in fields(model_type):
        key = item.metadata.get("alias", item.name)
        if type(key) is not str or key == "$expr" or key in seen:
            raise ValueError(f"invalid or duplicate wire name {key!r} in {model_type.__name__}")
        seen.add(key)
        layout.append((key, item, hints[item.name]))
    return tuple(layout)


def _shape(annotation: Any, *, wire: bool) -> tuple[type, ...]:
    origin = get_origin(annotation)
    if annotation in _SCALARS or annotation is TypedExpr:
        return (annotation,)
    if annotation is TermSort:
        return (dict if wire else TermSort,)
    if origin is Annotated:
        return (TypedExpr,)
    if origin is Literal:
        return tuple(dict.fromkeys(type(value) for value in get_args(annotation)))
    if origin is tuple:
        return (list if wire else tuple,)
    if origin in (list, dict):
        return (origin,)
    return (dict if wire else annotation,)


def _discriminator(arms: list[Any]) -> tuple[str, dict[tuple[type, Any], Any]]:
    literals = [
        {key: (type(args[0]), args[0]) for key, _, annotation in _record(arm)
         if get_origin(annotation) is Literal and len(args := get_args(annotation)) == 1}
        for arm in arms
    ]
    candidates = []
    for key in set.intersection(*(set(arm) for arm in literals)):
        cases = dict(zip((arm[key] for arm in literals), arms, strict=True))
        if len(cases) == len(arms):
            candidates.append((key, cases))
    if len(candidates) != 1:
        raise ValueError("record union must have one shared discriminator with distinct literals")
    return candidates[0]


@cache
def _union_layout(annotation: Any) -> tuple[dict[type, Any], tuple[str, dict] | None]:
    groups: dict[type, list[Any]] = {}
    for arm in get_args(annotation):
        for shape in _shape(arm, wire=True):
            groups.setdefault(shape, []).append(arm)
    tagged = None
    shapes = {}
    for shape, arms in groups.items():
        if len(arms) == 1:
            shapes[shape] = arms[0]
        elif shape is dict and all(arm is not TermSort and is_dataclass(arm) for arm in arms):
            tagged = _discriminator(arms)
        else:
            raise ValueError(f"union alternatives have ambiguous {shape.__name__} representations")
    return shapes, tagged


def _validate(annotation: Any, seen: set[int]) -> None:
    key = id(annotation)
    if key in seen:
        return
    seen.add(key)
    origin, args = get_origin(annotation), get_args(annotation)
    if annotation in _SCALARS or annotation in (TermSort, TypedExpr):
        return
    if origin is Annotated:
        if len(args) != 2 or args[0] is not TypedExpr or not isinstance(args[1], TermSort):
            raise ValueError("only Annotated[TypedExpr, TermSort(...)] is supported")
        return
    if origin is Literal:
        if any(type(value) not in _SCALARS for value in args):
            raise ValueError("schema literals must be native scalars")
        return
    if origin in (Union, UnionType, list, tuple, dict):
        if origin is dict and (len(args) != 2 or args[0] is not str):
            raise ValueError("schema maps must have text keys")
        if origin is list and len(args) != 1:
            raise ValueError("schema lists need an element type")
        for item in args:
            if item is not Ellipsis:
                _validate(item, seen)
        if origin in (Union, UnionType):
            _union_layout(annotation)
        return
    for _, _, child in _record(annotation):
        _validate(child, seen)


@cache
def _validate_model(model_type: type) -> None:
    _record(model_type)
    _validate(model_type, set())


def _branch(value: Any, annotation: Any, decode: bool, path: str) -> Any:
    shapes, tagged = _union_layout(annotation)
    if not decode:
        for arm in get_args(annotation):
            if type(value) in _shape(arm, wire=False):
                return arm
    elif type(value) is dict and tagged is not None:
        key, cases = tagged
        if key in value:
            tag = value[key]
            if type(tag) in _SCALARS and (type(tag), tag) in cases:
                return cases[type(tag), tag]
        raise ValueError(f"{path} has a missing or invalid {key!r} discriminator")
    elif type(value) in shapes:
        return shapes[type(value)]
    raise ValueError(f"{path} does not match any union alternative")


def _same_field(left: Any, right: Any) -> bool:
    if left is right:
        return True
    if type(left) is not type(right) or isinstance(left, TypedExpr):
        return False
    if type(left) is list:
        return len(left) == len(right) and all(_same_field(a, b) for a, b in zip(left, right))
    if type(left) is dict:
        return left.keys() == right.keys() and all(_same_field(item, right[key]) for key, item in left.items())
    if type(left) is float:
        return left.hex() == right.hex()
    return left == right


def _convert_record(value: Any, annotation: type, decode: bool, path: str) -> Any:
    layout = _record(annotation)
    if not decode:
        if type(value) is not annotation:
            raise ValueError(f"{path} must be {annotation.__name__}")
        return {key: _convert(getattr(value, item.name), child, False, f"{path}.{key}")
                for key, item, child in layout}
    if type(value) is not dict:
        raise ValueError(f"{path} must be a record")
    expected = {key for key, _, _ in layout}
    if value.keys() != expected:
        missing, unknown = expected - value.keys(), value.keys() - expected
        raise ValueError(f"{path} fields disagree with schema: missing {sorted(missing)!r}, unknown {sorted(unknown)!r}")
    arguments = {}
    for key, item, child in layout:
        converted = _convert(value[key], child, True, f"{path}.{key}")
        if item.init:
            arguments[item.name] = converted
    return annotation(**arguments)


def _convert(value: Any, annotation: Any, decode: bool, path: str) -> Any:
    origin, args = get_origin(annotation), get_args(annotation)
    if origin in (Union, UnionType):
        return _convert(value, _branch(value, annotation, decode, path), decode, path)
    if annotation is TermSort:
        if decode:
            return TermSort.from_data(value, path)
        if type(value) is not TermSort:
            raise ValueError(f"{path} must be a TermSort")
        return value.to_data()
    if annotation is TypedExpr or origin is Annotated:
        if not isinstance(value, TypedExpr) or (args and value.sort != args[1]):
            raise ValueError(f"{path} must be a typed expression of the declared sort")
        return value
    if origin is Literal:
        if not any(type(value) is type(literal) and value == literal for literal in args):
            raise ValueError(f"{path} must be one of {args!r}")
        return value
    if annotation in _SCALARS:
        if type(value) is not annotation:
            raise ValueError(f"{path} must be {annotation.__name__}")
        return value
    if origin is dict:
        if type(value) is not dict or any(type(k) is not str or k == "$expr" for k in value):
            raise ValueError(f"{path} must be a text-keyed map without reserved keys")
        return {key: _convert(item, args[1], decode, f"{path}[{key!r}]") for key, item in value.items()}
    if origin in (list, tuple):
        if type(value) is not (list if decode else origin):
            raise ValueError(f"{path} must be a {'list' if decode else origin.__name__}")
        if origin is list or len(args) == 2 and args[1] is Ellipsis:
            item_types = repeat(args[0], len(value))
        else:
            if len(value) != len(args):
                raise ValueError(f"{path} must have {len(args)} elements")
            item_types = args
        converted = [_convert(item, child, decode, f"{path}[{i}]")
                     for i, (item, child) in enumerate(zip(value, item_types, strict=True))]
        return tuple(converted) if decode and origin is tuple else converted
    return _convert_record(value, annotation, decode, path)


def dumps(model: object) -> bytes:
    """Encode a frozen dataclass instance using its declared schema."""
    model_type = type(model)
    _validate_model(model_type)
    payload = _convert(model, model_type, False, model_type.__name__)
    return cbor_codec.dumps(payload)


def loads(data: bytes, model_type: type[T]) -> T:
    """Read a DAG-CBOR block as an instance of the declared frozen dataclass."""
    _validate_model(model_type)
    payload = cbor_codec.loads(data)
    name = model_type.__name__
    model = _convert(payload, model_type, True, name)
    if not _same_field(payload, _convert(model, model_type, False, name)):
        raise ValueError(f"{name} constructor changed a serialized field")
    return cast(T, model)


def dump(model: object, path: str | PathLike[str]) -> None:
    """Encode and atomically replace a DAG-CBOR model file."""
    target = Path(path)
    data = dumps(model)
    staged = None
    try:
        with NamedTemporaryFile(dir=target.parent, delete=False) as stream:
            staged = Path(stream.name)
            stream.write(data)
        replace(staged, target)
    finally:
        if staged is not None:
            staged.unlink(missing_ok=True)


def load(path: str | PathLike[str], model_type: type[T]) -> T:
    """Read a DAG-CBOR model file into the declared type."""
    return loads(Path(path).read_bytes(), model_type)
