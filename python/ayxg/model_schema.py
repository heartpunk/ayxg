"""Read and write typed model records in AYXG's indexed DAG-CBOR format.

Schemas are frozen dataclasses with resolved type annotations. A field may
declare an alternate wire name with ``metadata={"alias": "wire_name"}``.
Record variants use a shared field with a distinct one-value ``Literal`` in
each arm. ``TermSort`` uses its compact artifact map, and
``Annotated[TypedExpr, sort]`` checks an expression's sort.
The key ``$expr`` is reserved by the underlying artifact format.

Use ``bind_lean`` on the description exported by a Lean declaration to build
its Python types in memory. Lean remains responsible for proof-only invariants.
"""
from __future__ import annotations

import json
import keyword
import re
from collections.abc import Callable, Hashable, Mapping
from collections.abc import Set as AbstractSet
from dataclasses import Field, dataclass, field, fields, is_dataclass, make_dataclass
from dataclasses import replace as replace_dataclass
from functools import cache, cached_property, lru_cache, reduce
from itertools import repeat
from operator import or_
from os import PathLike, replace
from pathlib import Path
from tempfile import NamedTemporaryFile
from types import MappingProxyType, UnionType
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
from unicodedata import normalize

from . import cbor_codec
from .expr import Declaration, TermSort, TypedExpr

T = TypeVar("T")
_SCALARS = (bool, int, float, str, bytes, type(None))


@dataclass(frozen=True)
class _Unsigned:
    width: int | None = None


@dataclass(frozen=True)
class _ExpressionLayout:
    sort: TermSort | None
    context: tuple[Declaration, ...] | None


@dataclass(frozen=True)
class LeanSchema:
    """In-memory model types from one Lean description."""

    root: Any
    types: Mapping[str, Any]
    _short_names: Mapping[str, Any] = field(repr=False)
    _specializations: Mapping[str, tuple[Any, ...]] = field(repr=False)
    _layout_types: Mapping[tuple[Hashable, str | None], Any] = field(repr=False)

    def __getattr__(self, name: str) -> Any:
        try:
            return self._short_names[name]
        except KeyError:
            raise AttributeError(name) from None

    def specializations(self, name: str) -> tuple[Any, ...]:
        """Return the bound types for a qualified declaration or constructor name."""
        return self._specializations[name]

    def type_for(self, layout: Mapping[str, Any], tag: str | None = None) -> Any:
        """Resolve an exact layout, optionally selecting one sum constructor."""
        return self._layout_types[_layout_key(layout), tag]


_LEAN_LEAVES = {
    "nat": Annotated[int, _Unsigned()], "int": int, "bool": bool, "text": str,
    "bytes": bytes, "float": float, "null": type(None), "sort": TermSort,
    "declaration": Declaration,
}


def _python_name(name: str) -> str:
    name = re.sub(r"\W", "_", normalize("NFKC", name))
    if not name.isidentifier() or name.startswith("_"):
        name = "field_" + name
    if not name.isidentifier():
        name = "field"
    return name + "_" if keyword.iskeyword(name) else name


def _description_object(value: object, required: AbstractSet[str], optional: AbstractSet[str] = frozenset()) -> Mapping[str, Any]:
    if not isinstance(value, Mapping) or not required <= value.keys() <= required | optional:
        raise ValueError(f"Lean description requires fields {sorted(required)!r}")
    return value


def _description_name(value: object) -> str:
    if type(value) is not str or not value:
        raise ValueError("Lean description name must be nonempty text")
    return value


def _json_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate key in Lean description")
    return result


def _layout_key(value: object) -> Hashable:
    if isinstance(value, Mapping):
        return frozenset((key, _layout_key(item)) for key, item in value.items())
    if type(value) is list:
        return tuple(map(_layout_key, value))
    if type(value) in (str, int, bool, type(None)):
        return (type(value), value)
    raise ValueError("invalid value in Lean layout")


def _layout_at(value: Any, declarations: list[dict[str, Any]] | None) -> Any:
    if isinstance(value, Mapping):
        result = {key: _layout_at(child, declarations) for key, child in value.items()}
        if result.get("kind") == "expr" and result["context"] is None:
            result["context"] = declarations
        return result
    if type(value) is list:
        return [_layout_at(child, declarations) for child in value]
    return value


def bind_lean(
    description: str | Mapping[str, Any], *,
    describe_at: Callable[[list[dict[str, Any]]], Mapping[str, Any]] | None = None,
) -> LeanSchema:
    """Bind a JSON string or mapping returned by a Lean schema export.

    The root type is available as ``schema.root``. Unambiguous qualified names
    index ``schema.types`` and unique short names are also schema attributes.
    Use ``schema.specializations(name)`` to obtain every type for a declaration.

    A contextual description requires ``describe_at``, which supplies the
    fixed Lean layout at the saved declarations. Each distinct context is
    checked against the bound layout before reading or writing its values.
    """
    if isinstance(description, str):
        description = json.loads(description, object_pairs_hook=_json_object)
    qualified_names: dict[str, list[Any]] = {}
    short_names: dict[str, list[Any]] = {}
    layout_types: dict[tuple[Hashable, str | None], Any] = {}

    def register(layout: Hashable, name: str, short: str, annotation: Any, tag: str | None = None) -> Any:
        if (layout, tag) in layout_types:
            raise ValueError(f"duplicate Lean type or constructor name {name!r}")
        layout_types[layout, tag] = annotation
        qualified_names.setdefault(name, []).append(annotation)
        short_names.setdefault(short, []).append(annotation)
        return annotation

    def record(short: str, raw_fields: object, context: str | None = None,
               tag: tuple[str, str] | None = None) -> type:
        if type(raw_fields) is not list:
            raise ValueError("Lean record fields must be an array")
        declared = []
        wire_names = set()
        python_names = set()
        context_attribute = None
        for entry in raw_fields:
            entry = _description_object(entry, {"name", "layout"})
            wire = _description_name(entry["name"])
            if wire in wire_names or wire == "$expr" or (tag is not None and wire == tag[0]):
                raise ValueError(f"duplicate or reserved Lean field {wire!r}")
            wire_names.add(wire)
            base = attr = _python_name(wire)
            suffix = 2
            while attr in python_names:
                attr = f"{base}_{suffix}"
                suffix += 1
            python_names.add(attr)
            annotation = derive(entry["layout"])
            declared.append((attr, annotation, field(metadata={"alias": wire})))
            if wire == context:
                if annotation != tuple[Declaration, ...]:
                    raise ValueError("Lean context field must contain a declaration list")
                context_attribute = attr
        if tag is not None:
            wire, value = tag
            attr = _python_name(wire)
            while attr in python_names:
                attr += "_"
            declared.append((attr, Literal[value], field(default=value, init=False, metadata={"alias": wire})))
        namespace = {"__module__": __name__, "_ayxg_lean_bound": True}
        if context is not None:
            if context_attribute is None:
                raise ValueError(f"Lean context field {context!r} is absent")
            namespace["_ayxg_context_field"] = context_attribute
        return make_dataclass(short, declared, namespace=namespace, frozen=True)

    def derive(raw: object) -> Any:
        if not isinstance(raw, Mapping) or type(kind := raw.get("kind")) is not str:
            raise ValueError("invalid Lean type description")
        if kind in _LEAN_LEAVES:
            _description_object(raw, {"kind"})
            return _LEAN_LEAVES[kind]
        if kind == "bv":
            width = _description_object(raw, {"kind", "width"})["width"]
            if type(width) is not int or width < 0:
                raise ValueError("Lean bit-vector width must be a natural number")
            return Annotated[int, _Unsigned(width)]
        if kind == "expr":
            expression = _description_object(raw, {"kind", "sort", "context"})
            sort = expression["sort"]
            context = expression["context"]
            if context is None and "context_field" not in description:
                raise ValueError("Lean expression requires a saved context field")
            if context is not None and type(context) is not list:
                raise ValueError("Lean expression context must be a declaration list")
            return Annotated[TypedExpr, _ExpressionLayout(
                None if sort is None else TermSort.from_data(sort),
                None if context is None else tuple(Declaration.from_data(decl) for decl in context),
            )]
        if kind in ("option", "list"):
            item = derive(_description_object(raw, {"kind", "item"})["item"])
            if kind == "list":
                return tuple[item, ...]
            if item is type(None) or (get_origin(item) in (Union, UnionType) and type(None) in get_args(item)):
                raise ValueError("Lean options must have a distinguishable non-null item")
            return item | None
        if kind == "pair":
            items = _description_object(raw, {"kind", "items"})["items"]
            if type(items) is not list or len(items) != 2:
                raise ValueError("Lean pair description needs two items")
            return tuple[derive(items[0]), derive(items[1])]
        if kind == "record":
            _description_object(raw, {"kind", "name", "fields"}, {"context_field"})
        elif kind == "sum":
            _description_object(raw, {"kind", "name", "discriminator", "cases"})
        else:
            raise ValueError(f"unsupported Lean type description {kind!r}")
        name = _description_name(raw["name"])
        key = _layout_key(raw)
        if (key, None) in layout_types:
            return layout_types[key, None]
        short = _python_name(name.rsplit(".", 1)[-1])
        if kind == "record":
            context = _description_name(raw["context_field"]) if "context_field" in raw else None
            if context is not None and raw is not description:
                raise ValueError("Lean context field belongs on the root record")
            return register(key, name, short, record(short, raw["fields"], context))
        discriminator = _description_name(raw["discriminator"])
        cases = raw["cases"]
        if discriminator == "$expr" or type(cases) is not list or not cases:
            raise ValueError("invalid Lean sum discriminator or cases")
        variants = []
        for entry in cases:
            entry = _description_object(entry, {"tag", "fields"})
            tag = _description_name(entry["tag"])
            case_short = short + "".join(word[:1].upper() + word[1:] for word in _python_name(tag).split("_"))
            variants.append(register(key, f"{name}.{tag}", case_short,
                                     record(case_short, entry["fields"], tag=(discriminator, tag)), tag))
        return register(key, name, short, reduce(or_, variants))

    if not isinstance(description, Mapping) or description.get("kind") not in ("record", "sum"):
        raise ValueError("Lean model description must name a record or sum")
    try:
        root = derive(description)
    except RecursionError as error:
        raise ValueError("recursive Lean layout") from error
    _validate_model(root)
    if "context_field" in description:
        if describe_at is None:
            raise ValueError("contextual Lean model requires a layout provider for its declared context")
        template = _layout_at(description, None)
        del template["context_field"]

        @lru_cache(maxsize=32)
        def check_context(declarations: tuple[Declaration, ...]) -> None:
            values = [decl.to_data() for decl in declarations]
            expected = _layout_key(_layout_at(template, values))
            if _layout_key(describe_at(values)) != expected:
                raise ValueError("Lean model layout differs at the declared context")

        root._ayxg_check_context = staticmethod(check_context)
    types = {name: values[0] for name, values in qualified_names.items() if len(values) == 1}
    names = {key: values[0] for key, values in short_names.items() if len(values) == 1}
    specializations = {name: tuple(values) for name, values in qualified_names.items()}
    return LeanSchema(root, MappingProxyType(types), MappingProxyType(names),
                      MappingProxyType(specializations), MappingProxyType(layout_types))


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
        return (get_args(annotation)[0],)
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
        if len(args) == 2 and args[0] is int and isinstance(args[1], _Unsigned):
            return
        if len(args) != 2 or args[0] is not TypedExpr or not isinstance(args[1], (TermSort, _ExpressionLayout)):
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
    if get_origin(model_type) not in (Union, UnionType):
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


@dataclass(eq=False)
class _LexicalScope:
    declarations: tuple[Declaration, ...]

    @cached_property
    def names(self) -> dict[str, int]:
        positions: dict[str, int] = {}
        for index, decl in enumerate(self.declarations):
            positions.setdefault(decl.name, index)
        return positions


class _ArtifactScope:
    """An artifact has one root scope. Parallel let bodies extend it locally."""

    def __init__(self, declarations: tuple[Declaration, ...] | None = None):
        self.root = None if declarations is None else _LexicalScope(declarations)
        self.scopes: dict[tuple[Declaration, ...], _LexicalScope] = {}
        self.nodes: dict[tuple[int, _LexicalScope], TypedExpr] = {}

    def canonical_root(self, root: TypedExpr, required: tuple[Declaration, ...] | None, path: str) -> TypedExpr:
        if self.root is None:
            if required is None:
                raise ValueError(f"{path} requires a declared context")
            self.root = _LexicalScope(required)
        elif required is not None and self.root.declarations != required:
            raise ValueError(f"{path} expression context disagrees with the declared context")

        pending = [(root, self.root, None)]
        while pending:
            node, scope, children = pending.pop()
            key = id(node), scope
            if key in self.nodes:
                continue
            if node.op == "var":
                index = node.index if node.index is not None else scope.names.get(node.name)
                if index is None or index >= len(scope.declarations) or scope.declarations[index].sort != node.sort:
                    reference = node.index if node.index is not None else node.name
                    raise ValueError(f"{path} expression reference {reference!r} disagrees with the declared context")
                self.nodes[key] = node if node.index is not None else TypedExpr.at(index, node.sort)
            elif not node.args:
                self.nodes[key] = node
            elif children is None:
                children = (scope,) * len(node.args)
                if node.bindings:
                    declarations = node.bindings + scope.declarations
                    body = self.scopes.setdefault(declarations, _LexicalScope(declarations))
                    children = (*children[:-1], body)
                pending.append((node, scope, children))
                pending.extend((arg, child, None) for arg, child in zip(node.args, children, strict=True))
            else:
                args = tuple(self.nodes[id(arg), child] for arg, child in zip(node.args, children, strict=True))
                if node.op == "fp_construct":
                    sign, exponent, fraction = args
                    # Match Lean's concatenation of the three interchange fields.
                    magnitude_bits = TypedExpr.concat_all((exponent, fraction))
                    bits = TypedExpr.concat_all((sign, magnitude_bits))
                    self.nodes[key] = TypedExpr("bv_to_fp", node.sort, (bits,))
                else:
                    self.nodes[key] = (node if all(a is b for a, b in zip(args, node.args, strict=True))
                                       else replace_dataclass(node, args=args))
        return self.nodes[id(root), self.root]

    def normalized_root(self, root: TypedExpr) -> TypedExpr:
        return root if self.root is None else self.nodes.get((id(root), self.root), root)


def _same_field(left: Any, right: Any, scope: _ArtifactScope) -> bool:
    if left is right:
        return True
    if type(left) is not type(right):
        return False
    if isinstance(left, TypedExpr):
        return scope.normalized_root(left) is right
    if type(left) is list:
        return len(left) == len(right) and all(_same_field(a, b, scope) for a, b in zip(left, right))
    if type(left) is dict:
        return left.keys() == right.keys() and all(_same_field(item, right[key], scope) for key, item in left.items())
    if type(left) is float:
        return left.hex() == right.hex()
    return left == right


def _convert_record(value: Any, annotation: type, decode: bool, path: str, scope: _ArtifactScope) -> Any:
    layout = _record(annotation)
    if not decode:
        if type(value) is not annotation:
            raise ValueError(f"{path} must be {annotation.__name__}")
        return {key: _convert(getattr(value, item.name), child, False, f"{path}.{key}", scope)
                for key, item, child in layout}
    if type(value) is not dict:
        raise ValueError(f"{path} must be a record")
    expected = {key for key, _, _ in layout}
    if value.keys() != expected:
        missing, unknown = expected - value.keys(), value.keys() - expected
        raise ValueError(f"{path} fields disagree with schema: missing {sorted(missing)!r}, unknown {sorted(unknown)!r}")
    arguments = {}
    for key, item, child in layout:
        converted = _convert(value[key], child, True, f"{path}.{key}", scope)
        if item.init:
            arguments[item.name] = converted
    return annotation(**arguments)


def _convert(value: Any, annotation: Any, decode: bool, path: str, scope: _ArtifactScope) -> Any:
    origin, args = get_origin(annotation), get_args(annotation)
    if origin in (Union, UnionType):
        return _convert(value, _branch(value, annotation, decode, path), decode, path, scope)
    if annotation is TermSort:
        if decode:
            return TermSort.from_data(value, path)
        if type(value) is not TermSort:
            raise ValueError(f"{path} must be a TermSort")
        return value.to_data()
    if origin is Annotated and args[0] is int:
        width = args[1].width
        if type(value) is not int or value < 0 or (width is not None and value.bit_length() > width):
            raise ValueError(f"{path} must be a natural number within its declared width")
        return value
    if annotation is TypedExpr or origin is Annotated:
        layout = args[1] if args else None
        sort = layout.sort if isinstance(layout, _ExpressionLayout) else layout
        if not isinstance(value, TypedExpr) or (sort is not None and value.sort != sort):
            raise ValueError(f"{path} must be a typed expression of the declared sort")
        return scope.canonical_root(value, layout.context, path) if isinstance(layout, _ExpressionLayout) else value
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
        return {key: _convert(item, args[1], decode, f"{path}[{key!r}]", scope) for key, item in value.items()}
    if origin in (list, tuple):
        if type(value) is not (list if decode else origin):
            raise ValueError(f"{path} must be a {'list' if decode else origin.__name__}")
        if origin is list or len(args) == 2 and args[1] is Ellipsis:
            item_types = repeat(args[0], len(value))
        else:
            if len(value) != len(args):
                raise ValueError(f"{path} must have {len(args)} elements")
            item_types = args
        converted = [_convert(item, child, decode, f"{path}[{i}]", scope)
                     for i, (item, child) in enumerate(zip(value, item_types, strict=True))]
        return tuple(converted) if decode and origin is tuple else converted
    return _convert_record(value, annotation, decode, path, scope)


@cache
def _declared_expression_contexts(annotation: Any) -> frozenset[tuple[Declaration, ...] | None]:
    origin = get_origin(annotation)
    if origin is Annotated:
        _, *metadata = get_args(annotation)
        return frozenset(item.context for item in metadata if isinstance(item, _ExpressionLayout))
    if origin in (Union, UnionType, list, tuple, dict):
        children = get_args(annotation)
    elif getattr(annotation, "_ayxg_lean_bound", False):
        children = (child for _, _, child in _record(annotation))
    else:
        return frozenset()
    return frozenset(context for child in children for context in _declared_expression_contexts(child))


def _artifact_scope(model_type: type, value: Any, decode: bool) -> _ArtifactScope:
    context_field = getattr(model_type, "_ayxg_context_field", None)
    if context_field is None:
        contexts = _declared_expression_contexts(model_type)
        return _ArtifactScope(next(iter(contexts)) if len(contexts) == 1 else None)
    if decode:
        wire, _, annotation = next(entry for entry in _record(model_type) if entry[1].name == context_field)
        if type(value) is not dict or wire not in value:
            raise ValueError(f"missing declared context field {wire!r}")
        declarations = _convert(value[wire], annotation, True, wire, _ArtifactScope())
    else:
        declarations = getattr(value, context_field)
        if type(declarations) is not tuple or any(type(decl) is not Declaration for decl in declarations):
            raise ValueError(f"{context_field} must be a tuple of declarations")
    model_type._ayxg_check_context(declarations)
    return _ArtifactScope(declarations)


def dumps(model: object) -> bytes:
    """Encode a frozen dataclass instance using its declared schema."""
    model_type = type(model)
    _validate_model(model_type)
    scope = _artifact_scope(model_type, model, False)
    payload = _convert(model, model_type, False, model_type.__name__, scope)
    return cbor_codec.dumps(payload)


def loads(data: bytes, model_type: type[T]) -> T:
    """Read a DAG-CBOR block as an instance of the declared frozen dataclass."""
    _validate_model(model_type)
    types = get_args(model_type) if get_origin(model_type) in (Union, UnionType) else (model_type,)
    if all(getattr(arm, "_ayxg_lean_bound", False) for arm in types):
        payload, roots = cbor_codec._model_payload(data)
    else:
        payload, roots = cbor_codec.loads(data), ()
    name = getattr(model_type, "__name__", str(model_type))
    scope = _artifact_scope(model_type, payload, True)
    model = _convert(payload, model_type, True, name, scope)
    for index, root in enumerate(roots):
        context = () if scope.root is None else None
        scope.canonical_root(root, context, f"{name} root {index}")
    if not _same_field(payload, _convert(model, model_type, False, name, scope), scope):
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
