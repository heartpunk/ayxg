"""Generate Python and Lean model types from one ordered JSON schema.

Definitions have either "fields" or "cases". A field is [name, type]. Case
objects have "tag" and "fields"; the tag is stored under "kind" on the wire.
A type is an atom, a previously defined name, ["list", type], ["option", type],
or ["expr_bv", width].
"""
from __future__ import annotations

import argparse
import json
import keyword
import re
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class _Type:
    python: str
    lean: str
    contextual: bool = False
    optional: bool = False


_ATOMS = {
    "int": _Type("int", "_root_.Int"),
    "bool": _Type("bool", "_root_.Bool"),
    "text": _Type("str", "_root_.String"),
    "bytes": _Type("bytes", "_root_.ByteArray"),
    "context": _Type("tuple[_expr.Declaration, ...]", "_root_.Ayxg.QfAbv.Ctx"),
    "decl": _Type("_expr.Declaration", "_root_.Ayxg.QfAbv.Decl"),
    "sort": _Type("_expr.TermSort", "_root_.Ayxg.QfAbv.TermSort"),
    "typed_expr": _Type("_expr.TypedExpr", "(_root_.Ayxg.QfAbv.TypedExpr Γ)", True),
    "expr_bool": _Type("_Annotated[_expr.TypedExpr, _expr.TermSort.bool()]",
                       "(_root_.Ayxg.QfAbv.Expr Γ .bool)", True),
}
_NAME = re.compile(r"[A-Z][A-Za-z0-9]*")
_FIELD = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
_TAG = re.compile(r"[a-z][a-z0-9]*(?:_[a-z0-9]+)*")
_Fields = tuple[tuple[str, _Type], ...]


@dataclass(frozen=True)
class _Definition:
    name: str
    fields: _Fields
    cases: tuple[tuple[str, _Fields], ...]

    @property
    def contextual(self) -> bool:
        fields = (fields for _, fields in self.cases) if self.cases else (self.fields,)
        return any(field.contextual for entries in fields for _, field in entries)


def _object(value: object, keys: set[str], where: str) -> dict:
    if type(value) is not dict or value.keys() != keys:
        raise ValueError(f"{where} requires exactly {', '.join(sorted(keys))}")
    return value


def _identifier(value: object, pattern: re.Pattern[str], where: str, *, python: bool = True) -> str:
    if not isinstance(value, str) or not pattern.fullmatch(value) or (python and keyword.iskeyword(value)):
        raise ValueError(f"invalid {where}: {value!r}")
    return value


def _type(value: object, known: dict[str, _Type], where: str) -> _Type:
    if isinstance(value, str) and value in known:
        return known[value]
    if type(value) is list and len(value) == 2:
        if value[0] == "expr_bv":
            width = value[1]
            if type(width) is not int or width <= 0:
                raise ValueError(f"{where}: expression width must be a positive integer")
            return _Type(f"_Annotated[_expr.TypedExpr, _expr.TermSort.bv({width})]",
                         f"(_root_.Ayxg.QfAbv.Expr Γ (.bv {width}))", True)
        if value[0] not in ("list", "option"):
            raise ValueError(f"{where}: unknown type constructor {value[0]!r}")
        item = _type(value[1], known, where)
        if value[0] == "list":
            return _Type(f"tuple[{item.python}, ...]", f"(_root_.Array {item.lean})", item.contextual)
        if item.optional:
            raise ValueError(f"{where}: nested options have no distinct null representation")
        return _Type(f"({item.python} | None)", f"(_root_.Option {item.lean})", item.contextual, True)
    raise ValueError(f"{where}: unknown type {value!r}; named references must be defined earlier")


def _fields(value: object, known: dict[str, _Type], where: str, *, case: bool = False) -> _Fields:
    if type(value) is not list:
        raise ValueError(f"{where}: fields must be an ordered array")
    fields = {}
    for item in value:
        if type(item) is not list or len(item) != 2:
            raise ValueError(f"{where}: expected a [name, type] field")
        name = _identifier(item[0], _FIELD, f"{where} field name")
        if name in fields or (case and name == "kind"):
            raise ValueError(f"{where}: duplicate or reserved field {name!r}")
        fields[name] = _type(item[1], known, f"{where}.{name}")
    return tuple(fields.items())


def _arm_name(name: str, tag: str) -> str:
    return name + "".join(word[0].upper() + word[1:] for word in tag.split("_"))


def _schema(value: object) -> tuple[str, list[_Definition]]:
    obj = _object(value, {"name", "types"}, "schema")
    name = _identifier(obj["name"], _NAME, "schema name")
    if type(obj["types"]) is not list or not obj["types"]:
        raise ValueError("schema types must be a nonempty ordered array")

    known = dict(_ATOMS)
    python_names: set[str] = set()
    definitions = []
    for raw in obj["types"]:
        if type(raw) is not dict or set(raw) not in ({"name", "fields"}, {"name", "cases"}):
            raise ValueError("each definition requires a name and either fields or cases")
        current = _identifier(raw["name"], _NAME, "type name")
        fields = ()
        cases = {}
        names = {current}
        if "fields" in raw:
            fields = _fields(raw["fields"], known, current)
        else:
            if type(raw["cases"]) is not list or len(raw["cases"]) < 2:
                raise ValueError(f"{current}: a sum requires at least two cases")
            for raw_case in raw["cases"]:
                arm = _object(raw_case, {"tag", "fields"}, f"{current} case")
                tag = _identifier(arm["tag"], _TAG, f"{current} case tag", python=False)
                arm_name = _arm_name(current, tag)
                if tag in cases or arm_name in names:
                    raise ValueError(f"{current}: duplicate case or generated case name {tag!r}")
                names.add(arm_name)
                cases[tag] = _fields(arm["fields"], known, f"{current}.{tag}", case=True)
        if names & python_names:
            raise ValueError(f"duplicate generated type names: {', '.join(sorted(names & python_names))}")
        python_names.update(names)
        definition = _Definition(current, fields, tuple(cases.items()))
        definitions.append(definition)
        lean = f"({current} Γ)" if definition.contextual else current
        known[current] = _Type(current, lean, definition.contextual)
    return name, definitions


def _python_record(name: str, fields: _Fields, tag: str | None = None) -> list[str]:
    body = [f"    {name}: {field.python}" for name, field in fields]
    if tag is not None:
        body.append(f"    kind: _Literal[{tag!r}] = _dc.field(init=False, default={tag!r})")
    return ["@_dc.dataclass(frozen=True)", f"class {name}:", *(body or ["    pass"])]


def _render_python(name: str, definitions: list[_Definition]) -> str:
    parts = [
        [f'"""Generated model types for {name}."""',
         "from __future__ import annotations", "",
         "import dataclasses as _dc", "from typing import Annotated as _Annotated, Literal as _Literal",
         "", "from ayxg import expr as _expr"],
    ]
    for definition in definitions:
        if not definition.cases:
            parts.append(_python_record(definition.name, definition.fields))
            continue
        names = []
        for tag, fields in definition.cases:
            arm_name = _arm_name(definition.name, tag)
            names.append(arm_name)
            parts.append(_python_record(arm_name, fields, tag))
        parts.append([f"{definition.name} = {' | '.join(names)}"])
    return "\n\n\n".join("\n".join(part) for part in parts) + "\n"


def _render_lean(name: str, definitions: list[_Definition]) -> str:
    parts = [f"/- Generated model types for {name}. -/\nimport Ayxg.Storage.ModelSchema\n\nnamespace {name}"]
    for definition in definitions:
        kind = "inductive" if definition.cases else "structure"
        context = " (Γ : _root_.Ayxg.QfAbv.Ctx)" if definition.contextual else ""
        lines = [f"{kind} {definition.name}{context} where"]
        if definition.cases:
            for tag, fields in definition.cases:
                binders = "".join(f" («{key}» : {field.lean})" for key, field in fields)
                lines.append(f"  | «{tag}»{binders}")
        else:
            lines.extend(f"  «{key}» : {field.lean}" for key, field in definition.fields)
        lines.append("  deriving _root_.Ayxg.Storage.ModelSchema.Schema")
        context_fields = [key for key, field in definition.fields if field is _ATOMS["context"]]
        if definition.contextual and len(context_fields) == 1:
            key, = context_fields
            lines.extend(["", f"def {definition.name}.contextField : _root_.String := {json.dumps(key)}"])
        parts.append("\n".join(lines))
    return "\n\n".join([*parts, f"end {name}"]) + "\n"


def generate(schema: object) -> tuple[str, str]:
    """Return Python and Lean source text for a decoded JSON schema."""
    name, definitions = _schema(schema)
    return _render_python(name, definitions), _render_lean(name, definitions)


def _json_object(items: list[tuple[str, object]]) -> dict[str, object]:
    result = dict(items)
    if len(result) != len(items):
        raise ValueError("duplicate JSON key in schema")
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("schema", type=Path)
    parser.add_argument("--python", required=True, type=Path)
    parser.add_argument("--lean", required=True, type=Path)
    args = parser.parse_args()
    try:
        if len({path.resolve() for path in (args.schema, args.python, args.lean)}) != 3:
            raise ValueError("schema and output files must have distinct paths")
        schema = json.loads(args.schema.read_text(encoding="utf-8"), object_pairs_hook=_json_object)
        python, lean = generate(schema)
        args.python.write_text(python, encoding="utf-8")
        args.lean.write_text(lean, encoding="utf-8")
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
