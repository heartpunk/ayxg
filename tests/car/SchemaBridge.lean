import CarSchema
import LeanPy

open Lean LeanPy LeanPy.Python
open Ayxg.Storage.ModelSchema

private partial def toPython (integer : Py) : Json → IO Py
  | .null => Py.none ()
  | .bool value => Py.ofBool value
  | .str value => Py.ofString value
  | .num value => do integer.call #[← Py.ofString (Json.num value).compress]
  | .arr values => do Py.ofList (← values.mapM (toPython integer))
  | .obj fields => do Py.ofStringDict (← fields.toArray.mapM fun (key, value) => do
      return (key, ← toPython integer value))

@[python "describe_model"]
def describeModel (_ : Unit) : IO Py := do
  init ()
  let integer ← (← import_ "builtins").getAttr "int"
  toPython integer (describe (α := CarSchema.Record []))

@[python "rewrite_model"]
def rewriteModel (source target : String) : IO Unit :=
  CarSchema.rewrite source target

#export_python_registry "SchemaBridge"
