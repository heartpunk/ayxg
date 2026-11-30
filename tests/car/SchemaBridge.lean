import CarSchema
import Lean.Elab.Deriving.FromToJson
import LeanPy

open Lean LeanPy LeanPy.Python
open Ayxg.Storage.ModelSchema
open Ayxg.QfAbv (Ctx Decl TermSort TypedExpr)

private partial def toPython (integer : Py) : Json → IO Py
  | .null => Py.none ()
  | .bool value => Py.ofBool value
  | .str value => Py.ofString value
  | .num value => do integer.call #[← Py.ofString (Json.num value).compress]
  | .arr values => do Py.ofList (← values.mapM (toPython integer))
  | .obj fields => do Py.ofStringDict (← fields.toArray.mapM fun (key, value) => do
      return (key, ← toPython integer value))

private def expose (value : Json) : IO Py := do
  init ()
  let integer ← (← import_ "builtins").getAttr "int"
  toPython integer value

@[python "describe_model"]
def describeModel (_ : Unit) : IO Py := do
  expose (← IO.ofExcept (describeContextual (α := CarSchema.Record)))

@[python "describe_model_at"]
def describeModelAt (declarations : String) : IO Py := do
  -- The pinned bridge cannot marshal an arbitrary Python object as Py
  -- in this direction. The text carries declaration metadata only.
  let context ← IO.ofExcept do
    let values ← (← Json.parse declarations).getArr?
    values.toList.mapM Ayxg.QfAbv.JsonCodec.parseDecl
  expose (describe (α := CarSchema.Record context))

@[python "describe_closed"]
def describeClosed (_ : Unit) : IO Py :=
  expose (describe (α := CarSchema.Closed))

@[python "describe_fixed"]
def describeFixed (_ : Unit) : IO Py :=
  expose (describe (α := CarSchema.Fixed))

@[python "rewrite_model"]
def rewriteModel (source target : String) : IO Unit :=
  CarSchema.rewrite source target

@[python "rewrite_closed"]
def rewriteClosed (source target : String) : IO Unit :=
  CarSchema.rewriteClosed source target

@[python "rewrite_fixed"]
def rewriteFixed (source target : String) : IO Unit :=
  CarSchema.rewriteFixed source target

section Observation

-- These projections see native values after decoding, independently of Schema.put.
local instance : ToJson TermSort := ⟨Ayxg.QfAbv.JsonCodec.sortJson⟩
local instance : ToJson ByteArray := ⟨fun value => toJson (value.data.map UInt8.toNat)⟩
local instance : ToJson Float := ⟨fun value => toJson value.toBits.toNat⟩
local instance {width : Nat} : ToJson (BitVec width) := ⟨fun value => toJson value.toNat⟩
local instance {Γ : Ctx} : ToJson (TypedExpr Γ) :=
  ⟨fun value => Ayxg.QfAbv.JsonCodec.writeRootsDag [value]⟩
local instance {Γ : Ctx} {sort : TermSort} : ToJson (Ayxg.QfAbv.Expr Γ sort) :=
  ⟨fun value => toJson (⟨sort, value⟩ : TypedExpr Γ)⟩

deriving instance ToJson for Decl, CarSchema.Box, CarSchema.Target, CarSchema.Metadata,
  CarSchema.Record, CarSchema.Closed

@[python "observe_model"]
def observeModel (source : String) : IO Py := do
  let some field := contextField? (α := CarSchema.Record [])
    | throw (IO.userError "expected one model context")
  let ⟨_, record⟩ ← readContextual (α := CarSchema.Record) field source
  expose (toJson record)

@[python "observe_closed"]
def observeClosed (source : String) : IO Py := do
  let record ← readFile (α := CarSchema.Closed) [] source
  expose (toJson record)

end Observation

#export_python_registry "SchemaBridge"
