import Ayxg.Storage.ModelSchema

namespace CarSchema

open Ayxg.QfAbv
open Ayxg.Storage.ModelSchema

inductive Target (Γ : Ctx) where
  | address (value : Int)
  | symbolic (value : Expr Γ (.bv 64))
  | error
  deriving Schema

structure Metadata where
  generated : Bool
  source : ByteArray
  declaration : Decl
  sort : TermSort
  counters : Nat × BitVec 129
  sample : Float
  marker : Unit
  deriving Schema

structure Record (Γ : Ctx) where
  declarations : Ctx
  guard : Expr Γ .bool
  label : String
  metadata : Metadata
  note : Option String
  target : Target Γ
  values : Array (Expr Γ (.bv 129))
  witness : TypedExpr Γ
  deriving Schema

def rewrite (source target : System.FilePath) : IO Unit := do
  let some field := contextField? (α := Record [])
    | throw (IO.userError "expected one model context")
  let ⟨context, record⟩ ← readContextual (α := Record) field source
  writeContextual field context target record

end CarSchema
