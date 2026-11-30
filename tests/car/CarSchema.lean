import Ayxg.Storage.ModelSchema

namespace CarSchema

open Ayxg.QfAbv
open Ayxg.Storage.ModelSchema

inductive Target (Γ : Ctx) where
  | address (value : Int)
  | symbolic (value : Expr Γ (.bv 64))
  | error
  deriving Schema

structure Box (width : Nat) where
  value : BitVec width
  deriving Schema

structure Metadata where
  generated : Bool
  source : ByteArray
  declaration : Decl
  sort : TermSort
  counters : Nat × BitVec 129
  sample : Float
  marker : Unit
  narrow : Box 8
  wide : Box 16
  optionalPair : Option (Unit × Bool)
  optionalList : Option (List Unit)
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

structure Closed where
  guard : Expr [] .bool
  deriving Schema

def fixedContext : Ctx := [⟨"fixed", .bool⟩]

structure Fixed where
  guard : Option (Expr fixedContext .bool)
  deriving Schema

def rewrite (source target : System.FilePath) : IO Unit := do
  let some field := contextField? (α := Record [])
    | throw (IO.userError "expected one model context")
  let ⟨context, record⟩ ← readContextual (α := Record) field source
  writeContextual field context target record

def rewriteClosed (source target : System.FilePath) : IO Unit := do
  let record ← readFile (α := Closed) [] source
  writeFile [] target record

def rewriteFixed (source target : System.FilePath) : IO Unit := do
  let record ← readFile (α := Fixed) fixedContext source
  writeFile fixedContext target record

end CarSchema
