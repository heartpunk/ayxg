import Ayxg.Storage.ModelSchema.Core

namespace Ayxg.Storage.ModelSchema

open Ayxg.QfAbv
open CborArtifact (Artifact)

deriving instance Schema for Decl

private def artifactContext (contextField : String) (artifact : Artifact) : Except String Ctx := do
  let .map entries := artifact.payload | throw "expected a contextual record"
  let some (_, declarations) := entries.find? (·.1 == contextField)
    | throw s!"missing declaration field {contextField}"
  ReaderT.run (Schema.get (Γ := []) declarations) #[]

/-- Read a context from a named declaration field in the schema's root record
    before decoding that same record with the resulting typed context. -/
def fromArtifactContextual {α : Ctx → Type} [schema : ∀ Γ, Schema (α Γ)]
    (contextField : String) (artifact : Artifact) : Except String (Σ Γ, α Γ) := do
  let Γ ← artifactContext contextField artifact
  letI := schema Γ
  return ⟨Γ, ← fromArtifact (α := α Γ) Γ artifact⟩

/-- Check that the saved declaration field describes the context used to
    encode the expressions, so the result can be read contextually. -/
def toArtifactContextual (contextField : String) (Γ : Ctx) [Schema α] (value : α) :
    Except String Artifact := do
  let artifact ← toArtifact Γ value
  if (← artifactContext contextField artifact) = Γ then pure artifact
  else throw "saved declarations differ from the expression context"

def readContextual {α : Ctx → Type} [∀ Γ, Schema (α Γ)]
    (contextField : String) (path : System.FilePath) : IO (Σ Γ, α Γ) := do
  IO.ofExcept (fromArtifactContextual (α := α) contextField (← CborArtifact.readFile path))

def writeContextual (contextField : String) (Γ : Ctx) [Schema α]
    (path : System.FilePath) (value : α) : IO Unit := do
  (← IO.ofExcept (toArtifactContextual contextField Γ value)).writeFile path

end Ayxg.Storage.ModelSchema
