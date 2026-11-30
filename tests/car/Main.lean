import Ayxg.Storage.CborArtifact
import CarSchema
import Lean.Data.Json

open Lean
open Ayxg.Storage.Car
open Ayxg.Storage.CborArtifact (Artifact)

private def rewriteSchema (source target : System.FilePath) : IO Unit := do
  let ⟨context, record⟩ ← Ayxg.Storage.ModelSchema.readContextual
    (α := CarSchema.Record) CarSchema.Record.contextField source
  Ayxg.Storage.ModelSchema.writeContextual CarSchema.Record.contextField context target record

private def hexDigit (digit : Nat) : Char :=
  Char.ofNat (if digit < 10 then 48 + digit else 87 + digit)

private def bytesHex (bytes : ByteArray) : String :=
  bytes.data.foldl (fun acc byte =>
    (acc.push (hexDigit (byte.toNat / 16))).push (hexDigit (byte.toNat % 16))) ""

/-- A test observation of values returned by the production DAG-CBOR reader. -/
private partial def observed : Value → Json
  | .null => .null
  | .bool b => .bool b
  | .int i => toJson i
  | .bytes b => Json.mkObj [("bytes", bytesHex b)]
  | .text s => .str s
  | .array xs => .arr (xs.map observed)
  | .map kvs => Json.mkObj (kvs.toList.map fun (k, v) => (k, observed v))
  | .link cid => Json.mkObj [("link", bytesHex cid)]
  | .floatBits bits => Json.mkObj [("floatBits", toJson bits.toNat)]

private def isArtifact : Value → Bool
  | .array xs => match xs[0]? with
    | some (Value.text "ayxg-cbor-v1") => true
    | _ => false
  | _ => false

private def readTerms (artifact : Artifact) :
    IO (Σ Γ, List (Ayxg.QfAbv.TypedExpr Γ)) := do
  let .map fields := artifact.payload | throw (IO.userError "expected a model payload")
  let some (_, decl) := fields.find? (fun (k, _) => k == "declarations")
    | throw (IO.userError "missing declarations")
  let decls ← IO.ofExcept (do (← Ayxg.Storage.CborArtifact.fieldValue decl).getArr?)
  let ctx ← IO.ofExcept (decls.toList.mapM Ayxg.QfAbv.JsonCodec.parseDecl)
  return ⟨ctx, ← IO.ofExcept (artifact.readRoots ctx)⟩

private def typedRoots (value : Value) : IO Json := do
  unless isArtifact value do return .null
  let artifact ← IO.ofExcept (Ayxg.Storage.CborArtifact.unpack value)
  let ⟨_, terms⟩ ← readTerms artifact
  return Ayxg.QfAbv.JsonCodec.writeRootsDag terms

private structure WrittenBlocks where
  roots : Array ByteArray := #[]
  indexed : Array (ByteArray × ByteArray) := #[]
  typed : Array (ByteArray × ByteArray) := #[]

/-- Exercise both writers. The indexed archive preserves the exact input graph.
    The typed archive is rebuilt from Lean expressions and has fresh CIDs. -/
private def rewriteArchives (source indexedPath typedPath : String) : IO Unit := do
  let blocks ← foldFile source ({} : WrittenBlocks)
    (fun b cid => pure { b with roots := b.roots.push cid })
    (fun b cid data => do
      let value ← decodeDagCbor data
      if isArtifact value then
        let a ← IO.ofExcept (Ayxg.Storage.CborArtifact.unpack value)
        let ⟨_, roots⟩ ← readTerms a
        let fromTerms ← IO.ofExcept (Artifact.ofRoots roots a.payload)
        let bytes ← fromTerms.encode
        return { b with indexed := b.indexed.push (cid, ← a.encode),
                        typed := b.typed.push (← dagCborCid bytes, bytes) }
      return { b with indexed := b.indexed.push (cid, ← encodeDagCbor value) })
  writeFile indexedPath blocks.roots fun emit => do
    for (cid, bytes) in blocks.indexed do emit cid bytes
  writeFile typedPath (blocks.typed.map Prod.fst) fun emit => do
    for (cid, bytes) in blocks.typed do emit cid bytes

/-- Construct a shared term in Lean without reading any archive or encoded node. -/
private def writeFresh (path : String) (w n : Nat) : IO Unit := do
  let leaf : Ayxg.QfAbv.Expr [] (.bv w) := .bvLit w n
  let sum := Ayxg.QfAbv.Expr.bvBin .add w leaf leaf
  let ref (i : Nat) := Value.map #[("$expr", .int i)]
  let payload := Value.map #[("terms", .array #[ref 0, ref 1, ref 2]), ("declarations", .array #[])]
  let a ← IO.ofExcept (Artifact.ofRoots [⟨_, leaf⟩, ⟨_, sum⟩, ⟨_, leaf⟩] payload)
  let bytes ← a.encode
  let cid ← dagCborCid bytes
  writeFile path #[cid] fun emit => emit cid bytes

/-- Reject malformed writer inputs before returning a successful publication. -/
private def rejectWrites (path : String) : IO Unit := do
  let expectError (what : String) (action : IO Unit) : IO Unit := do
    try action catch _ => return
    throw (IO.userError s!"writer accepted {what}")
  let payload ← encodeDagCbor (.text "valid")
  let cid ← dagCborCid payload
  let trailing := cid.push 0
  for (what, value) in #[
      ("duplicate map key", Value.map #[("k", .null), ("k", .bool true)]),
      ("infinity", .floatBits 0x7ff0000000000000),
      ("oversized IPLD integer", .int (2^64)),
      ("undersized IPLD integer", .int (-(2^64)-1)),
      ("CID trailing bytes", .link trailing)] do
    expectError what (do let _ ← encodeDagCbor value; pure ())
  expectError "invalid root CID" (writeFile path #[trailing] fun _ => pure ())
  expectError "CID mismatch after a valid block" (writeFile path #[cid] fun emit => do
    emit cid payload
    emit cid (← encodeDagCbor (.text "different")))
  expectError "producer error after a valid block" (writeFile path #[cid] fun emit => do
    emit cid payload
    throw (IO.userError "producer failed"))
  expectError "a producer suppressing the block error" (writeFile path #[cid] fun emit => do
    emit cid payload
    try emit cid (← encodeDagCbor .null) catch _ => pure ())
  let saved ← IO.mkRef (none : Option (ByteArray → ByteArray → IO Unit))
  writeFile (path ++ ".closed") #[cid] fun emit => do
    emit cid payload
    saved.set (some emit)
  let some escaped ← saved.get | throw (IO.userError "producer did not run")
  expectError "writing through a closed archive emitter" (escaped cid payload)

/-- Callback errors retain their constructor and fields and stop delivery immediately. -/
private def checkCallbackFailure (path : String) (failOnRoot : Bool) (expectedCalls : Nat) : IO Unit := do
  let calls ← IO.mkRef 0
  let visit (fail : Bool) : IO Unit := do
    calls.modify (· + 1)
    if fail then throw (.permissionDenied (some path) 13 "CAR callback")
  try
    let _ ← foldFile path ()
      (fun _ _ => visit failOnRoot)
      (fun _ _ _ => visit (!failOnRoot))
    throw (IO.userError "CAR callback error was lost")
  catch
    | .permissionDenied (some file) 13 "CAR callback" =>
      unless file == path && (← calls.get) == expectedCalls do
        throw (IO.userError "unexpected callback delivery")
    | err => throw err

/-- Preserve the sequence actually delivered through the public callback API. -/
private def readArchive (path : String) : IO Json := do
  let events ← foldFile path (#[] : Array Json)
    (fun acc cid => pure (acc.push (Json.mkObj [("kind", .str "root"), ("cid", .str (bytesHex cid))])))
    (fun acc cid data => do
      let value ← decodeDagCbor data
      return acc.push (Json.mkObj [("kind", .str "block"), ("cid", .str (bytesHex cid)),
        ("payload", .str (bytesHex data)), ("value", observed value), ("typed", ← typedRoots value)]))
  let roots := events.toList.countP (fun e => (e.getObjVal? "kind").toOption == some (.str "root"))
  if roots > 0 then checkCallbackFailure path true 1
  if roots < events.size then checkCallbackFailure path false (roots + 1)
  return Json.mkObj [("events", .arr events)]

def main (paths : List String) : IO Unit := do
  match paths with
  | ["--schema-rewrite", source, target] => return ← rewriteSchema source target
  | ["--reject-writes", path] => return ← rejectWrites path
  | ["--rewrite", input, indexed, typed] => return ← rewriteArchives input indexed typed
  | ["--fresh", path, width, literal] =>
    let some w := width.toNat? | throw (IO.userError "invalid width")
    let some n := literal.toNat? | throw (IO.userError "invalid literal")
    return ← writeFresh path w n
  | _ => pure ()
  for path in paths do
    let report ← try readArchive path catch err => pure (Json.mkObj [("error", toJson err.toString)])
    IO.println report.compress
