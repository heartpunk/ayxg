import Ayxg.Storage.CborArtifact
import Lean.Data.Json

open Lean
open Ayxg.Storage.Car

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

private def typedRoots (value : Value) : IO Json := do
  let .array fields := value | return .null
  let some (.text "ayxg-cbor-v1") := fields[0]? | return .null
  let artifact ← IO.ofExcept (Ayxg.Storage.CborArtifact.unpack value)
  let payload ← IO.ofExcept (Ayxg.Storage.CborArtifact.fieldValue artifact.payload)
  let decls ← IO.ofExcept (do (← payload.getObjVal? "declarations").getArr?)
  let ctx ← IO.ofExcept (decls.toList.mapM Ayxg.QfAbv.JsonCodec.parseDecl)
  return Ayxg.QfAbv.JsonCodec.writeRootsDag (← IO.ofExcept (artifact.readRoots ctx))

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
    (fun acc cid => pure (acc.push (toJson ["root", bytesHex cid])))
    (fun acc cid data => do
      let value ← decodeDagCbor data
      return acc.push (.arr #[.str "block", .str (bytesHex cid), .str (bytesHex data),
        observed value, ← typedRoots value]))
  let roots := events.toList.countP (fun e => (e.getArr?.toOption.bind (·[0]?)) == some (.str "root"))
  if roots > 0 then checkCallbackFailure path true 1
  if roots < events.size then checkCallbackFailure path false (roots + 1)
  return Json.mkObj [("events", .arr events)]

def main (paths : List String) : IO Unit := do
  for path in paths do
    let report ← try readArchive path catch err => pure (Json.mkObj [("error", toJson err.toString)])
    IO.println report.compress
