module

public import Std.Sync.Mutex

public section

namespace Ayxg.Storage.Car

/-- Stream roots and hash-verified blocks in archive order. CIDs are the full
    binary CID. Payloads are passed unchanged. A callback error stops the fold. -/
@[extern "ayxg_car_fold"]
opaque foldFile {α : Type} (path : @& String) (initial : α)
    (onRoot : @& (α → ByteArray → IO α))
    (onBlock : @& (α → ByteArray → ByteArray → IO α)) : IO α

/-- IPLD data consumed by the schema decoder. Float bits preserve the payload
    without converting it through a decimal or JSON representation. -/
inductive Value where
  | null
  | bool (value : Bool)
  | int (value : Int)
  | bytes (value : ByteArray)
  | text (value : String)
  | array (items : Array Value)
  | map (fields : Array (String × Value))
  | link (cid : ByteArray)
  | floatBits (bits : UInt64)

-- Export constructors so the native decoder never assumes Lean constructor
-- indices, object layout, or the representation of arbitrary-precision Ints.
@[export ayxg_ipld_null] private def mkNull (_ : UInt8) : Value := .null
@[export ayxg_ipld_bool] private def mkBool (b : UInt8) : Value := .bool (b != 0)
@[export ayxg_ipld_int] private def mkInt (negative : UInt8) (n : UInt64) : Value :=
  .int (if negative == 0 then .ofNat n.toNat else .negSucc n.toNat)
@[export ayxg_ipld_bytes] private def mkBytes (b : ByteArray) : Value := .bytes b
@[export ayxg_ipld_text] private def mkText (s : String) : Value := .text s
@[export ayxg_ipld_array] private def mkArray (xs : Array Value) : Value := .array xs
@[export ayxg_ipld_map] private def mkMap (xs : Array (String × Value)) : Value := .map xs
@[export ayxg_ipld_field] private def mkField (s : String) (v : Value) := (s, v)
@[export ayxg_ipld_link] private def mkLink (b : ByteArray) : Value := .link b
@[export ayxg_ipld_float] private def mkFloat (bits : UInt64) : Value := .floatBits bits

@[extern "ayxg_car_decode_dag_cbor"]
opaque decodeDagCbor (bytes : @& ByteArray) : IO Value

@[extern "ayxg_car_cid_is_canonical"]
private opaque isCanonicalCid (cid : @& ByteArray) : Bool

@[extern "ayxg_car_verify_block"]
private opaque verifyBlock (cid payload : @& ByteArray) : UInt8

/-- Compute the binary CIDv1 of a DAG-CBOR block using SHA-256. -/
@[extern "ayxg_car_dag_cbor_cid"]
opaque dagCborCid (payload : @& ByteArray) : IO ByteArray

private def pushBigEndian (out : ByteArray) (n : UInt64) (width : Nat) : ByteArray := Id.run do
  let mut out := out
  for i in [0:width] do
    out := out.push ((n >>> (8 * (width - i - 1)).toUInt64).toUInt8)
  return out

private def cborHead (out : ByteArray) (major : UInt8) (value : Nat) : ByteArray :=
  let tag := major <<< 5
  if value < 24 then out.push (tag ||| value.toUInt8)
  else if value < 2^8 then pushBigEndian (out.push (tag ||| 24)) value.toUInt64 1
  else if value < 2^16 then pushBigEndian (out.push (tag ||| 25)) value.toUInt64 2
  else if value < 2^32 then pushBigEndian (out.push (tag ||| 26)) value.toUInt64 4
  else pushBigEndian (out.push (tag ||| 27)) value.toUInt64 8

private def cborText (out : ByteArray) (text : String) : ByteArray :=
  cborHead out 3 text.utf8ByteSize ++ text.toUTF8

private partial def encodeInto (out : ByteArray) : Value → Except String ByteArray
  | .null => pure (out.push 0xf6)
  | .bool b => pure (out.push (if b then 0xf5 else 0xf4))
  | .int i =>
    let magnitude := if i < 0 then (-1 - i).toNat else i.toNat
    if magnitude < 2^64 then pure (cborHead out (if i < 0 then 1 else 0) magnitude)
    else throw "DAG-CBOR integer exceeds the 64-bit argument range"
  | .bytes bytes => pure (cborHead out 2 bytes.size ++ bytes)
  | .text text => pure (cborText out text)
  | .array items => items.foldlM encodeInto (cborHead out 4 items.size)
  | .map fields => do
    -- Encoded UTF-8 keys sort first by byte length and then lexicographically.
    let fields := fields.qsort fun a b =>
      if a.1.utf8ByteSize == b.1.utf8ByteSize then a.1 < b.1
      else a.1.utf8ByteSize < b.1.utf8ByteSize
    let mut previous := none
    let mut out := cborHead out 5 fields.size
    for (key, value) in fields do
      if previous == some key then throw "duplicate DAG-CBOR map key"
      out ← encodeInto (cborText out key) value
      previous := some key
    pure out
  | .link cid =>
    if isCanonicalCid cid then pure ((cborHead (out.push 0xd8 |>.push 42) 2 (cid.size + 1)).push 0 ++ cid)
    else throw "invalid or noncanonical DAG-CBOR link CID"
  | .floatBits bits =>
    if (bits >>> 52) &&& 0x7ff == 0x7ff then throw "DAG-CBOR float must be finite"
    else pure (pushBigEndian (out.push 0xfb) bits 8)

/-- Encode one canonical DAG-CBOR value. Invalid links, duplicate map keys,
    out-of-range integers, and non-finite floats raise `IO.userError`. -/
def encodeDagCbor (value : Value) : IO ByteArray :=
  IO.ofExcept (encodeInto ByteArray.empty value)

private partial def sectionLength (length : Nat) (out := ByteArray.empty) : ByteArray :=
  if length < 128 then out.push length.toUInt8
  else sectionLength (length / 128) (out.push ((length % 128 + 128).toUInt8))

private def openStagingFile (parent : System.FilePath) : IO (System.FilePath × IO.FS.Handle) := do
  for _ in [0:8] do
    let random ← IO.getRandomBytes 16
    let suffix := random.foldl (fun n byte => n * 256 + byte.toNat) 0
    let path := parent / s!".ayxg-car-{suffix}.tmp"
    try
      return (path, ← IO.FS.Handle.mk path .writeNew)
    catch
      | .alreadyExists .. => pure ()
      | error => throw error
  throw (IO.userError "could not create a unique temporary CAR file")

/-- Write roots and blocks in caller order to a CARv1. The producer calls `emit`
    for each block's binary CID and payload. Each block is verified before it is
    written. The destination is replaced atomically after the producer succeeds. -/
def writeFile (path : System.FilePath) (roots : Array ByteArray)
    (produce : (ByteArray → ByteArray → IO Unit) → IO Unit) : IO Unit := do
  let header ← encodeDagCbor (.map #[("roots", .array (roots.map .link)), ("version", .int 1)])
  let some name := path.fileName | throw (IO.userError "CAR destination must name a file")
  if path.toString.contains (Char.ofNat 0) then throw (IO.userError "invalid CAR destination path")
  let parent ← IO.FS.realPath (path.parent.getD ".")
  let (temporary, handle) ← openStagingFile parent
  let writer ← Std.Mutex.new (.ok handle : Except IO.Error IO.FS.Handle)
  try
    handle.write (sectionLength header.size)
    handle.write header
    produce fun cid payload => writer.atomically do
      let handle ← IO.ofExcept (← get)
      try
        match verifyBlock cid payload with
        | 0 => pure ()
        | 1 => throw (IO.userError "invalid or noncanonical CAR block CID")
        | 2 => throw (IO.userError "unsupported CAR block multihash")
        | _ => throw (IO.userError "CAR block digest mismatch")
        handle.write (sectionLength (cid.size + payload.size))
        handle.write cid
        handle.write payload
      catch error =>
        set (Except.error error : Except IO.Error IO.FS.Handle)
        throw error
    writer.atomically do
      let handle ← IO.ofExcept (← get)
      handle.flush
      set (Except.error (IO.userError "CAR writer is closed") : Except IO.Error IO.FS.Handle)
    IO.FS.rename temporary (parent / name)
  catch error =>
    writer.atomically (set (Except.error error : Except IO.Error IO.FS.Handle))
    try IO.FS.removeFile temporary catch _ => pure ()
    throw error

end Ayxg.Storage.Car
