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

end Ayxg.Storage.Car
