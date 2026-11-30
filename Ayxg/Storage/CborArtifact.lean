import Ayxg.Storage.Car
import Ayxg.QfAbv.JsonCodec

/-! Native indexed AYXG storage. Node and root indices remain local to the
    artifact. The typed reader reuses the context-sensitive AYXG operator parser. -/
namespace Ayxg.Storage.CborArtifact
open Lean Ayxg.QfAbv
open Ayxg.Storage.Car (Value)

private abbrev Result := Except String
private def array : Value → Result (Array Value)
  | .array xs => pure xs
  | _ => throw "expected array"
private def text : Value → Result String
  | .text s => pure s
  | _ => throw "expected text"
private def nativeInt (i : Int) : Bool :=
  (-18446744073709551616 : Int) ≤ i && i ≤ 18446744073709551615

private def integer : Value → Result Int
  | .int i => if nativeInt i then pure i else throw "unpacked integer outside CBOR range"
  | _ => throw "expected integer"

private def magnitude : Value → Result Int
  | .array #[.int (-3), .int sign, .bytes bs] => do
    unless (sign == 0 || sign == 1) && bs.size > 0 && bs[0]? != some 0 do
      throw "invalid wide integer"
    let n : Nat := bs.data.foldl (fun (acc : Nat) b => acc * 256 + b.toNat) 0
    let z : Int := if sign == 0 then (n : Int) else -(n : Int)
    if nativeInt z then
      throw "nonminimal wide integer"
    return z
  | .int i => if nativeInt i then pure i else throw "unpacked integer outside CBOR range"
  | _ => throw "expected integer"
private def nat (i : Int) : Result Nat :=
  match i with
  | .ofNat n => pure n
  | _ => throw "expected nonnegative integer"

private def element (a : Array α) (i : Nat) (field : String) : Result α :=
  match a[i]? with
  | some v => pure v
  | none => throw s!"{field} index outside table"

private def strictlyOrdered [LT α] [DecidableRel (α := α) (· < ·)]
    (values : Array α) : Bool := Id.run do
  let mut previous := none
  for v in values do
    if let some p := previous then
      unless p < v do return false
    previous := some v
  return true

private def sortRow (v : Value) : Result (List Nat × TermSort) := do
  let row ← (← array v).mapM fun d => do nat (← magnitude d)
  match row.toList with
  | [0] => return ([0], .bool)
  | [1,w] => if w > 0 then return ([1,w], .bv w) else throw "invalid bit-vector width"
  | [2,i,w] => if i > 0 && w > 0 then return ([2,i,w], .array i w) else throw "invalid array widths"
  | [3,e,s] =>
    if h : 2 ≤ e ∧ 2 ≤ s then return ([3,e,s], .fp ⟨e,s,h.1,h.2⟩)
    else throw "invalid floating-point widths"
  | [4] => return ([4], .roundingMode)
  | _ => throw "invalid sort"

structure Node where
  op : String
  sort : TermSort
  children : Array Nat
  extras : Array (String × Value)

structure Artifact where
  nodes : Array Node
  roots : Array Nat
  payload : Value

private structure Dictionaries where
  shapes : Array (Array String)
  names : Array String
  nameSet : Std.HashSet String
  rootCount : Nat

private structure Seen where
  shapes : Std.HashSet Nat := {}
  names : Std.HashSet String := {}

private abbrev UnpackM := StateT Seen (Except String)

private partial def unpackValue (d : Dictionaries) (v : Value) : UnpackM Value := do
  match v with
  | .null | .bool _ | .bytes _ => pure v
  | .int i => if nativeInt i then pure v else throw "unpacked integer outside CBOR range"
  | .floatBits bits =>
    if (bits >>> 52) &&& 2047 == 2047 then throw "nonfinite float" else pure v
  | .text s =>
    if d.nameSet.contains s then throw "unindexed name occurrence"
    pure v
  | .link _ | .map _ => throw "unexpected link or map inside packed value"
  | .array xs =>
    let tag ← integer (← element xs 0 "tag")
    match tag, xs with
    | 0, _ => return .array (← (xs.extract 1 xs.size).mapM (unpackValue d))
    | -1, #[_, ref] =>
      let i ← nat (← integer ref)
      unless i < d.rootCount do throw "expression root outside table"
      return .map #[("$expr", .int i)]
    | -2, #[_, ref] => return .text (← element d.names (← nat (← integer ref)) "name")
    | -3, _ => return .int (← magnitude v)
    | .ofNat (i+1), _ =>
      let keys ← element d.shapes i "shape"
      unless xs.size == keys.size + 1 do throw "invalid object arity"
      modify fun st => {st with shapes := st.shapes.insert i}
      let values : Array Value ← (xs.extract 1 xs.size).mapM (unpackValue d)
      if keys == #["name", "sort"] then
        if let some (Value.text name) := values[0]? then
          modify fun st => {st with names := st.names.insert name}
      return .map (keys.zip values)
    | _, _ => throw "invalid packed tag or arity"

private def unpackNodes (d : Dictionaries) (ops : Array String) (sorts : Array TermSort)
    (rows : Array Value) : UnpackM (Array Node) := do
  let mut nodes := #[]
  let mut usedOps : Std.HashSet Nat := {}
  let mut usedSorts : Std.HashSet Nat := {}
  for v in rows do
    let row ← array v
    unless row.size == 3 || row.size == 4 do throw "invalid node arity"
    let opId ← nat (← integer (← element row 0 "node op"))
    let op ← element ops opId "op"
    let sortId ← nat (← integer (← element row 1 "node sort"))
    let s ← element sorts sortId "sort"
    usedOps := usedOps.insert opId
    usedSorts := usedSorts.insert sortId
    let refs ← array (← element row 2 "children")
    let children ← refs.mapM fun ref => do nat (← integer ref)
    unless children.all (· < nodes.size) do throw "arguments must reference earlier nodes"
    let mut extras := #[]
    if let some e := row[3]? then
      let .map fields ← unpackValue d e | throw "node extras must be an object"
      unless !fields.isEmpty do throw "empty node extras"
      for (k,x) in fields do
        if ["op", "sort", "args", "$expr"].contains k then throw "reserved field in node extras"
        if k == "name" then
          let name ← text x
          modify fun st => {st with names := st.names.insert name}
      extras := fields
    nodes := nodes.push ⟨op,s,children,extras⟩
  unless usedOps.size == ops.size && usedSorts.size == sorts.size do throw "unused op or sort"
  return nodes

/-- Decode one native v1 artifact. The indexed syntax stays intact until a
    caller supplies its declaration context for typed semantic hydration. -/
def unpack (v : Value) : Result Artifact := do
  let .array #[.text "ayxg-cbor-v1", o, s, h, n, e, r, p] := v | throw "expected ayxg-cbor-v1"
  let ops ← (← array o).mapM text
  let sorts ← (← array s).mapM sortRow
  let shapes ← (← array h).mapM fun v => do (← array v).mapM text
  let names ← (← array n).mapM text
  unless strictlyOrdered ops && strictlyOrdered names && strictlyOrdered (sorts.map Prod.fst) &&
      strictlyOrdered (shapes.map Array.toList) do throw "unsorted or duplicate dictionary entries"
  unless shapes.all (fun keys => strictlyOrdered keys && !keys.contains "$expr") do throw "invalid shape"
  let rows ← array e
  let roots ← (← array r).mapM fun v => do nat (← integer v)
  unless roots.all (· < rows.size) do throw "root outside node table"
  let d : Dictionaries := ⟨shapes, names, Std.HashSet.ofList names.toList, roots.size⟩
  let work : UnpackM Artifact := do
    let nodes ← unpackNodes d ops (sorts.map Prod.snd) rows
    let payload ← unpackValue d p
    let seen ← get
    unless seen.shapes.size == shapes.size && seen.names.size == names.size &&
        names.all seen.names.contains do throw "unused shape or incorrect name dictionary"
    return ⟨nodes,roots,payload⟩
  work.run' {}

/-- In-memory adapter for the existing AYXG operator/WRUH record parsers. Only
    semantic fields in their JSON data domain have this projection. -/
partial def fieldValue : Value → Result Json
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .int i => pure (toJson i)
  | .text s => pure (.str s)
  | .array xs => return .arr (← xs.mapM fieldValue)
  | .map fields => do
    let entries ← fields.toList.mapM fun (k,v) => do pure (k, ← fieldValue v)
    return Json.mkObj entries
  | .floatBits _ | .bytes _ | .link _ => throw "field is outside the AYXG expression data domain"

private def Node.fields (n : Node) : Result Json := do
  let keys := n.extras.map Prod.fst
  let expected := match n.op with
    | "var" => if keys == #["index"] then #["index"] else #["name"]
    | "bool_lit" | "bv_lit" | "rm_lit" => #["value"]
    | "let_par" => #["bindings"]
    | "zero_extend" | "sign_extend" => #["amount"]
    | "extract" => #["hi", "lo"]
    | _ => #[]
  unless keys == expected do throw s!"invalid metadata for {n.op}"
  if n.op == "bv_lit" then
    let .bv w := n.sort | throw "bit-vector literal sort"
    let some (_, Value.int (Int.ofNat k)) := n.extras[0]? | throw "bit-vector literal value"
    unless k == 0 || k.log2 < w do throw "bit-vector literal overflows its width"
  let extras ← n.extras.toList.mapM fun (k,v) => do pure (k, ← fieldValue v)
  return Json.mkObj ([("op", toJson n.op), ("sort", JsonCodec.sortJson n.sort),
      ("args", toJson n.children)] ++ extras)

/-- The AYXG parser selects the ordered operands. Count every selection, so a
    node with extra child references cannot silently denote the shorter term. -/
private partial def readNode (nodes : Array Json) (Γ : Ctx) (i : Nat) :
    StateT JsonCodec.DagCache (Except String) (TypedExpr Γ) := do
  for ⟨Δ, term⟩ in (← get).getD i [] do
    if h : Δ = Γ then return h ▸ term
  let node ← element nodes i "node"
  let recTerm (Δ : Ctx) (j : Json) :
      StateT Nat (StateT JsonCodec.DagCache (Except String)) (TypedExpr Δ) := do
    modify (· + 1)
    let n ← j.getNat?
    if n ≥ i then throw "arguments must reference earlier nodes"
    liftM (readNode nodes Δ n)
  let (term, consumed) ← (JsonCodec.parseNode recTerm Γ node).run 0
  unless consumed == (← (← JsonCodec.field node "args").getArr?).size do throw "surplus node arguments"
  modify fun cache => cache.insert i (⟨Γ, term⟩ :: cache.getD i [])
  return term

/-- Hydrate all roots under the supplied context using the established typed
    AYXG semantics, including per-binder-context memoization for shared nodes. -/
def Artifact.readRoots (a : Artifact) (Γ : Ctx) : Result (List (TypedExpr Γ)) := do
  let nodes ← a.nodes.mapM Node.fields
  let read : StateT JsonCodec.DagCache (Except String) (List (TypedExpr Γ)) :=
    a.roots.toList.mapM fun i => readNode nodes Γ i
  read.run' {}

def readFile (path : System.FilePath) : IO Artifact := do
  IO.ofExcept <| unpack (← Car.decodeDagCbor (← IO.FS.readBinFile path))

end Ayxg.Storage.CborArtifact
