module

public import Ayxg.Storage.Car
public import Ayxg.QfAbv.JsonCodec

public section

/-! Native indexed AYXG storage. Node and root indices remain local to the
    artifact. The typed reader reuses the context-sensitive AYXG operator parser. -/
namespace Ayxg.Storage.CborArtifact
open Lean Ayxg.QfAbv
open Ayxg.Storage.Car (Value)

abbrev Result := Except String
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

private def sortKey : TermSort → Result (List Nat)
  | .bool => pure [0]
  | .bv w => if w > 0 then pure [1, w] else throw "invalid bit-vector width"
  | .array i w => if i > 0 && w > 0 then pure [2, i, w] else throw "invalid array widths"
  | .fp f => pure [3, f.exponentBits, f.significandBits]
  | .roundingMode => pure [4]

private def packInt (i : Int) : Value := Id.run do
  if nativeInt i then return .int i
  let mut n := i.natAbs
  let mut bytes := #[]
  while n > 0 do
    bytes := bytes.push n.toUInt8
    n := n / 256
  return .array #[.int (-3), .int (if i < 0 then 1 else 0), .bytes ⟨bytes.reverse⟩]

private structure UsedDictionaries where
  ops : Std.HashSet String := {}
  sorts : Std.HashSet (List Nat) := {}
  shapes : Std.HashSet (List String) := {}
  names : Std.HashSet String := {}

private abbrev CollectM := StateT UsedDictionaries Result

private def exprRef (fields : Array (String × Value)) (rootCount : Nat) : Result Nat := do
  let #[("$expr", .int index)] := fields | throw "invalid expression reference"
  let index ← nat index
  unless index < rootCount do throw "expression root outside table"
  return index

private def sortedFields (fields : Array (String × Value)) : Array (String × Value) :=
  fields.qsort fun a b => a.1 < b.1

private partial def collectValue (rootCount : Nat) (v : Value) : CollectM Unit := do
  match v with
  | .map fields =>
    let fields := sortedFields fields
    let keys := fields.map Prod.fst
    unless strictlyOrdered keys do throw "duplicate object keys"
    if keys.contains "$expr" then
      discard <| exprRef fields rootCount
    else
      modify fun d => {d with shapes := d.shapes.insert keys.toList}
      if let #[("name", .text n), ("sort", _)] := fields then
        modify fun d => {d with names := d.names.insert n}
      for (_, child) in fields do
        collectValue rootCount child
  | .array xs =>
    for child in xs do
      collectValue rootCount child
  | .floatBits bits =>
    if (bits >>> 52) &&& 2047 == 2047 then throw "nonfinite float"
  | .link _ => throw "links are outside the AYXG v1 packed value domain"
  | .null | .bool _ | .bytes _ | .int _ | .text _ => pure ()

private def collectArtifact (a : Artifact) : CollectM (Array (List Nat)) := do
  unless a.roots.all (· < a.nodes.size) do throw "root outside node table"
  let mut sorts := #[]
  for node in a.nodes do
    unless node.children.all (· < sorts.size) do throw "arguments must reference earlier nodes"
    let sort ← sortKey node.sort
    sorts := sorts.push sort
    modify fun d => {d with ops := d.ops.insert node.op, sorts := d.sorts.insert sort}
    unless node.extras.isEmpty do
      for (k, v) in node.extras do
        if ["op", "sort", "args", "$expr"].contains k then throw "reserved field in node extras"
        if k == "name" then
          let name ← text v
          modify fun d => {d with names := d.names.insert name}
      collectValue a.roots.size (.map node.extras)
  collectValue a.roots.size a.payload
  return sorts

private def indexBy [BEq α] [Hashable α] (keys : Array α) (first : Nat := 0) :
    Std.HashMap α Nat := Id.run do
  let mut ids := {}
  let mut i := first
  for key in keys do
    ids := ids.insert key i
    i := i + 1
  return ids

private def dictIndex [BEq α] [Hashable α] (ids : Std.HashMap α Nat) (key : α) :
    Result Value := do
  let some i := ids[key]? | throw "missing packed dictionary entry"
  return .int i

private partial def packValue (shapes : Std.HashMap (List String) Nat)
    (names : Std.HashMap String Nat) (rootCount : Nat) (v : Value) : Result Value := do
  match v with
  | .map fields =>
    let fields := sortedFields fields
    let keys := fields.map Prod.fst
    if keys.contains "$expr" then
      return .array #[.int (-1), .int (← exprRef fields rootCount)]
    let tag ← dictIndex shapes keys.toList
    return .array (#[tag] ++ (← fields.mapM fun (_, child) => packValue shapes names rootCount child))
  | .array xs =>
    return .array (#[.int 0] ++ (← xs.mapM (packValue shapes names rootCount)))
  | .int i => return packInt i
  | .text n =>
    match names[n]? with
    | some i => return .array #[.int (-2), .int i]
    | none => return v
  | _ => return v

/-- Pack the indexed v1 document without rebuilding, pruning, or renumbering
    nodes or roots. Payload maps and node extras use canonical key ordering. -/
def Artifact.pack (a : Artifact) : Result Value := do
  let (nodeSorts, used) ← (collectArtifact a).run {}
  let ops := used.ops.toArray.qsort (· < ·)
  let sorts := used.sorts.toArray.qsort (· < ·)
  let shapes := used.shapes.toArray.qsort (· < ·)
  let names := used.names.toArray.qsort (· < ·)
  let opIds := indexBy ops
  let sortIds := indexBy sorts
  let pack := packValue (indexBy shapes 1) (indexBy names) a.roots.size
  let nodes ← (a.nodes.zip nodeSorts).mapM fun (node, sort) => do
    let row := #[← dictIndex opIds node.op, ← dictIndex sortIds sort,
      .array (node.children.map fun i => .int (Int.ofNat i))]
    if node.extras.isEmpty then
      return Value.array row
    else
      return .array (row.push (← pack (.map node.extras)))
  return .array #[.text "ayxg-cbor-v1", .array (ops.map .text),
    .array (sorts.map fun dims => .array (dims.toArray.map (packInt ∘ Int.ofNat))),
    .array (shapes.map fun keys => .array (keys.toArray.map .text)), .array (names.map .text),
    .array nodes, .array (a.roots.map fun i => .int (Int.ofNat i)), ← pack a.payload]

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
  if (← (← JsonCodec.field node "op").getStr?) == "let_par" then
    let bindings ← (← JsonCodec.field node "bindings").getArr?
    for binding in bindings do
      -- Parsing requires every known field. Check the object sizes as well so
      -- the typed reader cannot silently discard native binding metadata.
      let declaration ← JsonCodec.parseDecl binding
      let sort ← JsonCodec.field binding "sort"
      let fields ← binding.getObj?
      let sortFields ← sort.getObj?
      let expectedSortFields ← (JsonCodec.sortJson declaration.sort).getObj?
      unless fields.toList.length == 2 && sortFields.toList.length == expectedSortFields.toList.length do
        throw "invalid fields in let binding declaration or sort"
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

/-- Convert the existing typed DAG writer's in-memory metadata. Its fields use
    integers, text, arrays and objects, with no decimal conversion of payloads. -/
private partial def valueOfJson : Json → Result Value
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .num n => return .int (← (Json.num n).getInt?)
  | .str s => pure (.text s)
  | .arr xs => return .array (← xs.mapM valueOfJson)
  | .obj fields => do
    let entries ← fields.toList.mapM fun (k, v) => do pure (k, ← valueOfJson v)
    return .map entries.toArray

private def nodeOfJson (node : Json) : Result Node := do
  let op ← (← JsonCodec.field node "op").getStr?
  let sort ← JsonCodec.sortOf (← JsonCodec.field node "sort")
  let children ← (← (← JsonCodec.field node "args").getArr?).mapM Json.getNat?
  let extras ← ((← node.getObj?).toList.filter fun (k, _) => !(["op", "sort", "args"].contains k))
    |>.mapM fun (k, v) => do pure (k, ← valueOfJson v)
  return ⟨op, sort, children, extras.toArray⟩

/-- Construct an artifact from terms under one declaration context. Each
    occurrence in the ordered root list gets its own root slot, even when
    several slots share a node. A payload object containing only "$expr"
    selects one of those slots by its zero-based index. The payload is kept
    intact here and checked when packed or encoded. -/
def Artifact.ofRoots {Γ : Ctx} (roots : List (TypedExpr Γ)) (payload : Value) :
    Result Artifact := do
  let dag := JsonCodec.writeRootsDag roots
  let nodes ← (← (← JsonCodec.field dag "nodes").getArr?).mapM nodeOfJson
  let indices ← (← (← JsonCodec.field dag "roots").getArr?).mapM Json.getNat?
  return ⟨nodes, indices, payload⟩

/-- Encode one canonical native artifact block. -/
def Artifact.encode (a : Artifact) : IO ByteArray := do
  Car.encodeDagCbor (← IO.ofExcept a.pack)

/-- Write a bare native artifact block. Use Car.writeFile for CAR framing. -/
def Artifact.writeFile (a : Artifact) (path : System.FilePath) : IO Unit := do
  IO.FS.writeBinFile path (← a.encode)

def readFile (path : System.FilePath) : IO Artifact := do
  IO.ofExcept <| unpack (← Car.decodeDagCbor (← IO.FS.readBinFile path))

end Ayxg.Storage.CborArtifact
