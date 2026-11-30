import Ayxg.Storage.CborArtifact
import Lean.Elab.Deriving.Basic
import Lean.Elab.Deriving.Util

/-! Named codecs for records in existing indexed DAG-CBOR artifacts. -/
namespace Ayxg.Storage.ModelSchema

open Ayxg.QfAbv
open Car (Value)
open CborArtifact (Artifact)

private abbrev EncodeM (Γ : Ctx) := StateT (Array (TypedExpr Γ)) (Except String)
private abbrev DecodeM (Γ : Ctx) := ReaderT (Array (TypedExpr Γ)) (Except String)

inductive ScalarLayout where
  | null | bool | text | bytes | float | int | nat | sort | declaration
  deriving DecidableEq

private def ScalarLayout.wireName : ScalarLayout → String
  | .null => "null"
  | .bool => "bool"
  | .text => "text"
  | .bytes => "bytes"
  | .float => "float"
  | .int => "int"
  | .nat => "nat"
  | .sort => "sort"
  | .declaration => "declaration"

/-- The shape of a schema's native payload. Application proofs and values
    are independent of this layout and its in-memory JSON rendering. -/
inductive Layout where
  | scalar (kind : ScalarLayout)
  | bitVector (width : Nat)
  | expr (sort : Option TermSort) (context : Option Ctx)
  | option (item : Layout)
  | list (item : Layout)
  | pair (left right : Layout)
  | record (name : String) (fields : Array (String × Layout))
  | sum (name discriminator : String) (cases : Array (String × Array (String × Layout)))

/-- Candidates for the saved context of a contextual record. -/
private def Layout.contextFields : Layout → Array String
  | .record _ fields =>
    fields.filterMap fun (name, layout) =>
      match layout with
      | .list (.scalar .declaration) => some name
      | _ => none
  | _ => #[]

/-- A contextual record has one unambiguous native declaration-list field. -/
def Layout.contextField? (layout : Layout) : Option String :=
  match layout.contextFields with
  | #[name] => some name
  | _ => none

private def zipNamed (f : α → α → Except String β) (left right : Array (String × α)) :
    Except String (Array (String × β)) := do
  unless left.size == right.size do throw "model fields vary with the context"
  (left.zip right).mapM fun ((name, value), (other, next)) => do
    unless name == other do throw "model field names vary with the context"
    return (name, ← f value next)

private partial def Layout.contextualize (first second : Ctx) (left right : Layout) :
    Except String Layout := do
  let go := Layout.contextualize first second
  match left, right with
  | .scalar a, .scalar b => if a = b then pure left else throw "scalar layout varies with the context"
  | .bitVector a, .bitVector b =>
    if a = b then pure left else throw "bit-vector width varies with the context"
  | .expr sort a, .expr other b =>
    unless sort = other do throw "expression sort varies with the context"
    if a = b then pure left
    else if a = some first ∧ b = some second then pure (.expr sort none)
    else throw "expression context is neither fixed nor the artifact context"
  | .option a, .option b => return .option (← go a b)
  | .list a, .list b => return .list (← go a b)
  | .pair a b, .pair c d => return .pair (← go a c) (← go b d)
  | .record name a, .record other b =>
    unless name == other do throw "record type varies with the context"
    return .record name (← zipNamed go a b)
  | .sum name tag a, .sum other otherTag b =>
    unless name == other && tag == otherTag do throw "sum type varies with the context"
    return .sum name tag (← zipNamed (zipNamed go) a b)
  | _, _ => throw "model layout varies with the context"

private def jsonLayout (kind : String) (fields : List (String × Lean.Json) := []) : Lean.Json :=
  Lean.Json.mkObj (("kind", .str kind) :: fields)

private def contextJson (context : Ctx) : Lean.Json :=
  .arr (context.toArray.map fun d =>
    Lean.Json.mkObj [("name", .str d.name), ("sort", JsonCodec.sortJson d.sort)])

/-- Render metadata for a caller inspecting the layout in memory. Model files
    continue to use the native, indexed DAG-CBOR artifact format. -/
partial def Layout.toJson (layout : Layout) (contextField : Option String := none) : Lean.Json :=
  let namedFields := fun (fields : Array (String × Layout)) => Lean.Json.arr (fields.map fun (name, item) =>
    Lean.Json.mkObj [("name", .str name), ("layout", item.toJson none)])
  match layout with
  | .scalar kind => jsonLayout kind.wireName
  | .bitVector width => jsonLayout "bv" [("width", Lean.toJson width)]
  | .expr sort context => jsonLayout "expr" [
      ("sort", (sort.map JsonCodec.sortJson).getD .null),
      ("context", (context.map contextJson).getD .null)]
  | .option item => jsonLayout "option" [("item", item.toJson none)]
  | .list item => jsonLayout "list" [("item", item.toJson none)]
  | .pair left right => jsonLayout "pair" [("items", .arr #[left.toJson none, right.toJson none])]
  | .record name fields =>
    let context := match contextField with
      | some field => [("context_field", Lean.Json.str field)]
      | none => []
    jsonLayout "record" ([("name", .str name), ("fields", namedFields fields)] ++ context)
  | .sum name discriminator cases =>
    let cases := cases.map fun (tag, fields) => Lean.Json.mkObj [("tag", .str tag), ("fields", namedFields fields)]
    jsonLayout "sum" [("name", .str name), ("discriminator", .str discriminator), ("cases", .arr cases)]

/-- A payload schema. Derive it for records with named fields and for
    nonrecursive tagged sums. An expression field uses the artifact's shared
    node table, with its context and sort checked at the codec boundary. -/
class Schema (α : Type) where
  put {Γ : Ctx} : α → EncodeM Γ Value
  get {Γ : Ctx} : Value → DecodeM Γ α
  layout : Layout

def describe {α : Type} [Schema α] : Lean.Json := (Schema.layout (α := α)).toJson

/-- Describe a record family whose layout is independent of the saved context
    apart from expression indices. Compare its empty and nonempty instances
    so a closed expression remains distinguishable from one indexed by Γ. -/
def describeContextual {α : Ctx → Type} [schemas : ∀ Γ, Schema (α Γ)]
    (contextField : Option String := none) : Except String Lean.Json := do
  let probe : Ctx := [⟨"ayxgContextProbe", .bool⟩]
  let first := @Schema.layout (α []) (schemas [])
  let second := @Schema.layout (α probe) (schemas probe)
  let some field := contextField.orElse (fun _ => first.contextField?)
    | throw "select the field holding the model declaration context"
  let layout ← Layout.contextualize [] probe first second
  unless layout.contextFields.contains field do throw "context field must hold a declaration list"
  return layout.toJson (some field)

def contextField? {α : Type} [Schema α] : Option String := (Schema.layout (α := α)).contextField?

private def fields : Value → Except String (Array (String × Value))
  | .map entries => .ok entries
  | _ => .error "expected a record"

private def field (entries : Array (String × Value)) (name : String) : Except String Value :=
  match entries.find? (fun entry => entry.1 == name) with
  | some entry => .ok entry.2
  | none => .error s!"missing field {name}"

private def requiredFields (entries : Array (String × Value))
    (names : Array String) : Except String Unit := do
  unless entries.size == names.size && names.all (fun name => entries.any (·.1 == name)) do
    throw "record fields disagree with schema"

private def putFields (entries : Array (String × EncodeM Γ Value)) : EncodeM Γ Value := do
  -- Match the canonical lexical root traversal used by the Python writer.
  let entries := entries.qsort (fun left right => left.1 < right.1)
  return .map (← entries.mapM fun (name, put) => do return (name, ← put))

private def getFields (value : Value) (names : Array String) : DecodeM Γ (Array (String × Value)) :=
  fun _ => do
    let entries ← fields value
    requiredFields entries names
    return entries

private def getField [Schema α] (entries : Array (String × Value))
    (name : String) : DecodeM Γ α := fun roots => do
  let value ← field entries name
  (Schema.get value).run roots

private def discriminator : String := "kind"

private def getTag (value : Value) : DecodeM Γ (String × Array (String × Value)) := fun _ => do
  let entries ← fields value
  let .text tag ← field entries discriminator | throw "expected a text sum tag"
  let rest := entries.filter (·.1 != discriminator)
  unless rest.size + 1 == entries.size do throw "duplicate sum tag"
  return (tag, rest)

private def rootRef (index : Nat) : Value := .map #[("$expr", .int (Int.ofNat index))]

private def getRoot (value : Value) : DecodeM Γ (TypedExpr Γ) := fun roots => do
  let .map #[("$expr", .int (.ofNat index))] := value | throw "expected an expression root"
  let some result := roots[index]? | throw "expression root outside table"
  return result

private def putRoot (value : TypedExpr Γ) : EncodeM Γ Value := do
  let roots ← get
  set (roots.push value)
  return rootRef roots.size

instance {Δ : Ctx} {s : TermSort} : Schema (Expr Δ s) where
  layout := .expr (some s) (some Δ)
  put {Γ} value := do
    if h : Δ = Γ then putRoot ⟨s, h ▸ value⟩
    else throw "expression context differs from artifact context"
  get {Γ} value := do
    let expression ← getRoot value
    let typed ← liftM (JsonCodec.asSort s expression)
    if h : Γ = Δ then pure (h ▸ typed)
    else throw "expression context differs from artifact context"

instance {Δ : Ctx} : Schema (TypedExpr Δ) where
  layout := .expr none (some Δ)
  put {Γ} value := do
    if h : Δ = Γ then putRoot (h ▸ value)
    else throw "expression context differs from artifact context"
  get {Γ} value := do
    let expression ← getRoot value
    if h : Γ = Δ then pure (h ▸ expression)
    else throw "expression context differs from artifact context"

instance : Schema Unit where
  layout := .scalar .null
  put _ := pure .null
  get
    | .null => pure ()
    | _ => throw "expected null"

instance : Schema Bool where
  layout := .scalar .bool
  put value := pure (.bool value)
  get
    | .bool value => pure value
    | _ => throw "expected a Boolean"

instance : Schema String where
  layout := .scalar .text
  put value := pure (.text value)
  get
    | .text value => pure value
    | _ => throw "expected text"

instance : Schema ByteArray where
  layout := .scalar .bytes
  put value := pure (.bytes value)
  get
    | .bytes value => pure value
    | _ => throw "expected bytes"

private def finiteFloat (bits : UInt64) : Bool :=
  (bits >>> 52) &&& 0x7ff != 0x7ff

instance : Schema Float where
  layout := .scalar .float
  put value :=
    if finiteFloat value.toBits then pure (.floatBits value.toBits)
    else throw "expected a finite floating-point value"
  get
    | .floatBits bits =>
      if finiteFloat bits then pure (Float.ofBits bits)
      else throw "expected a finite floating-point value"
    | _ => throw "expected a floating-point value"

instance : Schema Int where
  layout := .scalar .int
  put value := pure (.int value)
  get
    | .int value => pure value
    | _ => throw "expected an integer"

instance : Schema Nat where
  layout := .scalar .nat
  put value := pure (.int (Int.ofNat value))
  get
    | .int (.ofNat value) => pure value
    | _ => throw "expected a natural number"

instance {width : Nat} : Schema (BitVec width) where
  layout := .bitVector width
  put value := Schema.put value.toNat
  get value := do
    let n : Nat ← Schema.get value
    if n == 0 || n.log2 < width then pure (BitVec.ofNat width n)
    else throw "bit-vector value exceeds its width"

instance [Schema α] : Schema (Option α) where
  layout := .option (Schema.layout (α := α))
  put
    | none => pure .null
    | some value => do
      let encoded ← Schema.put value
      if let .null := encoded then throw "present optional value encodes as null"
      return encoded
  get
    | .null => pure none
    | value => some <$> Schema.get value

instance [Schema α] {p : α → Prop} [DecidablePred p] : Schema (Subtype p) where
  layout := Schema.layout (α := α)
  put value := Schema.put value.val
  get wire := do
    let value : α ← Schema.get wire
    if h : p value then pure ⟨value, h⟩
    else throw "decoded record does not satisfy its declared invariant"

instance [Schema α] : Schema (Array α) where
  layout := .list (Schema.layout (α := α))
  put values := return .array (← values.mapM Schema.put)
  get
    | .array values => values.mapM Schema.get
    | _ => throw "expected an array"

instance [Schema α] : Schema (List α) where
  layout := .list (Schema.layout (α := α))
  put values := Schema.put values.toArray
  get value := do
    let values : Array α ← Schema.get value
    return values.toList

instance [Schema α] [Schema β] : Schema (α × β) where
  layout := .pair (Schema.layout (α := α)) (Schema.layout (α := β))
  put value := return .array #[← Schema.put value.1, ← Schema.put value.2]
  get
    | .array #[left, right] => return (← Schema.get left, ← Schema.get right)
    | _ => throw "expected a pair"

private def sortValue : TermSort → Value
  | .bool => .map #[("kind", .text "bool")]
  | .bv width => .map #[("kind", .text "bv"), ("width", .int (Int.ofNat width))]
  | .array indexWidth valueWidth =>
    .map #[("kind", .text "array"), ("index_width", .int (Int.ofNat indexWidth)),
      ("value_width", .int (Int.ofNat valueWidth))]
  | .fp format =>
    .map #[("kind", .text "fp"), ("exponent_bits", .int (Int.ofNat format.exponentBits)),
      ("significand_bits", .int (Int.ofNat format.significandBits))]
  | .roundingMode => .map #[("kind", .text "rm")]

private def validSortWidths : TermSort → Bool
  | .bv width => decide (width > 0)
  | .array indexWidth valueWidth => decide (indexWidth > 0 ∧ valueWidth > 0)
  | _ => true

instance : Schema TermSort where
  layout := .scalar .sort
  put sort :=
    if validSortWidths sort then pure (sortValue sort) else throw "sort widths must be positive"
  get value := fun _ => do
    let sort ← CborArtifact.fieldValue value >>= JsonCodec.sortOf
    unless validSortWidths sort do throw "sort widths must be positive"
    let expected ← fields (sortValue sort)
    requiredFields (← fields value) (expected.map Prod.fst)
    return sort

/-- Package a schema value without a JSON serialization or client-managed
    expression indices. This is also the entry point for paged archives. -/
def toArtifact (Γ : Ctx) [Schema α] (value : α) : Except String Artifact := do
  let (payload, roots) ← (Schema.put (Γ := Γ) value).run #[]
  Artifact.ofRoots roots.toList payload

def fromArtifact (Γ : Ctx) [Schema α] (artifact : Artifact) : Except String α := do
  let roots ← artifact.readRoots Γ
  (Schema.get (Γ := Γ) artifact.payload).run roots.toArray

def encode (Γ : Ctx) [Schema α] (value : α) : IO ByteArray := do
  (← IO.ofExcept (toArtifact Γ value)).encode

/-- Native parsing crosses the existing DAG-CBOR FFI boundary. The typed
    context, sort, and field checks are performed by Lean afterwards. -/
def decode (Γ : Ctx) [Schema α] (bytes : ByteArray) : IO α := do
  let artifact ← IO.ofExcept (CborArtifact.unpack (← Car.decodeDagCbor bytes))
  IO.ofExcept (fromArtifact Γ artifact)

def readFile (Γ : Ctx) [Schema α] (path : System.FilePath) : IO α := do
  IO.ofExcept (fromArtifact Γ (← CborArtifact.readFile path))

def writeFile (Γ : Ctx) [Schema α] (path : System.FilePath) (value : α) : IO Unit := do
  (← IO.ofExcept (toArtifact Γ value)).writeFile path

private def projectionLayout [Schema α] (_ : ρ → α) : Layout := Schema.layout (α := α)

private class ConstructorLayouts (count : Nat) (type : Type) where
  layouts : Array Layout

private instance : ConstructorLayouts 0 α where
  layouts := #[]

private instance [Schema α] [ConstructorLayouts count β] :
    ConstructorLayouts (Nat.succ count) (α → β) where
  layouts := #[Schema.layout (α := α)] ++ ConstructorLayouts.layouts (count := count) (type := β)

private def constructorLayouts (count : Nat) [ConstructorLayouts count α] (_ : α) : Array Layout :=
  ConstructorLayouts.layouts (count := count) (type := α)

section Deriving

open Lean Lean.Elab Lean.Elab.Command Lean.Elab.Deriving Lean.Meta Lean.Parser.Term

private def putNamed (names : Array Name) (values : Array Term)
    (tag : Option String := none) : TermElabM Term := do
  let mut pairs ← (names.zip values).mapM fun (name, value) =>
    `(($(quote name.getString!), Schema.put $value))
  if let some tag := tag then
    pairs := pairs.push (← `((discriminator, pure (Car.Value.text $(quote tag)))))
  `(putFields #[$pairs,*])

private def getNamed (object : Term) (names : Array Name) (fieldVars : Array Ident)
    (result : Term) : TermElabM Term := do
  if names.isEmpty then
    return ← `(getFields $object #[] *> pure $result)
  let keys := names.map (fun name => quote name.getString!)
  let entries := mkIdent (← mkFreshUserName `entries)
  let getters ← keys.mapM fun key => `(doElem| getField $entries:ident $key)
  `(do
    let $entries:ident ← getFields $object #[$keys,*]
    $[let $fieldVars:ident ← $getters]*
    return $result)

private def recordBodies (declName : Name) (recordType : Term) (input record : Ident) :
    TermElabM (Term × Term × Term) := do
  let names := getStructureFieldsFlattened (← getEnv) declName (includeSubobjectFields := false)
  let projections := names.map mkIdent
  let values ← projections.mapM fun projection => `(($record:ident).$projection:ident)
  let fieldVars ← names.mapM fun name => mkIdent <$> mkFreshUserName name
  let result ← `({ $[$projections:ident := $fieldVars:ident],* })
  let layout ← if declName == ``Ayxg.QfAbv.Decl then
    `(Layout.scalar ScalarLayout.declaration)
  else do
    let descriptions ← (names.zip values).mapM fun (name, value) =>
      `(($(quote name.getString!), projectionLayout (fun ($record:ident : $recordType) => $value)))
    `(Layout.record $(quote declName.eraseMacroScopes.toString) #[$descriptions,*])
  return (← putNamed names values, ← getNamed (← `($input:ident)) names fieldVars result, layout)

private def sumBodies (indVal : InductiveVal) (arguments : Array Name) (input value : Ident) :
    TermElabM (Term × Term × Term) := do
  let tag := mkIdent (← mkFreshUserName `tag)
  let fields := mkIdent (← mkFreshUserName `fields)
  let mut encoders : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  let mut decoders : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  let mut layouts : Array Term := #[]
  let parameters := arguments.map mkIdent
  for ctorName in indVal.ctors do
    let constructor ← getConstInfoCtor ctorName
    let constructorIdent := mkCIdent ctorName
    let tagText := ctorName.getString!
    let tagValue := quote tagText
    let names ← forallTelescopeReducing constructor.type fun bindings _ => do
      let mut names := #[]
      for i in [:constructor.numFields] do
        let localDecl ← bindings[indVal.numParams + i]!.fvarId!.getDecl
        let name := localDecl.userName
        if name.hasMacroScopes || !localDecl.binderInfo.isExplicit then
          throwError "Schema sum arguments must be explicit, named fields"
        if name.getString! == discriminator then
          throwError "Schema sum fields cannot use the discriminator name '{discriminator}'"
        names := names.push name
      return names
    let fieldVars ← names.mapM fun name => mkIdent <$> mkFreshUserName name
    let mut patterns := #[]
    for _ in [:indVal.numParams] do patterns := patterns.push (← `(_))
    for fieldVar in fieldVars do patterns := patterns.push (← `($fieldVar:ident))
    let lhs ← `(@$constructorIdent:ident $patterns:term*)
    let encodeBody ← putNamed names (← fieldVars.mapM fun fieldVar => `($fieldVar:ident)) (some tagText)
    encoders := encoders.push (← `(matchAltExpr| | $lhs => $encodeBody))
    let result ← `($constructorIdent:ident $fieldVars:ident*)
    let decodeBody ← getNamed (← `(Car.Value.map $fields:ident)) names fieldVars result
    decoders := decoders.push (← `(matchAltExpr| | $tagValue => $decodeBody))
    let keys : Array Term := names.map (fun name => quote name.getString!)
    let constructorValue ← `(@$constructorIdent:ident $parameters:ident*)
    let cases ← `(#[$keys,*].zip (constructorLayouts $(quote names.size) $constructorValue))
    layouts := layouts.push (← `(($(quote tagText), $cases)))
  let encodeBody ← `(match $value:ident with $encoders:matchAlt*)
  let decodeBody ← `(getTag $input:ident >>= fun ($tag:ident, $fields:ident) =>
    match $tag:ident with
    $decoders:matchAlt*
    | _ => throw "unknown sum tag")
  let layout ← `(Layout.sum $(quote indVal.name.eraseMacroScopes.toString) discriminator #[$layouts,*])
  return (encodeBody, decodeBody, layout)

private def deriveSchema (declarations : Array Name) : CommandElabM Bool := do
  if declarations.isEmpty then return false
  for name in declarations do
    let command ← liftTermElabM do
      let info ← getConstInfoInduct name
      if info.numIndices != 0 || info.isRec || info.isNested then
        throwError "Schema derivation supports nonrecursive records and sums without indices"
      let header ← mkHeader ``Schema 0 info
      let record := mkIdent (← mkFreshUserName `record)
      let input := mkIdent (← mkFreshUserName `input)
      let (put, get, layout) ←
        if isStructure (← getEnv) name then recordBodies name header.targetType input record
        else sumBodies info header.argNames input record
      let binders := header.binders
      let target := header.targetType
      `(instance $binders:bracketedBinder* : Schema $target where
          put $record:ident := $put
          get $input:ident := $get
          layout := $layout)
    elabCommand command
  return true

initialize Lean.Elab.registerDerivingHandler ``Schema deriveSchema

end Deriving

end Ayxg.Storage.ModelSchema
