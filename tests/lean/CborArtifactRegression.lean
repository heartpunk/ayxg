import Ayxg.Storage.CborArtifact

open Ayxg.Storage.Car (Value)
open Ayxg.Storage.CborArtifact
open Ayxg.QfAbv

private def a := Value.array
private def i (n : Int) := Value.int n
private def s := Value.text
private def wire (ops sorts shapes names nodes roots : Array Value) (p : Value) : Value :=
  a #[s "ayxg-cbor-v1", a ops, a sorts, a shapes, a names, a nodes, a roots, p]

private def one (op : String) (shape : Array String) (names : Array String)
    (fields : Array Value) (payload := a #[i (-1),i 0]) : Value :=
  wire #[s op] #[a #[i 0]] #[a (shape.map s)] (names.map s)
    #[a #[i 0,i 0,a #[],a (#[i 1] ++ fields)]] #[i 0] payload

private def named := one "var" #["name"] #["flag"] #[a #[i (-2),i 0]]
private def ctx : Ctx := [⟨"flag", .bool⟩]
private def reads (v : Value) (Γ : Ctx := ctx) : Bool := (do
  let artifact ← unpack v
  let roots ← artifact.readRoots Γ
  pure (roots.length == 1) : Except String Bool).toOption == some true

#guard reads named
#guard !reads named []
#guard reads (one "var" #["index"] #[] #[i 0])
#guard !reads (one "var" #["index", "name"] #["flag"] #[i 0,a #[i (-2),i 0]])
#guard !reads (one "var" #["name"] #["flag"] #[s "flag"])
#guard !reads (one "var" #["name"] #["flag","unused"] #[a #[i (-2),i 0]])
#guard !reads (one "var" #["name"] #["flag"] #[a #[i (-2),i 0]] (a #[i (-1),i 1]))
#guard !reads (one "bool_lit" #["value"] #[] #[i 1])
#guard !reads (wire #[s "bool_lit"] #[a #[i 0]] #[a #[s "value"]] #[]
  #[a #[i 0,i 0,a #[],a #[i 1,.bool true]],a #[i 0,i 0,a #[i 0],a #[i 1,.bool true]]]
  #[i 1] .null)

private def literal (width : Nat) (p : Value) : Value :=
  wire #[s "bv_lit"] #[a #[i 1,i width]] #[a #[s "value"]] #[]
    #[a #[i 0,i 0,a #[],a #[i 1,p]]] #[i 0] .null

private def wide (bs : Array UInt8) := a #[i (-3),i 0,.bytes ⟨bs⟩]

#guard reads (literal 65 (wide #[1,0,0,0,0,0,0,0,0]))
#guard !reads (literal 64 (wide #[1,0,0,0,0,0,0,0,0]))
#guard !reads (literal 65 (wide #[0,1,0,0,0,0,0,0,0,0]))
#guard !reads (literal 65 (wide #[1]))
