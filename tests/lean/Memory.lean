import Ayxg.QfAbv.Eval

open Ayxg.QfAbv

-- Different histories yielding the same array must give equal semantic values.
example (m : Mem iw vw) (i : BitVec iw) (v : BitVec vw) :
    Eval.memStore (Eval.memStore m i v) i (m i) = m := by
  apply Mem.ext
  intro j
  simp only [Eval.memStore_eq_store, Mem.read_store]
  by_cases h : j = i <;> simp [h]

-- Exercise compiled stores, including misses, overwrites and a shared predecessor.
private def checkStores : Bool := Id.run do
  let base : Mem 64 8 := Mem.ofFn fun i => i.truncate 8
  let saved := Eval.memStore base 3 42
  let mut m := saved
  for i in [0:20000] do
    m := Eval.memStore m (BitVec.ofNat 64 (i % 4096)) (BitVec.ofNat 8 (i / 4096))
    if Eval.memLoad m 65535 != 255 then return false
  return base 3 == 3 && saved 3 == 42 && m 3 == 4 && m 4095 == 3

#guard checkStores
#print axioms Eval.memStore_eq_store
