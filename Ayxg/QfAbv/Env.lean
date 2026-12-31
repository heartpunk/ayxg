module

public import Std.Data.TreeMap.Lemmas
public import Ayxg.QfAbv.Ast
public import Ayxg.QfAbv.FPValue

namespace Ayxg.QfAbv

@[expose] public section

/-- The base can be any initial array, including a loaded image.
    Subsequent stores replace an address in one persistent index. -/
structure Mem.Rep (iw vw : Nat) where
  base : BitVec iw → BitVec vw
  writes : Std.TreeMap Nat (BitVec vw)

def Mem.Rep.read (m : Mem.Rep iw vw) (i : BitVec iw) : BitVec vw :=
  match m.writes[i.toNat]? with
  | some v => v
  | none => m.base i

/-- Arrays are still equal exactly when they agree at every address. -/
def Mem (iw vw : Nat) := Quot (fun a b : Mem.Rep iw vw => a.read = b.read)

namespace Mem
variable {iw vw : Nat}

def read : Mem iw vw → BitVec iw → BitVec vw :=
  Quot.lift Rep.read (fun _ _ h => h)

instance : CoeFun (Mem iw vw) (fun _ => BitVec iw → BitVec vw) := ⟨read⟩

def ofFn (f : BitVec iw → BitVec vw) : Mem iw vw := Quot.mk _ ⟨f, ∅⟩

@[simp] theorem read_ofFn (f : BitVec iw → BitVec vw) (i : BitVec iw) :
    ofFn f i = f i := rfl

@[ext] theorem ext {m n : Mem iw vw} (h : ∀ i, m i = n i) : m = n := by
  induction m using Quot.inductionOn with
  | _ a =>
    induction n using Quot.inductionOn with
    | _ b => exact Quot.sound (show a.read = b.read from funext h)

def Rep.write (m : Rep iw vw) (i : BitVec iw) (v : BitVec vw) : Rep iw vw :=
  { m with writes := m.writes.insert i.toNat v }

theorem Rep.read_write (m : Rep iw vw) (i : BitVec iw) (v : BitVec vw) (j : BitVec iw) :
    (m.write i v).read j = if j = i then v else m.read j := by
  have eq : compare i.toNat j.toNat = .eq ↔ j = i := by
    rw [Nat.compare_eq_eq, BitVec.toNat_inj, eq_comm]
  simp only [Rep.read, Rep.write, Std.TreeMap.getElem?_insert, eq]
  by_cases h : j = i <;> simp only [h, ↓reduceIte]

def store (m : Mem iw vw) (i : BitVec iw) (v : BitVec vw) : Mem iw vw :=
  Quot.lift (fun r : Rep iw vw => (Quot.mk _ (r.write i v) : Mem iw vw)) (by
    intro a b h
    apply Quot.sound
    change a.read = b.read at h
    funext j
    rw [Rep.read_write, Rep.read_write, h]) m

@[simp] theorem read_store (m : Mem iw vw) (i : BitVec iw) (v : BitVec vw) (j : BitVec iw) :
    store m i v j = if j = i then v else m j := by
  induction m using Quot.inductionOn with
  | _ r => exact r.read_write i v j

end Mem
end

/-- Semantic carrier of a QF_ABV sort. -/
public abbrev Denote : TermSort → Type
  | .bool => Bool
  | .bv w => BitVec w
  | .array iw vw => Mem iw vw
  | .fp f => FPValue f
  | .roundingMode => RoundingMode

/-- A total typed environment assigning every declaration in a context its value. -/
public inductive Env : Ctx → Type where
  | nil : Env []
  | cons {d : Decl} {Γ : Ctx} : Denote d.sort → Env Γ → Env (d :: Γ)

namespace Env

/-- Total lookup for typed de Bruijn variables. -/
@[expose] public def lookup : {Γ : Ctx} → Env Γ → Var Γ s → Denote s
  | [], .nil, x => nomatch x
  | _ :: _, .cons v _, .here => v
  | _ :: _, .cons _ env, .there x => lookup env x

end Env

end Ayxg.QfAbv
