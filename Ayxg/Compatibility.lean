module

public import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section
/-!
A stage view relates a system's concrete endpoints to what an observer can read.
The order on binary relations is pointwise implication.
-/
namespace Compatibility

abbrev Rel (S : Type*) := S → S → Prop

/-- A curried relation and its graph on pairs have the same pointwise order. -/
def Rel.pairs {S : Type*} (p : Rel S) : Set (S × S) := {z | p z.1 z.2}

def Rel.ofPairs {S : Type*} (p : Set (S × S)) : Rel S := fun s t => (s,t) ∈ p

theorem Rel.pairs_gc {S : Type*} : GaloisConnection (@Rel.pairs S) Rel.ofPairs :=
  fun _ _ => ⟨fun h s t => fun e => h (show (s,t) ∈ _ from e), fun h z => h z.1 z.2⟩

theorem Rel.ofPairs_gc {S : Type*} : GaloisConnection (@Rel.ofPairs S) Rel.pairs :=
  fun _ _ => ⟨fun h z => h z.1 z.2, fun h s t => fun e => h (show (s,t) ∈ _ from e)⟩

def RelEquiv {S : Type*} (R Q : Rel S) : Prop := R ≤ Q ∧ Q ≤ R

structure RelGalois (C A : Type*) where
  α : Rel C → Rel A
  γ : Rel A → Rel C
  gc : GaloisConnection α γ

structure StageView (S A : Type*) where
  rel : Rel S
  abs : RelGalois S A

def StageView.observed {S A : Type*} (V : StageView S A) : Rel A :=
  V.abs.α V.rel

/-- Both sides already use the same states. Keep every endpoint. -/
def StageView.direct {S : Type*} (R : Rel S) : StageView S S :=
  ⟨R, id, id, GaloisConnection.id⟩

def Compatible {S T A : Type*} (V : StageView S A) (W : StageView T A) : Prop :=
  RelEquiv V.observed W.observed

theorem direct_iff {S : Type*} {p q : Rel S} :
    Compatible (.direct p) (.direct q) ↔ ∀ s t, p s t ↔ q s t :=
  ⟨fun h s t => ⟨h.1 s t, h.2 s t⟩,
   fun h => ⟨fun s t => (h s t).mp, fun s t => (h s t).mpr⟩⟩

/-- Endpoint pairs witnessed by one reading at both ends. -/
abbrev Ends {S A : Type*} (read : S → A → Prop) :=
  {w : (S × S) × (A × A) // read w.1.1 w.2.1 ∧ read w.1.2 w.2.2}

/-- The right adjoint of preimage quantifies over the whole fiber, including empty fibers.
    For the powerset construction, see `powerSetHyperdoctrine` in
    google-deepmind/formal-papers at 6fbdced1be1cb1154052f19f5ca64052e32dc819,
    PaperLib/CategoryTheory/Logic/Hyperdoctrine.lean. -/
theorem preimage_forall {X Y : Type*} (f : X → Y) :
    GaloisConnection (Set.preimage f) (fun p => {y | ∀ x, f x = y → x ∈ p}) :=
  fun _ _ => Set.subset_kernImage_iff.symm

theorem image_preimage {X Y : Type*} (f : X → Y) :
    GaloisConnection (Set.image f) (Set.preimage f) :=
  fun _ _ => Set.image_subset_iff

/-- Pull back to the witnesses and quantify along the other projection. -/
def StageView.ofReading {S A : Type*} (p : Rel S) (read : S → A → Prop) : StageView S A :=
  let c := fun w : Ends read => w.val.1
  let a := fun w : Ends read => w.val.2
  ⟨p, _, _, ((Rel.pairs_gc.compose (preimage_forall c)).compose
    (image_preimage a)).compose Rel.ofPairs_gc⟩

theorem StageView.observed_iff {S A : Type*} (p : Rel S) (read : S → A → Prop) (x y : A) :
    (StageView.ofReading p read).observed x y ↔ ∃ s t, read s x ∧ p s t ∧ read t y := by
  constructor
  · rintro ⟨⟨⟨st,ab⟩,u,v⟩,e,h⟩
    change ab = (x,y) at h
    subst ab
    exact ⟨_,_,u,e,v⟩
  · rintro ⟨s,t,h,e,k⟩
    exact ⟨⟨((s,t),(x,y)),h,k⟩,e,rfl⟩

theorem StageView.lower_iff {S A : Type*} (p : Rel S) (read : S → A → Prop)
    (q : Rel A) (s t : S) :
    (StageView.ofReading p read).abs.γ q s t ↔
      ∀ x y, read s x → read t y → q x y := by
  constructor
  · exact fun h a b u v => h ⟨((s,t),(a,b)),u,v⟩ rfl
  · rintro h ⟨⟨st,a,b⟩,u,v⟩ eq
    change st = (s,t) at eq
    subst st
    exact h a b u v

/-- Pointwise union of behaviors under one fixed observation.
    This does not close a set of paths under composition. -/
theorem RelGalois.observe_union {S A : Type*} (g : RelGalois S A) (R Q : Rel S) :
    g.α (R ⊔ Q) = g.α R ⊔ g.α Q :=
  g.gc.l_sup

end Compatibility
