module

public import Std.Data.TreeMap
public import Ayxg.QfAbv.SymbolicLabel

@[expose] public section

namespace Ayxg
namespace LTS
namespace QfAbv

variable [_root_.Ayxg.QfAbv.FPInterpretation]

open _root_.Ayxg.QfAbv

/-- Flat QF_ABV configuration for the current symbolic transition system.

`control` is a control value. `env` is the QF_ABV environment value. Neither
field is a K-style cell, and this structure is intentionally not a K cell
configuration. If/when this project needs literal cells, model them explicitly. -/
structure Config (C : Type) (Γ : Ctx) where
  control : C
  env : Env Γ

/-- Value-owned semantics for a complete symbolic edge type.

The record deliberately exposes only the edge source, its QF_ABV
guard/update payload, and its next-control computation. Guard evaluation,
simultaneous environment update, complete successor construction, and
relational denotation remain centralized below. -/
structure SymbolicEdgeSemantics (C : Type) (Γ : Ctx) (E : Type) where
  source : E → C
  symbolicLabel : E → SymbolicLabel Γ
  nextControl : E → Config C Γ → C

namespace SymbolicEdgeSemantics

/-- Apply an edge's target/control computation and simultaneous update to the
same pre-state configuration. -/
def nextConfig {C : Type} {Γ : Ctx} {E : Type}
    (sem : SymbolicEdgeSemantics C Γ E) (edge : E)
    (sourceCfg : Config C Γ) : Config C Γ :=
  { control := sem.nextControl edge sourceCfg
    env := (sem.symbolicLabel edge).update.eval sourceCfg.env }

/-- Central relational meaning of a symbolic edge. -/
def denotes {C : Type} {Γ : Ctx} {E : Type}
    (sem : SymbolicEdgeSemantics C Γ E) (edge : E)
    (sourceCfg successorCfg : Config C Γ) : Prop :=
  sem.source edge = sourceCfg.control
    ∧ Eval.evalBool sourceCfg.env (sem.symbolicLabel edge).guard = true
    ∧ sem.nextConfig edge sourceCfg = successorCfg

/-- A denoting edge's projected symbolic label denotes the environment
projection of the complete endpoint configurations. -/
theorem denotes_symbolicLabel {C : Type} {Γ : Ctx} {E : Type}
    {sem : SymbolicEdgeSemantics C Γ E} {edge : E}
    {sourceCfg successorCfg : Config C Γ}
    (h : sem.denotes edge sourceCfg successorCfg) :
    (sem.symbolicLabel edge).denotes sourceCfg.env successorCfg.env := by
  rcases h with ⟨_, hguard, hnext⟩
  constructor
  · exact hguard
  · rw [← hnext]
    rfl

end SymbolicEdgeSemantics

/-- Symbolic transition edge over a typed QF_ABV environment.

The source and target are graph/control-flow structure; `label` is the symbolic
guard/update transformer payload. -/
structure SymbolicTransition (C : Type) (Γ : Ctx) where
  src : C
  tgt : Option C
  label : SymbolicLabel Γ

namespace SymbolicTransition

/-- Canonical semantics for the legacy concrete/retain-control edge.

The public `tgt := none` convention deliberately retains the incoming control
value. -/
def edgeSemantics {C : Type} {Γ : Ctx} :
    SymbolicEdgeSemantics C Γ (SymbolicTransition C Γ) where
  source := SymbolicTransition.src
  symbolicLabel := SymbolicTransition.label
  nextControl := fun edge sourceCfg => edge.tgt.getD sourceCfg.control

omit [FPInterpretation] in
@[simp] theorem edgeSemantics_source {C : Type} {Γ : Ctx}
    (edge : SymbolicTransition C Γ) :
    edgeSemantics.source edge = edge.src := rfl

omit [FPInterpretation] in
@[simp] theorem edgeSemantics_symbolicLabel {C : Type} {Γ : Ctx}
    (edge : SymbolicTransition C Γ) :
    edgeSemantics.symbolicLabel edge = edge.label := rfl

omit [FPInterpretation] in
@[simp] theorem edgeSemantics_nextControl {C : Type} {Γ : Ctx}
    (edge : SymbolicTransition C Γ) (sourceCfg : Config C Γ) :
    edgeSemantics.nextControl edge sourceCfg =
      edge.tgt.getD sourceCfg.control := rfl

/-- Compose the symbolic labels carried by a nonempty transition path.

This deliberately summarizes only the QF_ABV guard/update payloads. It does
not construct a summary transition edge or summarize control movement. -/
def composeLabels {C : Type} {Γ : Ctx} (head : SymbolicTransition C Γ)
    (tail : List (SymbolicTransition C Γ)) : SymbolicLabel Γ :=
  SymbolicLabel.composeNonempty head.label (tail.map SymbolicTransition.label)

/-- Apply a symbolic transition's update and target convention. -/
def nextConfig {C : Type} {Γ : Ctx} (t : SymbolicTransition C Γ)
    (s : Config C Γ) : Config C Γ :=
  { control := t.tgt.getD s.control
    env := t.label.update.eval s.env }

theorem nextConfig_eq {C : Type} {Γ : Ctx}
    (t : SymbolicTransition C Γ) (sourceCfg : Config C Γ) :
    t.nextConfig sourceCfg =
      { control := t.tgt.getD sourceCfg.control
        env := t.label.update.eval sourceCfg.env } := rfl

@[simp] theorem edgeSemantics_nextConfig {C : Type} {Γ : Ctx}
    (t : SymbolicTransition C Γ) (sourceCfg : Config C Γ) :
    edgeSemantics.nextConfig t sourceCfg = t.nextConfig sourceCfg := rfl

/-- Relational meaning of a symbolic transition edge. -/
def denotes {C : Type} {Γ : Ctx} (t : SymbolicTransition C Γ)
    (s s' : Config C Γ) : Prop :=
  edgeSemantics.denotes t s s'

/-- A denoting symbolic transition's label denotes the environment projection
of the endpoint configurations. -/
theorem denotes_label {C : Type} {Γ : Ctx} {t : SymbolicTransition C Γ}
    {s s' : Config C Γ} (h : t.denotes s s') : t.label.denotes s.env s'.env := by
  exact SymbolicEdgeSemantics.denotes_symbolicLabel h

/-- Regression theorem for the latent legacy retain-control convention. -/
theorem nextConfig_control_of_tgt_none {C : Type} {Γ : Ctx}
    (t : SymbolicTransition C Γ) (sourceCfg : Config C Γ)
    (h : t.tgt = none) :
    (t.nextConfig sourceCfg).control = sourceCfg.control := by
  simp [nextConfig, h]

end SymbolicTransition

end QfAbv
end LTS
end Ayxg

namespace Ayxg.LTS.QfAbv
namespace ControlIndex
open Ayxg.QfAbv
variable {Γ Δ : Ctx} {E : Type} [FPInterpretation]

/-- The source expression may only refine lookup on an enabled edge. -/
structure IndexedEdge (sem : SymbolicEdgeSemantics Unit Γ E) (view : Subst Δ Γ) where
  edge : E
  sourceControl : Subst Δ Γ
  sourceControl_correct : ∀ env, Eval.evalBool env (sem.symbolicLabel edge).guard = true →
    Subst.eval sourceControl env = Subst.eval view env


/-- A literal first coordinate gives a bucket. Other coordinates remain in the guard. -/
def siteKey {Γ : Ctx} : {Δ : Ctx} → Subst Δ Γ → Option Nat
  | [], _ => some 0
  | ⟨_, sort⟩ :: _, view => by
      cases sort with
      | bv width =>
          exact match view .here with
            | .bvLit _ value => some (BitVec.ofNat width value).toNat
            | _ => none
      | bool =>
          exact match view .here with
            | .boolLit value => some (if value then 1 else 0)
            | _ => none
      | _ => exact none

def readKey : {Δ : Ctx} → Env Δ → Option Nat
  | [], _ => some 0
  | ⟨_, sort⟩ :: _, env => by
      cases sort with
      | bv _ => exact some (Env.lookup env .here).toNat
      | bool => exact some (if Env.lookup env .here then 1 else 0)
      | _ => exact none

theorem siteKey_sound (v : Subst Δ Γ) (env : Env Γ) (h : siteKey v = some k) :
    readKey (Subst.eval v env) = some k := by
  cases Δ with
  | nil => exact h
  | cons d ds =>
    cases d with
    | mk name s =>
      cases s <;> simp [siteKey] at h
      all_goals
        simp only [readKey, Subst.eval_lookup]
        split at h <;> simp_all [Eval.eval]


open Ayxg.QfAbv
end ControlIndex
end Ayxg.LTS.QfAbv
namespace Ayxg.LTS.QfAbv.ControlIndex
open Ayxg.QfAbv
variable {α : Type}

/-- Buckets preserve input order. The none bucket must accompany every lookup. -/
abbrev Table (α : Type) := Std.TreeMap (Option Nat) (List α)

def bucket (t : Table α) (k : Option Nat) := (t.get? k).getD []

def build (key : α → Option Nat) (xs : List α) : Table α :=
  xs.foldr (fun x t => t.insert (key x) (x :: bucket t (key x))) {}

theorem bucket_build (key : α → Option Nat) (xs : List α) (k : Option Nat) :
    bucket (build key xs) k = xs.filter (fun x => key x == k) := by
  induction xs with
  | nil => simp [bucket, build]
  | cons x xs ih =>
    change bucket ((build key xs).insert (key x) (x :: bucket (build key xs) (key x))) k = _
    by_cases h : key x = k <;> simp [bucket, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, h] at * <;> exact ih

def earlier (a b : α × Nat) : Bool := a.2 ≤ b.2

private theorem merge_filters (xs : List (α × Nat)) (p q : α × Nat → Bool)
    (disjoint : ∀ x, p x = true → q x = false)
    (sorted : xs.Pairwise (fun x y => x.2 < y.2)) :
    (xs.filter p).merge (xs.filter q) earlier = xs.filter (fun x => p x || q x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lt, rest⟩ := List.pairwise_cons.mp sorted
    specialize ih rest
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, disjoint x hp, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
      rw [← ih]
      cases h : xs.filter q with
      | nil => simp
      | cons y ys =>
        have he := lt y (List.mem_filter.mp (show y ∈ xs.filter q by simp [h])).1
        rw [List.cons_merge_cons_pos _ _ _ (by simpa [earlier] using he.le)]
    | false =>
      cases hq : q x with
      | false => simpa [hp,hq] using ih
      | true =>
        simp only [List.filter_cons, hp, hq, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
        rw [← ih]
        cases h : xs.filter p with
        | nil => simp
        | cons y ys =>
          have he := lt y (List.mem_filter.mp (show y ∈ xs.filter p by simp [h])).1
          rw [List.cons_merge_cons_neg _ _ _ (by simpa [earlier] using Nat.not_le.mpr he)]

def select (t : Table (α × Nat)) : List Nat → List (α × Nat)
  | [] => bucket t none
  | k :: ks => (bucket t (some k)).merge (select t (ks.filter (· != k))) earlier
termination_by ks => ks.length
decreasing_by simp_wf; exact List.length_filter_le ..

theorem select_build (key : α → Option Nat) (xs : List (α × Nat))
    (sorted : xs.Pairwise (fun x y => x.2 < y.2)) (ks : List Nat) :
    select (build (key ∘ Prod.fst) xs) ks =
      xs.filter (fun x => (key x.1).elim true (fun k => ks.contains k)) := by
  induction ks using select.induct with
  | case1 =>
    rw [select, bucket_build]
    apply List.filter_congr
    intro x _
    cases h : key x.1 <;> simp [Function.comp,h]
  | case2 k ks ih =>
    simp at ih
    rw [select, bucket_build, ih, merge_filters _ _ _ _ sorted]
    · apply List.filter_congr
      intro x _
      cases h : key x.1 with
      | none => simp [Function.comp,h]
      | some j =>
        by_cases e : j = k <;> simp [Function.comp,h,e]
    · intro x hx
      simp [Function.comp] at hx
      simp [hx]

variable {Γ Δ : Ctx} {E : Type} [FPInterpretation]
    {sem : SymbolicEdgeSemantics Unit Γ E} {view : Subst Δ Γ}

/-- Keep the source enumeration for the unknown-key case. The explicit
batch prevents compiler eta expansion from rebuilding the index per step. -/
structure Batch (sem : SymbolicEdgeSemantics Unit Γ E) (view : Subst Δ Γ) where
  edges : List (IndexedEdge sem view)
  table : Table (IndexedEdge sem view × Nat)
  exactTable : table = build ((fun e : IndexedEdge sem view => siteKey e.sourceControl) ∘ Prod.fst) edges.zipIdx

/-- Prepare once from a finite batch. Occurrence ordinals keep repeated labels distinct. -/
def prepare (xs : List (IndexedEdge sem view)) : Batch sem view :=
  ⟨xs, build ((fun e : IndexedEdge sem view => siteKey e.sourceControl) ∘ Prod.fst) xs.zipIdx, rfl⟩

def enabled (env : Env Γ) (e : IndexedEdge sem view) :=
  Eval.evalBool env (sem.symbolicLabel e.edge).guard

theorem enabled_select (xs : List (IndexedEdge sem view)) (env : Env Γ)
    (ks : List Nat) (covers : ∀ k, readKey (Subst.eval view env) = some k → k ∈ ks) :
    ((select (prepare xs).table ks).map Prod.fst).filter (enabled env) = xs.filter (enabled env) := by
  have sorted : xs.zipIdx.Pairwise (fun x y => x.2 < y.2) := by
    rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
    exact List.pairwise_lt_range' 1
  simp only [prepare]
  rw [select_build (fun e : IndexedEdge sem view => siteKey e.sourceControl) _ sorted,
    List.filter_map, List.filter_filter]
  conv => rhs; rw [← List.zipIdx_map_fst 0 xs, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply]
  cases h : enabled env x.1 with
  | false => simp
  | true =>
    cases hk : siteKey x.1.sourceControl with
    | none => rfl
    | some k =>
      have he := siteKey_sound _ env hk
      rw [x.1.sourceControl_correct env h] at he
      simp [covers k he]

/-- The lookup is prepared outside the step loop. Only the first control
coordinate is read. Every candidate still passes through its original guard. -/
def concrete (batch : Batch sem view) : Env Γ → List E :=
  let t := batch.table
  fun env =>
    let ks := (readKey (Subst.eval view env)).toList
    (((select t ks).map Prod.fst).filter (enabled env)).map IndexedEdge.edge

theorem concrete_eq (xs : List (IndexedEdge sem view)) (env : Env Γ) :
    concrete (prepare xs) env = (xs.filter (enabled env)).map IndexedEdge.edge := by
  simp only [concrete]
  rw [enabled_select]
  intro k h
  simp [h]

/-- Finite possible addresses through nested conditional dispatch. The
condition can be arbitrary. Unknown arms prevent exclusion. -/
def addresses {w : Nat} : Expr Γ (.bv w) → Option (List Nat)
  | .bvLit _ n => some [(BitVec.ofNat w n).toNat]
  | .ite _ t f => do
      let left ← addresses t
      let right ← addresses f
      return left ++ right
  | _ => none

theorem addresses_cover {w : Nat} (e : Expr Γ (.bv w)) (env : Env Γ)
    (h : addresses e = some ks) : (Eval.eval env e).toNat ∈ ks := by
  induction e using addresses.induct generalizing ks with
  | case1 n => simp [addresses] at h; subst ks; simp [Eval.eval]
  | case2 c t f ih₁ ih₂ =>
    simp [addresses, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, r, hr, rfl⟩ := h
    rw [Eval.eval]
    split
    · exact List.mem_append_left _ (ih₁ hl)
    · exact List.mem_append_right _ (ih₂ hr)
  | case3 e h₁ h₂ => simp [addresses] at h


/-- Project the first coordinate through the current symbolic store. -/
def possibleKeys {Ι : Ctx} (store : Subst Γ Ι) :
    {Δ : Ctx} → Subst Δ Γ → Option (List Nat)
  | [], _ => some [0]
  | ⟨_, sort⟩ :: _, v => by
    cases sort with
    | bv _ => exact addresses ((v .here).subst store)
    | bool => exact match (v .here).subst store with
      | .boolLit b => some [if b then 1 else 0]
      | _ => some [0, 1]
    | _ => exact none

theorem possibleKeys_cover {Ι : Ctx} (store : Subst Γ Ι) (v : Subst Δ Γ)
    (env : Env Ι) (h : possibleKeys store v = some ks)
    (hk : readKey (Subst.eval v (Subst.eval store env)) = some k) : k ∈ ks := by
  cases Δ with
  | nil => simp [possibleKeys] at h; simp [readKey] at hk; simp [← h, ← hk]
  | cons d ds =>
    cases d with
    | mk name s =>
      cases s <;> simp only [possibleKeys] at h <;> try contradiction
      all_goals
        simp only [readKey, Subst.eval_lookup, ← Expr.eval_subst, Option.some.injEq] at hk
        subst k
        first
        | exact addresses_cover _ env h
        | split at h
          · rename_i b eq
            cases h
            rw [eq, Eval.eval]
            simp
          · cases h
            split <;> simp

/-- A symbolic store with no finite key approximation retains the batch. -/
def symbolic {Ι : Ctx} (batch : Batch sem view) :
    Subst Γ Ι → List (IndexedEdge sem view) :=
  let t := batch.table
  fun store =>
    match possibleKeys store view with
    | none => batch.edges
    | some ks => (select t ks).map Prod.fst

theorem symbolic_eq {Ι : Ctx} (xs : List (IndexedEdge sem view)) (store : Subst Γ Ι)
    (env : Env Ι) :
    (symbolic (prepare xs) store).filter (enabled (Subst.eval store env)) =
      xs.filter (enabled (Subst.eval store env)) := by
  simp only [symbolic]
  split
  · rfl
  · rename_i ks h
    exact enabled_select xs _ ks (fun _ => possibleKeys_cover store view env h)

/-- Execute every enabled occurrence, retaining its original label and
evaluating simultaneous updates in the pre-state. -/
def successors (batch : Batch sem view) : Config Unit Γ → List (E × Config Unit Γ) :=
  let lookup := concrete batch
  fun cfg => (lookup cfg.env).map (fun e => (e, sem.nextConfig e cfg))

theorem mem_successors (xs : List (IndexedEdge sem view)) (cfg dst : Config Unit Γ) (e : E) :
    (e, dst) ∈ successors (prepare xs) cfg ↔ e ∈ xs.map IndexedEdge.edge ∧ sem.denotes e cfg dst := by
  simp only [successors, concrete_eq, List.mem_map, List.mem_filter, Prod.mk.injEq,
    SymbolicEdgeSemantics.denotes, enabled]
  constructor
  · rintro ⟨_, ⟨x, ⟨hx, hg⟩, rfl⟩, rfl, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, trivial, hg, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, _, hg, rfl⟩
    exact ⟨_, ⟨x, ⟨hx, hg⟩, rfl⟩, rfl, rfl⟩

end Ayxg.LTS.QfAbv.ControlIndex
