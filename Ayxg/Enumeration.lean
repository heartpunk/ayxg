module

public import Std
public import Ayxg.CooperativeQueue

@[expose] public section
open Std Mettapedia.Machines.CooperativeQueue
namespace Ayxg.Enumeration

structure Fair (S T A B : Type) where
  spawn : A → Iter (α := T) B
  queue : List (Iter (α := S) A ⊕ Iter (α := T) B)

variable {S T A B : Type} [Iterator S Id A] [Iterator T Id B]

abbrev Job (S T A B : Type) := Iter (α := S) A ⊕ Iter (α := T) B

def visit (spawn : A → Iter (α := T) B) (job : Job S T A B) :
    IterStep (List (Job S T A B)) B :=
  match job with
  | .inl outer =>
    match outer.step.val with
    | .yield next a => .skip [.inl next, .inr (spawn a)]
    | .skip next => .skip [.inl next]
    | .done => .done
  | .inr inner =>
    match inner.step.val with
    | .yield next b => .yield [.inr next] b
    | .skip next => .skip [.inr next]
    | .done => .done

def arrivals (s : Fair S T A B) : List (Job S T A B) :=
  match s.queue with
  | [] => []
  | job :: _ =>
    match visit s.spawn job with
    | .yield jobs _ | .skip jobs => jobs
    | .done => []

def tick (s : Fair S T A B) : Fair S T A B :=
  {s with queue := rotateRetiring false (arrivals s) s.queue}

def advance (s : Fair S T A B) : IterStep (Fair S T A B) B :=
  match s.queue with
  | [] => .done
  | job :: _ =>
    match visit s.spawn job with
    | .yield _ b => .yield (tick s) b
    | .skip _ | .done => .skip (tick s)

instance : Iterator (Fair S T A B) Id B where
  IsPlausibleStep it result :=
    result = (advance it.internalState).mapIterator IterM.mk
  step it := pure (.deflate ⟨(advance it.internalState).mapIterator IterM.mk, rfl⟩)

def fairFlatMap (outer : Iter (α := S) A) (spawn : A → Iter (α := T) B) :
    Iter (α := Fair S T A B) B :=
  ⟨⟨spawn, [.inl outer]⟩⟩

theorem actualStep (s : Fair S T A B) :
    (Iter.mk s : Iter B).step.val = (advance s).mapIterator Iter.mk := by
  have h := (Iter.mk s : Iter B).step.property
  change (Iter.mk s : Iter B).step.val.mapIterator Iter.toIterM =
    (advance s).mapIterator IterM.mk at h
  have e := congrArg (IterStep.mapIterator IterM.toIter) h
  rw [IterStep.mapIterator_mapIterator, IterStep.mapIterator_mapIterator] at e
  change (Iter.mk s : Iter B).step.val.mapIterator id =
    (advance s).mapIterator Iter.mk at e
  rwa [IterStep.mapIterator_id] at e

theorem continues (s : Fair S T A B) (job : Job S T A B) (tail : List (Job S T A B))
    (h : s.queue = job :: tail) :
    (Iter.mk s : Iter B).step.val.successor = some (Iter.mk (tick s)) := by
  rw [actualStep]
  simp only [advance, h]
  cases visit s.spawn job <;> rfl

def after (s : Fair S T A B) : Nat → Fair S T A B
  | 0 => s
  | n+1 => after (tick s) n

def served (s : Fair S T A B) : Nat → List (Job S T A B)
  | 0 => []
  | n+1 =>
    match s.queue with
    | [] => served (tick s) n
    | job :: _ => job :: served (tick s) n

theorem served_eq (s : Fair S T A B) (n : Nat) :
    served s n = servicesRetiring n (fun _ => false)
      (fun i => arrivals (after s i)) s.queue := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [served, ih (tick s)]
    cases h : s.queue <;> simp [h, servicesRetiring, tick, rotateRetiring, after, arrivals]

theorem bounded (s : Fair S T A B) (job : Job S T A B) (h : job ∈ s.queue) :
    ∃ n ≤ s.queue.length, job ∈ served s n := by
  simp only [served_eq]
  exact queued_task_gets_bounded_service_with_retirement _ _ _ _ h

section Exact
variable {X Y : Type} [Iterator X Id Y]

/-- An actual yield, preceded by any finite number of actual steps. -/
inductive Emits (y : Y) : Iter (α := X) Y → Prop where
  | now {i j} : i.step.val = .yield j y → Emits y i
  | later {i j} : i.step.val.successor = some j → Emits y j → Emits y i

theorem awaitHead (s : Fair S T A B) (job : Job S T A B) (b : B)
    (mem : job ∈ s.queue)
    (go : ∀ tail, Emits b (Iter.mk (Fair.mk s.spawn (job :: tail)))) :
    Emits b (Iter.mk s) := by
  obtain ⟨n, bound, hn⟩ := bounded s job mem
  clear mem bound
  induction n generalizing s with
  | zero => simp [served] at hn
  | succ n ih =>
    cases s with
    | mk f q =>
      cases q with
      | nil =>
        have empty : ∀ k, served (Fair.mk (S := S) f []) k = [] := by
          intro k
          induction k with
          | zero => rfl
          | succ k h => exact h
        rw [empty] at hn
        contradiction
      | cons x xs =>
        rw [served, List.mem_cons] at hn
        rcases hn with rfl | h
        · exact go xs
        · exact .later (continues _ x xs rfl) (ih (tick ⟨f, x :: xs⟩) go h)

theorem inArrivals (s : Fair S T A B) (j : Job S T A B)
    (h : j ∈ arrivals s) : j ∈ (tick s).queue := by
  simp only [tick, rotateRetiring]
  cases s.queue <;> simp [h]

theorem innerComplete {i : Iter (α := T) B} {b : B} (e : Emits b i)
    (s : Fair S T A B) (m : Sum.inr i ∈ s.queue) : Emits b (Iter.mk s) := by
  induction e generalizing s with
  | @now i j h =>
    apply awaitHead s _ b m
    intro tail
    apply Emits.now (j := Iter.mk (tick (Fair.mk s.spawn (.inr i :: tail))))
    rw [actualStep]
    simp [advance, visit, h, IterStep.mapIterator]
  | @later i j h _ ih =>
    apply awaitHead s _ b m
    intro tail
    apply Emits.later (continues _ (.inr i) tail rfl)
    apply ih
    apply inArrivals
    cases he : i.step.val <;> simp [he, IterStep.successor] at h
    all_goals subst j; simp [arrivals, visit, he]

theorem outerComplete {i : Iter (α := S) A} {a : A} {b : B} (e : Emits a i)
    (s : Fair S T A B) (m : Sum.inl i ∈ s.queue) (eb : Emits b (s.spawn a)) :
    Emits b (Iter.mk s) := by
  induction e generalizing s with
  | @now i j h =>
    apply awaitHead s _ b m
    intro tail
    apply Emits.later (continues _ (.inl i) tail rfl)
    apply innerComplete eb
    apply inArrivals
    simp [arrivals, visit, h]
  | @later i j h _ ih =>
    apply awaitHead s _ b m
    intro tail
    apply Emits.later (continues _ (.inl i) tail rfl)
    refine ih _ (inArrivals _ _ ?_) eb
    cases he : i.step.val <;> simp [he, IterStep.successor] at h
    all_goals subst j; simp [arrivals, visit, he]
end Exact
def contributes (f : A → Iter (α := T) B) (b : B) : Job S T A B → Prop
  | .inl i => ∃ a, Emits a i ∧ Emits b (f a)
  | .inr i => Emits b i

theorem pullBack (f : A → Iter (α := T) B) (b : B)
    (head j : Job S T A B) (tail : List (Job S T A B))
    (m : j ∈ arrivals ⟨f, head :: tail⟩) (e : contributes f b j) :
    contributes f b head := by
  cases head with
  | inl i =>
    cases h : i.step.val <;> simp [arrivals, visit, h] at m
    · rcases m with rfl | rfl
      · obtain ⟨a, ha, hb⟩ := e
        exact ⟨a, .later (by rw [h]; rfl) ha, hb⟩
      · exact ⟨_, .now h, e⟩
    · subst j
      obtain ⟨a, ha, hb⟩ := e
      exact ⟨a, .later (by rw [h]; rfl) ha, hb⟩
  | inr i =>
    cases h : i.step.val <;> simp [arrivals, visit, h] at m
    all_goals subst j; exact Emits.later (by rw [h]; rfl) e

theorem sound {b : B} {it : Iter (α := Fair S T A B) B} (e : Emits b it) :
    ∃ j ∈ it.internalState.queue, contributes it.internalState.spawn b j := by
  induction e with
  | @now i j h =>
    rcases i with ⟨⟨f, q⟩⟩
    rw [actualStep] at h
    cases q with
    | nil => simp [advance, IterStep.mapIterator] at h
    | cons x xs =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      cases x with
      | inl outer =>
        cases he : outer.step.val <;> simp [advance, visit, he, IterStep.mapIterator] at h
      | inr inner =>
        cases he : inner.step.val <;> simp [advance, visit, he, IterStep.mapIterator] at h
        exact h.2 ▸ Emits.now he
  | @later i k h _ ih =>
    rcases i with ⟨⟨f, q⟩⟩
    cases q with
    | nil => rw [actualStep] at h; contradiction
    | cons x xs =>
      rw [continues _ x xs rfl] at h
      cases h
      obtain ⟨j, m, hj⟩ := ih
      change j ∈ (tick ⟨f, x :: xs⟩).queue at m
      simp only [tick, rotateRetiring, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        List.mem_append] at m
      rcases m with rest | new
      · exact ⟨j, List.mem_cons_of_mem _ rest, hj⟩
      · exact ⟨x, List.mem_cons_self, pullBack f b x j xs new hj⟩

theorem emits_fairFlatMap (outer : Iter (α := S) A) (spawn : A → Iter (α := T) B) (b : B) :
    Emits b (fairFlatMap outer spawn) ↔ ∃ a, Emits a outer ∧ Emits b (spawn a) := by
  constructor
  · intro h
    obtain ⟨j, m, e⟩ := sound h
    simp [fairFlatMap] at m
    subst j
    exact e
  · rintro ⟨a, ha, hb⟩
    exact outerComplete ha ⟨spawn, [.inl outer]⟩ List.mem_cons_self hb

theorem emits_list {Y : Type} (xs : List Y) (y : Y) :
    Emits y xs.iter ↔ y ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro e
      cases e with
      | now h => simp at h
      | later h _ => simp [IterStep.successor] at h
    · simp
  | cons x xs ih =>
    rw [List.mem_cons, ← ih]
    constructor
    · intro e
      cases e with
      | now h =>
        simp at h
        exact .inl h.2.symm
      | later h e =>
        simp [IterStep.successor] at h
        cases h
        exact .inr e
    · rintro (rfl | e)
      · exact .now (j := xs.iter) (by simp)
      · exact .later (by simp [IterStep.successor]) e

end Ayxg.Enumeration

namespace Ayxg

/-- Bundle the iterator's private state type so different inputs may use
different producers. Membership always follows actual executable steps. -/
structure Enumeration (A : Type) where
  State : Type
  inst : Iterator State Id A
  iter : Iter (α := State) A

namespace Enumeration

variable {S A B C : Type}

abbrev ofIter [i : Iterator S Id A] (it : Iter (α := S) A) : Enumeration A :=
  ⟨S, i, it⟩

abbrev ofList (xs : List A) : Enumeration A := ofIter xs.iter

instance : Membership A (Enumeration A) where
  mem xs a := @Emits xs.State A xs.inst a xs.iter

@[simp] theorem mem_ofList {xs : List A} {a : A} : a ∈ ofList xs ↔ a ∈ xs :=
  emits_list xs a

/-- An inner iterator can depend on the outer value, including its state type.
Keep that index with its iterator while the scheduler rotates it. -/
structure Branch (f : A → Enumeration B) (g : B → C) where
  index : A
  it : Iter (α := (f index).State) B

variable {f : A → Enumeration B} {g : B → C}

def branchStep (s : Branch f g) : IterStep (Branch f g) C :=
  letI := (f s.index).inst
  match s.it.step.val with
  | .done => .done
  | .skip j => .skip ⟨s.index, j⟩
  | .yield j b => .yield ⟨s.index, j⟩ (g b)

instance : Iterator (Branch f g) Id C where
  IsPlausibleStep it result :=
    result = (branchStep it.internalState).mapIterator IterM.mk
  step it := pure (.deflate ⟨(branchStep it.internalState).mapIterator IterM.mk, rfl⟩)

def branch (f : A → Enumeration B) (g : B → C) (a : A)
    (it : Iter (α := (f a).State) B) : Iter (α := Branch f g) C :=
  ⟨⟨a, it⟩⟩

theorem branch_step (a : A) (i : Iter (α := (f a).State) B) :
    letI := (f a).inst
    (branch f g a i).step.val = match i.step.val with
      | .done => .done
      | .skip j => .skip (branch f g a j)
      | .yield j b => .yield (branch f g a j) (g b) := by
  letI := (f a).inst
  have h := (branch f g a i).step.property
  change (branch f g a i).step.val.mapIterator Iter.toIterM =
    (branchStep (Branch.mk (f := f) (g := g) a i)).mapIterator IterM.mk at h
  have e := congrArg (IterStep.mapIterator IterM.toIter) h
  rw [IterStep.mapIterator_mapIterator, IterStep.mapIterator_mapIterator] at e
  change (branch f g a i).step.val.mapIterator id =
    (branchStep (Branch.mk (f := f) (g := g) a i)).mapIterator Iter.mk at e
  rw [IterStep.mapIterator_id] at e
  rw [e]
  unfold branchStep
  dsimp only
  cases i.step.val <;> rfl

theorem branch_iff (a : A) (i : Iter (α := (f a).State) B) (c : C) :
    letI := (f a).inst
    Emits c (branch f g a i) ↔ ∃ b, Emits b i ∧ g b = c := by
  letI := (f a).inst
  constructor
  · intro h
    generalize he : branch f g a i = j at h
    induction h generalizing i with
    | now h =>
      rw [← he, branch_step] at h
      cases hi : i.step.val <;> simp [hi] at h
      exact ⟨_, .now hi, h.2⟩
    | later h _ ih =>
      rw [← he, branch_step] at h
      cases hi : i.step.val <;> simp [hi, IterStep.successor] at h
      all_goals
        obtain ⟨b, hb, eq⟩ := ih _ h
        exact ⟨b, .later (by rw [hi]; rfl) hb, eq⟩
  · rintro ⟨b, h, rfl⟩
    induction h with
    | @now i j h => exact .now (j := branch f g a j) (by rw [branch_step, h])
    | @later i j h _ ih =>
      apply Emits.later _ ih
      rw [branch_step]
      cases hi : i.step.val <;> simp [hi, IterStep.successor] at h
      all_goals subst j; rfl

def map (xs : Enumeration A) (g : A → B) : Enumeration B :=
  ofIter (branch (fun _ : Unit => xs) g () xs.iter)

@[simp] theorem mem_map {xs : Enumeration A} {g : A → B} {b : B} :
    b ∈ xs.map g ↔ ∃ a ∈ xs, g a = b :=
  branch_iff (f := fun _ : Unit => xs) (g := g) () xs.iter b

def flatMap (xs : Enumeration A) (f : A → Enumeration B) : Enumeration B :=
  letI := xs.inst
  ofIter (fairFlatMap xs.iter fun a => branch f id a (f a).iter)

@[simp] theorem mem_flatMap {xs : Enumeration A} {f : A → Enumeration B} {b : B} :
    b ∈ xs.flatMap f ↔ ∃ a ∈ xs, b ∈ f a := by
  letI := xs.inst
  refine (emits_fairFlatMap xs.iter (fun a => branch f id a (f a).iter) b).trans ?_
  simp only [branch_iff, id_eq, exists_eq_right]
  rfl

/-- Inspect n scheduler turns and expose the next step. Only .done certifies
that the observed list is complete. -/
def turns {X Y : Type} [Iterator X Id Y] (it : Iter (α := X) Y) :
    Nat → List Y × IterStep (Iter (α := X) Y) Y
  | 0 => ([], it.step.val)
  | n+1 =>
    match it.step.val with
    | .done => ([], .done)
    | .skip j => turns j n
    | .yield j y =>
      let rest := turns j n
      (y :: rest.1, rest.2)

def observe (xs : Enumeration A) (n : Nat) :
    List A × IterStep (Iter (α := xs.State) A) A :=
  letI := xs.inst
  turns xs.iter n

theorem observe_map (xs : Enumeration A) (g : A → B) (n : Nat) :
    ((xs.map g).observe n).1 = (xs.observe n).1.map g := by
  letI := xs.inst
  suffices ∀ i : Iter (α := xs.State) A,
      (turns (branch (fun _ : Unit => xs) g () i) n).1 =
      (turns i n).1.map g from this xs.iter
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    rw [turns, turns, branch_step]
    cases i.step.val <;> simp [ih]

theorem observe_list (xs : List A) :
    (ofList xs).observe xs.length = (xs, .done) := by
  change turns xs.iter xs.length = _
  induction xs with
  | nil => simp [turns]
  | cons x xs ih => simp [turns, ih]

theorem observe_map_list (xs : List A) (g : A → B) :
    ((ofList xs).map g).observe xs.length = (xs.map g, .done) := by
  suffices ∀ ys : List A,
      turns (branch (fun _ : Unit => ofList xs) g () ys.iter) ys.length =
        (ys.map g, .done) from this xs
  intro ys
  induction ys with
  | nil =>
    rw [List.length_nil, turns, branch_step (f := fun _ : Unit => ofList xs) (g := g) () _]
    simp
  | cons y ys ih =>
    rw [List.length_cons, turns, branch_step (f := fun _ : Unit => ofList xs) (g := g) () _]
    simp [ih]

/-- Force the entire enumeration for finite artifact serialization. This
consumer can run forever and is never used to define membership. -/
def toList (xs : Enumeration A) : List A :=
  letI := xs.inst
  xs.iter.toList

def Collects (xs : Enumeration A) (values : List A) : Prop :=
  ∃ n, xs.observe n = (values, .done)

end Enumeration
end Ayxg
