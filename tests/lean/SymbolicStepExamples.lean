import Ayxg.LTS.QfAbv.SymbolicStep
import Ayxg.LTS.QfAbv.STSBridge

namespace Ayxg.LTS.QfAbv.SymbolicStepExamples

open _root_.Ayxg.QfAbv

def reg : Ctx := [⟨"x", .bv 8⟩]
def empty : Ctx := []
def input : QFAbvAdapter reg reg :=
  ⟨.boolLit true, .cons (.bvBin .add 8 (.var .here) (.bvLit 8 1)) .nil⟩
def twice : QFAbvStep reg :=
  ⟨.eqBv 8 (.var .here) (.bvLit 8 4),
   .cons (.bvBin .mul 8 (.var .here) (.bvLit 8 2)) .nil⟩
def other : QFAbvStep reg :=
  ⟨.boolNot (.eqBv 8 (.var .here) (.bvLit 8 4)),
   .cons (.bvLit 8 99) .nil⟩

-- Adapters support genuinely heterogeneous source and output contexts.
example : QFAbvAdapter empty reg :=
  ⟨.boolLit true, .cons (.bvLit 8 0) .nil⟩

/-- error: Application type mismatch: The argument
  StateUpdate.identity empty
has type
  StateUpdate empty empty
but is expected to have type
  StateUpdate reg reg
in the application
  { guard := Expr.boolLit true, update := StateUpdate.identity empty }
-/
#guard_msgs in
example : QFAbvStep reg := ⟨.boolLit true, StateUpdate.identity empty⟩

variable [FPInterpretation]

def edgeTwice : SymbolicTransition Unit reg := QFAbvStep.toControlEdge twice
def edgeOther : SymbolicTransition Unit reg := QFAbvStep.toControlEdge other
def model : SymbolicTransitionSystem Unit reg (SymbolicTransition Unit reg) :=
  Ayxg.QfAbv.toControlSystem [twice, other]
def emptyModel : SymbolicTransitionSystem Unit reg (SymbolicTransition Unit reg) :=
  Ayxg.QfAbv.toControlSystem []
private theorem model_edges :
    ((model.transAt ()).observe 2).1 = [edgeTwice, edgeOther] :=
  congrArg Prod.fst (Ayxg.Enumeration.observe_list [edgeTwice, edgeOther])

def first : QFAbvAdapter reg reg :=
  ((model.symbolicStep input).observe 2).1.headD
    ⟨edgeTwice, QFAbvAdapter.identity reg⟩ |>.step
def second : QFAbvAdapter reg reg :=
  ((model.symbolicStep input).observe 2).1.getD 1
    ⟨edgeOther, QFAbvAdapter.identity reg⟩ |>.step

-- The returned family retains source edge order, labels, and both branches.
example : (model.symbolicStep input).Collects
    [⟨edgeTwice, input.composeStep twice⟩, ⟨edgeOther, input.composeStep other⟩] := ⟨2, Ayxg.Enumeration.observe_map_list [edgeTwice, edgeOther] _⟩
example : (emptyModel.symbolicStep input).Collects [] := ⟨0, Ayxg.Enumeration.observe_map_list [] _⟩

-- Composition is (x + 1) * 2 = 8, not x * 2 + 1 = 7.
example : Env.lookup (first.update.eval (.cons (3 : BitVec 8) .nil)) .here = (8 : BitVec 8) := by
  unfold first
  rw [SymbolicTransitionSystem.symbolicStep, Ayxg.Enumeration.observe_map, model_edges]
  rfl
-- Guard tests updated x = 4, rather than original x = 4.
example : Eval.evalBool (.cons (3 : BitVec 8) .nil) first.guard = true := by
  unfold first
  rw [SymbolicTransitionSystem.symbolicStep, Ayxg.Enumeration.observe_map, model_edges]
  rfl
example : Eval.evalBool (.cons (4 : BitVec 8) .nil) first.guard = false := by
  unfold first
  rw [SymbolicTransitionSystem.symbolicStep, Ayxg.Enumeration.observe_map, model_edges]
  rfl
example : Eval.evalBool (.cons (3 : BitVec 8) .nil) second.guard = false := by
  unfold second
  rw [SymbolicTransitionSystem.symbolicStep, Ayxg.Enumeration.observe_map, model_edges]
  rfl
example : Eval.evalBool (.cons (4 : BitVec 8) .nil) second.guard = true := by
  unfold second
  rw [SymbolicTransitionSystem.symbolicStep, Ayxg.Enumeration.observe_map, model_edges]
  rfl
example : Env.lookup (second.update.eval (.cons (4 : BitVec 8) .nil)) .here = (99 : BitVec 8) := by
  unfold second
  rw [SymbolicTransitionSystem.symbolicStep, Ayxg.Enumeration.observe_map, model_edges]
  rfl

-- Input rejection remains rejection even when the source edge is enabled.
def rejected : QFAbvAdapter reg reg := ⟨.boolLit false, input.update⟩
example : Eval.evalBool (.cons (3 : BitVec 8) .nil)
    (((model.symbolicStep rejected).observe 2).1.headD ⟨edgeTwice, input⟩).step.guard = false := by
  rw [SymbolicTransitionSystem.symbolicStep, Ayxg.Enumeration.observe_map, model_edges]
  rfl

-- An empty source system has no concrete labeled transition.
example (ρ : Env reg) (t : Env reg) :
    ¬ (∃ successor ∈ emptyModel.symbolicStep input,
      successor.step.denotes ρ t) := by
  simp [emptyModel, SymbolicTransitionSystem.symbolicStep,
    Ayxg.QfAbv.toControlSystem, SymbolicTransitionSystem.legacy]

-- Memory arrays remain supported, and completeness retains the exact edge.
example {Γinput Γ : Ctx}
    (m : SymbolicTransitionSystem Unit Γ (SymbolicTransition Unit Γ))
    (i : QFAbvAdapter Γinput Γ) (ρ : Env Γinput) (edge : SymbolicTransition Unit Γ)
    (t : Env Γ) (h : Eval.evalBool ρ i.guard = true)
    (step : m.toLTS.Tr ⟨(), i.update.eval ρ⟩ edge ⟨(), t⟩) :
    ∃ successor ∈ m.symbolicStep i,
      successor.edge = edge ∧ successor.step.denotes ρ t :=
  (SymbolicTransitionSystem.symbolicStep_denotes_iff m i ρ edge t).2 ⟨h, step⟩

-- Duplicate edges retain their multiplicity and the stream ends exactly here.
example : ((Ayxg.QfAbv.toControlSystem [twice, twice]).symbolicStep input).Collects
    [⟨edgeTwice, input.composeStep twice⟩, ⟨edgeTwice, input.composeStep twice⟩] := ⟨2, Ayxg.Enumeration.observe_map_list [edgeTwice, edgeTwice] _⟩

open Ayxg Std
private def silentFirst := (Enumeration.ofList [false, true]).flatMap fun enabled =>
  Enumeration.ofIter ((Iter.repeat id enabled).filter id)
#guard (silentFirst.observe 10).1 == [true, true, true]
#print axioms Ayxg.Enumeration.mem_flatMap
#print axioms SymbolicTransitionSystem.symbolicStep_denotes_iff

-- Keep an entry expression over the invocation input. Substituting the
-- current update into it would increment the input variable a second time.
private def exitTest (atEntry : Bool) (_ : StateUpdate reg reg) : Expr reg .bool :=
  if atEntry then .boolLit false else .eqBv 8 (.var .here) (.bvLit 8 3)

#guard ((model.symbolicFirstExits exitTest 0 true input).toList.map fun p =>
  match p.2.guard with
  | .boolAnd _ (.boolLit false) => true
  | _ => false) == [true]

#guard ((model.symbolicFirstExits exitTest 1 true input).toList.map fun p =>
  match p.2.guard with
  | .boolAnd _ (.eqBv _ (.var _) (.bvLit _ 3)) => p.1.length
  | _ => 0) == [1, 1]

end Ayxg.LTS.QfAbv.SymbolicStepExamples
