import Ayxg.WeakBisimulation

open Ayxg.LTS

namespace WeakBisimulationRegression

private def loop : System Unit Unit where
  Tr _ label _ := label = none

private def halt : System Unit Unit where
  Tr _ _ _ := False

-- Both systems admit the empty trace. Only the loop can diverge.
example : HasTrace loop () [] ∧ HasTrace halt () [] ∧ ¬ Bisimilar loop halt () () := by
  refine ⟨⟨(), .nil (.refl _)⟩, ⟨(), .nil (.refl _)⟩, ?_⟩
  intro related
  have spins : Diverges loop () := ⟨fun _ => (), rfl, fun _ => rfl⟩
  obtain ⟨_, _, step⟩ := related.divergence.mp spins
  exact step 0

-- Reading a related pair after a trace preserves the observations at both ends.
example {S T E A : Type} {m : System S E} {n : System T E} {R : S → T → Prop}
    (h : WeakBisimulation m n R) (f : S → A) (g : T → A)
    (agree : ∀ s t, R s t → f s = g t) {s : S} {t : T} (paired : R s t)
    (events : List E) :
    Compatibility.Compatible
      (.ofReading (fun u v => u = s ∧ Trace m u events v) (fun u x => f u = x))
      (.ofReading (fun u v => u = t ∧ Trace n u events v) (fun u x => g u = x)) := by
  apply h.compatible _ paired events
  intro u v rel x
  rw [agree u v rel]

#print axioms WeakBisimulation.trace
#print axioms WeakBisimulation.compatible
#print axioms WeakBisimulation.divergentTraces
#print axioms Bisimilar.divergence

end WeakBisimulationRegression
