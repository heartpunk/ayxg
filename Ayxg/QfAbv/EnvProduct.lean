module

public import Ayxg.QfAbv.Subst

@[expose] public section

namespace Ayxg.QfAbv

/-- SMT expressions see both states in a single typed environment. -/
def pairEnv {A B : Ctx} : Env A → Env B → Env (A ++ B)
  | .nil, right => right
  | .cons value rest, right => .cons value (pairEnv rest right)

/-- Typed embeddings used when composing the existing state correspondences. -/
def leftVar : {A B : Ctx} → Var A s → Var (A ++ B) s
  | _ :: _, _, .here => .here
  | _ :: _, _, .there v => .there (leftVar v)

def rightVar (A : Ctx) {B : Ctx} (v : Var B s) : Var (A ++ B) s :=
  match A with
  | [] => v
  | _ :: rest => .there (rightVar rest v)

/-- Recover the two environments without changing either state space. -/
def splitEnv : (A : Ctx) → Env (A ++ B) → Env A × Env B
  | [], env => (.nil, env)
  | _ :: rest, .cons value env =>
    let halves := splitEnv rest env
    (.cons value halves.1, halves.2)

theorem split_pair (a : Env A) (b : Env B) :
    splitEnv A (pairEnv a b) = (a, b) := by
  induction a with
  | nil => rfl
  | cons value rest ih => simp [pairEnv, splitEnv, ih]

theorem pair_split (A : Ctx) (state : Env (A ++ B)) :
    pairEnv (splitEnv A state).1 (splitEnv A state).2 = state := by
  induction A with
  | nil => rfl
  | cons decl rest ih =>
    cases state with
    | cons value state => simp [splitEnv, pairEnv, ih]

theorem exists_pair (state : Env (A ++ B)) :
    ∃ a : Env A, ∃ b : Env B, state = pairEnv a b :=
  ⟨(splitEnv A state).1, (splitEnv A state).2, (pair_split A state).symm⟩

theorem pair_eq_iff (a c : Env A) (b d : Env B) :
    pairEnv a b = pairEnv c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have parts := congrArg (splitEnv A) h
    simpa only [split_pair, Prod.mk.injEq] using parts
  · rintro ⟨rfl, rfl⟩
    rfl

variable [FPInterpretation]
omit [FPInterpretation] in
theorem pair_lookup_left {A B : Ctx} (a : Env A) (b : Env B) (v : Var A s) :
    Env.lookup (pairEnv a b) (leftVar v) = Env.lookup a v := by
  induction v with
  | here => cases a; rfl
  | there v ih => cases a with | cons x a => exact ih a

theorem eval_left (e : Expr A s) (a : Env A) (b : Env B) :
    Eval.eval (pairEnv a b) (e.rename leftVar) = Eval.eval a e := by
  apply Expr.eval_rename
  intro sort v
  exact pair_lookup_left a b v

end Ayxg.QfAbv
