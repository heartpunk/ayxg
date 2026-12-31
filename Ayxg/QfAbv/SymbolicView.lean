module

public import Ayxg.QfAbv.EnvProduct

@[expose] public section

namespace Ayxg.QfAbv

/-- A symbolic view assigns a source expression to each slot of a decoded view.
This is substitution for a relation, not a transition between state spaces. -/
abbrev SymbolicView (source view : Ctx) := Subst view source
namespace SymbolicView

def nil : SymbolicView source [] := fun v => nomatch v

def cons (head : Expr source d.sort) (tail : SymbolicView source rest) :
    SymbolicView source (d :: rest) := fun v => match v with
  | .here => head
  | .there v => tail v

def append : {A B : Ctx} → SymbolicView Γ A → SymbolicView Γ B → SymbolicView Γ (A ++ B)
  | [], _, _, right => right
  | _ :: _, _, left, right => cons (left .here) (append (fun v => left (.there v)) right)

variable [FPInterpretation]
theorem eval_append (a : SymbolicView Γ A) (b : SymbolicView Γ B) (env : Env Γ) :
    Subst.eval (append a b) env = pairEnv (Subst.eval a env) (Subst.eval b env) := by
  induction A with
  | nil => rfl
  | cons d tail ih => exact congrArg (Env.cons (Eval.eval env (a .here))) (ih _)

/-- Project a symbolic view without evaluating it. -/
def take (A : Ctx) (view : SymbolicView Γ (A ++ B)) : SymbolicView Γ A :=
  fun v => view (leftVar v)

def drop (A : Ctx) (view : SymbolicView Γ (A ++ B)) : SymbolicView Γ B :=
  fun v => view (rightVar A v)

theorem eval_take (A : Ctx) (view : SymbolicView Γ (A ++ B)) (env : Env Γ) :
    Subst.eval (take A view) env = (splitEnv A (Subst.eval view env)).1 := by
  induction A with
  | nil => rfl
  | cons d tail ih => exact congrArg (Env.cons (Eval.eval env (view .here))) (ih (fun v => view (.there v)))

theorem eval_drop (A : Ctx) (view : SymbolicView Γ (A ++ B)) (env : Env Γ) :
    Subst.eval (drop A view) env = (splitEnv A (Subst.eval view env)).2 := by
  induction A with
  | nil => rfl
  | cons d tail ih => exact ih (fun v => view (.there v))

omit [FPInterpretation] in
theorem env_ext : {Γ : Ctx} → (a b : Env Γ) →
    (∀ {s} (v : Var Γ s), Env.lookup a v = Env.lookup b v) → a = b
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons x xs, .cons y ys, h => by
    have hh := h .here
    have ht := env_ext xs ys (fun v => h (.there v))
    cases hh
    cases ht
    rfl

theorem eval_vars (env : Env Γ) :
    Subst.eval (fun v => Expr.var v) env = env := by
  apply env_ext
  intro s v
  rw [Subst.eval_lookup]
  rfl

omit [FPInterpretation] in
theorem lookup_right (a : Env A) (b : Env B) (v : Var B s) :
    Env.lookup (pairEnv a b) (rightVar A v) = Env.lookup b v := by
  induction a with
  | nil => rfl
  | cons value rest ih => exact ih

theorem eval_right (a : Env A) (b : Env B) :
    Subst.eval (fun v => Expr.var (rightVar A v)) (pairEnv a b) = b := by
  apply env_ext
  intro s v
  rw [Subst.eval_lookup]
  exact lookup_right a b v

/-- Bind a component relation to actual source and target expressions. -/
def bind (source : SymbolicView Γ A) (target : SymbolicView Γ B)
    (constraint : Expr (A ++ B) .bool) : Expr Γ .bool :=
  constraint.subst (append source target)

theorem eval_bind (source : SymbolicView Γ A) (target : SymbolicView Γ B)
    (constraint : Expr (A ++ B) .bool) (env : Env Γ) :
    Eval.evalBool env (bind source target constraint) =
      Eval.evalBool (pairEnv (Subst.eval source env) (Subst.eval target env)) constraint := by
  unfold bind Eval.evalBool
  rw [Expr.eval_subst, eval_append]
end SymbolicView

macro "view![" xs:term,* "]" : term => do
  let mut result ← `(SymbolicView.nil)
  for x in xs.getElems.reverse do
    result ← `(SymbolicView.cons $x $result)
  return result

namespace SymbolicView

/-- Apply a different symbolic view to each half of a paired environment. -/
def product (l : SymbolicView R S) (r : SymbolicView U T) :
    SymbolicView (R ++ U) (S ++ T) :=
  append (fun v => (l v).rename leftVar) (fun v => (r v).rename (rightVar R))

theorem eval_product [FPInterpretation] (l : SymbolicView R S) (r : SymbolicView U T)
    (a : Env R) (b : Env U) :
    Subst.eval (product l r) (pairEnv a b) = pairEnv (Subst.eval l a) (Subst.eval r b) := by
  unfold product
  rw [eval_append]
  congr 1
  · apply env_ext
    intro s v
    rw [Subst.eval_lookup, Subst.eval_lookup, eval_left]
  · apply env_ext
    intro s v
    rw [Subst.eval_lookup, Subst.eval_lookup]
    apply Expr.eval_rename
    intro sort w
    exact lookup_right a b w

end SymbolicView

end Ayxg.QfAbv
