module

public import Ayxg.QfAbv.Ast
public import Ayxg.QfAbv.FPValue

namespace Ayxg.QfAbv

/-- SMT-style array value: total map from bit-vector indices to bit-vector values. -/
public abbrev Mem (iw vw : Nat) := BitVec iw → BitVec vw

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
