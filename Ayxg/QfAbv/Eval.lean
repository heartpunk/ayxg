module

public import Ayxg.QfAbv.Env
public import Ayxg.QfAbv.FpEval
public import Std.Tactic.BVDecide.Normalize.BitVec  -- Registers normalization for `BitVec.extractLsb`.

@[expose] public section

namespace Ayxg
namespace QfAbv

variable [FPInterpretation]

namespace Eval

@[inline] def BvBinOp.apply (w : Nat) (op : BvBinOp) (a b : BitVec w) : BitVec w :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .udiv => BitVec.smtUDiv a b
  | .sdiv => BitVec.smtSDiv a b
  | .urem => a % b
  | .srem => a.srem b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => if b.toNat < w then a <<< b else 0
  | .lshr => if b.toNat < w then a >>> b else 0
  | .ashr =>
      if b.toNat < w then BitVec.sshiftRight' a b
      else if a.msb then BitVec.allOnes w else 0

@[inline] def memLoad {iw vw : Nat} (m : Mem iw vw) (addr : BitVec iw) : BitVec vw :=
  m addr

@[noinline] def memStore {iw vw : Nat} (m : Mem iw vw)
    (addr : BitVec iw) (value : BitVec vw) : Mem iw vw :=
  Mem.ofFn (fun a => if a = addr then value else m a)

omit [FPInterpretation] in
/-- Compile the functional store to an indexed store, including in the evaluator. -/
@[csimp] theorem memStore_eq_store : @memStore = @Mem.store := by
  funext iw vw m i v
  apply Mem.ext
  intro j
  rw [Mem.read_store]
  rfl

@[inline] def memConst {iw vw : Nat} (value : BitVec vw) : Mem iw vw :=
  Mem.ofFn (fun _ => value)

/-- Extensional equality over the entire finite bit-vector index domain. -/
def memEqual {iw vw : Nat} (left right : Mem iw vw) : Bool :=
  (List.range (2 ^ iw)).all fun i =>
    left (BitVec.ofNat iw i) == right (BitVec.ofNat iw i)

mutual

/-- Total denotation of typed QF_ABV expressions. -/
def eval {Γ : Ctx} (env : Env Γ) {s : TermSort} (e : Expr Γ s) : Denote s :=
  -- Keep function-valued array cases from being eta-expanded by the compiler.
  -- Otherwise each read re-evaluates the addresses of all preceding stores.
  let result : PLift (Denote s) := match s, e with
    | _, Expr.var x => ⟨Env.lookup env x⟩
    | .bool, Expr.boolLit b => ⟨b⟩
    | .bv w, Expr.bvLit _ v => ⟨BitVec.ofNat w v⟩
    | .roundingMode, Expr.rmLit mode => ⟨mode⟩
    | .fp f, Expr.fpFromBits _ e => ⟨FPValue.ofBits f (eval env e)⟩
    | .bv _, Expr.fpToBits _ e => ⟨FPEval.toBits (eval env e)⟩
    | .fp _, Expr.fpUnary op _ e => ⟨FPEval.unary op (eval env e)⟩
    | .fp _, Expr.fpBinary op _ a b => ⟨FPEval.binary op (eval env a) (eval env b)⟩
    | .fp _, Expr.fpRounded op _ rm a b => ⟨FPEval.rounded op (eval env rm) (eval env a) (eval env b)⟩
    | .fp _, Expr.fpFma _ rm a b c => ⟨FPEval.fma (eval env rm) (eval env a) (eval env b) (eval env c)⟩
    | .fp _, Expr.fpSqrt _ rm e => ⟨FPEval.sqrt (eval env rm) (eval env e)⟩
    | .fp _, Expr.fpRoundToIntegral _ rm e => ⟨FPEval.roundToIntegral (eval env rm) (eval env e)⟩
    | .bool, Expr.fpCompare op _ a b => ⟨FPEval.compare op (eval env a) (eval env b)⟩
    | .bool, Expr.fpClassify op _ e => ⟨FPEval.classify op (eval env e)⟩
    | .bv _, Expr.fpToBv signed _ width rm e => ⟨FPEval.toBV signed width (eval env rm) (eval env e)⟩
    | .fp _, Expr.fpFromBv signed _ f rm e => ⟨FPEval.fromBV signed f (eval env rm) (eval env e)⟩
    | .fp _, Expr.fpCast src dst rm e => ⟨FPEval.cast src dst (eval env rm) (eval env e)⟩
    | .bool, Expr.eqFp _ a b => ⟨decide (eval env a = eval env b)⟩
    | .bool, Expr.eqRoundingMode a b => ⟨eval env a == eval env b⟩
    | .array _ _, Expr.constArray _ _ value => ⟨memConst (eval env value)⟩
    | .bool, Expr.boolNot p => ⟨!(eval env p)⟩
    | .bool, Expr.boolAnd p q => ⟨eval env p && eval env q⟩
    | .bool, Expr.boolOr p q => ⟨eval env p || eval env q⟩
    | _, Expr.ite c t e => ⟨if eval env c then eval env t else eval env e⟩
    | .bv w, Expr.bvBin op _ a b => ⟨BvBinOp.apply w op (eval env a) (eval env b)⟩
    | .bv _, Expr.bvNot _ e => ⟨~~~ (eval env e)⟩
    | .bv _, Expr.zeroExt w n e => ⟨BitVec.zeroExtend (w + n) (eval env e)⟩
    | .bv _, Expr.signExt w n e => ⟨BitVec.signExtend (w + n) (eval env e)⟩
    | .bv _, Expr.extract spec e => ⟨BitVec.extractLsb spec.hi spec.lo (eval env e)⟩
    | .bv _, Expr.concat _ _ l r => ⟨eval env l ++ eval env r⟩
    | .bv _, Expr.select _ _ mem key => ⟨memLoad (eval env mem) (eval env key)⟩
    | .array _ _, Expr.store _ _ mem key value => ⟨memStore (eval env mem) (eval env key) (eval env value)⟩
    | .bool, Expr.bvUlt _ lhs rhs => ⟨(eval env lhs).ult (eval env rhs)⟩
    | .bool, Expr.bvUle _ lhs rhs => ⟨(eval env lhs).ule (eval env rhs)⟩
    | .bool, Expr.bvSlt _ lhs rhs => ⟨(eval env lhs).slt (eval env rhs)⟩
    | .bool, Expr.bvSle _ lhs rhs => ⟨(eval env lhs).sle (eval env rhs)⟩
    | .bool, Expr.eqBool lhs rhs => ⟨eval env lhs == eval env rhs⟩
    | .bool, Expr.eqBv _ lhs rhs => ⟨eval env lhs == eval env rhs⟩
    | .bool, Expr.eqArray _ _ lhs rhs => ⟨memEqual (eval env lhs) (eval env rhs)⟩
    | _, Expr.letPar bindings body => ⟨eval (evalBindings env bindings) body⟩
  result.down

/-- Evaluate a parallel binding group: every RHS is evaluated in the old environment. -/
def evalBindings : {Γ Γ' : Ctx} → Env Γ → Bindings Γ Γ' → Env Γ'
  | _, _, env, Bindings.nil => env
  | _, _, env, Bindings.cons name sort rhs rest =>
      Env.cons (eval env rhs) (evalBindings env rest)

end

/-- The `bvsgt lhs rhs` rewrite denotes signed greater-than on the evaluated
operands, including at every bit-vector width. -/
@[simp] theorem eval_bvSgt {Γ : Ctx} (env : Env Γ) (w : Nat)
    (lhs rhs : Expr Γ (.bv w)) :
    eval env (Expr.bvSgt w lhs rhs) =
      decide ((eval env rhs).toInt < (eval env lhs).toInt) := by
  rfl

@[simp] def evalBool {Γ : Ctx} (env : Env Γ) (e : Expr Γ .bool) : Bool :=
  eval env e

@[simp] def evalBv {Γ : Ctx} (env : Env Γ) {w : Nat}
    (e : Expr Γ (.bv w)) : BitVec w :=
  eval env e

@[simp] def evalArr {Γ : Ctx} (env : Env Γ) {iw vw : Nat}
    (e : Expr Γ (.array iw vw)) : Mem iw vw :=
  eval env e

end Eval

end QfAbv
end Ayxg
