module

namespace Ayxg.QfAbv
/-- SMT-LIB floating-point format: significand width includes the hidden bit. -/
public structure FPFormat where
  exponentBits : Nat
  significandBits : Nat
  exponent_ge_two : 2 ≤ exponentBits
  significand_ge_two : 2 ≤ significandBits
  deriving DecidableEq, Repr

@[expose] public def FPFormat.bitWidth (f : FPFormat) : Nat :=
  f.exponentBits + f.significandBits

public inductive RoundingMode where
  | rne | rna | rtp | rtn | rtz
  deriving DecidableEq, Repr
public inductive FpUnaryOp where
  | abs | neg
  deriving DecidableEq, Repr
public inductive FpBinaryOp where
  | rem | min | max
  deriving DecidableEq, Repr
public inductive FpRoundedOp where
  | add | sub | mul | div
  deriving DecidableEq, Repr
public inductive FpCompareOp where
  | eq | lt | le | gt | ge
  deriving DecidableEq, Repr
public inductive FpClassifyOp where
  | normal | subnormal | zero | infinite | nan | negative | positive
  deriving DecidableEq, Repr
end Ayxg.QfAbv
