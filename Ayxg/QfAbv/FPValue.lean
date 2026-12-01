module

public import Ayxg.QfAbv.FpTypes
public import FloatLib.Floats.Formats.BinaryInterchange.Model.Carrier

namespace Ayxg.QfAbv
open FloatLib.Floats.Formats.BinaryInterchange

private theorem ieeeBias_pos (width : Nat) (h : 2 ≤ width) :
    0 < FloatFormat.ieeeBias width := by
  have hindex : 1 ≤ width - 1 := Nat.le_sub_of_add_le h
  have hpow : 2 ≤ 2 ^ (width - 1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hindex
  exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hpow)

private theorem ieeeBias_le_maxFiniteExponent (width : Nat) :
    FloatFormat.ieeeBias width ≤ FloatFormat.Encoding.maxFiniteExponent .ieee width := by
  change 2 ^ (width - 1) - 1 ≤ 2 ^ width - 2
  cases width with
  | zero => decide
  | succ width =>
    rw [Nat.succ_sub_one, Nat.pow_succ]
    have h : (2 ^ width - 1) * 2 = 2 ^ width * 2 - 2 := by
      rw [Nat.sub_mul, Nat.one_mul]
    rw [← h]
    exact Nat.le_mul_of_pos_right _ (by decide)

/-- The standard IEEE descriptor with constructive proofs of the bias bounds. -/
@[expose] public def FPFormat.floatFormat (f : FPFormat) : FloatFormat :=
  FloatFormat.custom f.exponentBits (f.significandBits - 1)
    (FloatFormat.ieeeBias f.exponentBits) .ieee
    f.exponent_ge_two (Nat.sub_pos_of_lt f.significand_ge_two)
    (by exact ieeeBias_pos f.exponentBits f.exponent_ge_two)
    (by exact ieeeBias_le_maxFiniteExponent f.exponentBits)

/-- The IEEE NaN test on the natural-number storage word. -/
@[expose] public def ieeeNaNBits {fmt : FloatFormat} (x : Model fmt) : Bool :=
  let exponent := (x.bits.toNat >>> fmt.fracWidth) &&& (FloatFormat.expAllOnes fmt).toNat
  let fraction := x.bits.toNat &&& (FloatFormat.fracMask fmt).toNat
  exponent == FloatFormat.expAllOnesNat fmt && fraction != 0

public theorem ieeeNaNBits_eq {fmt : FloatFormat} (x : Model fmt) :
    ieeeNaNBits x = Model.IEEE.isNaN x := rfl

@[expose] public def canonicalNaN (f : FPFormat) : Model f.floatFormat :=
  Model.ofNatBits (((2 ^ f.exponentBits - 1) * 2 ^ (f.significandBits - 1)) + 1)

/-- One SMT NaN value; payload and sign are erased at the carrier boundary. -/
public structure FPValue (f : FPFormat) where
  model : Model f.floatFormat
  canonical : ieeeNaNBits model = false ∨ model = canonicalNaN f
  deriving DecidableEq

@[expose] public def FPValue.ofModel {f : FPFormat} (value : Model f.floatFormat) : FPValue f :=
  if h : ieeeNaNBits value = true then ⟨canonicalNaN f, Or.inr rfl⟩
  else ⟨value, Or.inl (by cases hv : ieeeNaNBits value <;> simp_all)⟩

@[expose] public def FPValue.ofBits (f : FPFormat) (bits : BitVec f.bitWidth) : FPValue f :=
  ofModel (Model.ofNatBits bits.toNat)

public theorem FPFormat.floatFormat_bitWidth (f : FPFormat) : f.floatFormat.bitWidth = f.bitWidth := by
  simp only [FPFormat.floatFormat, FloatFormat.bitWidth, FloatFormat.custom, FPFormat.bitWidth]
  have := f.significand_ge_two
  omega

@[expose] public def FPValue.rawBits {f : FPFormat} (x : FPValue f) : BitVec f.bitWidth :=
  BitVec.ofNat f.bitWidth x.model.toNatBits

public theorem FPValue.rawBits_roundtrip {f : FPFormat} (x : FPValue f) :
    Model.ofNatBits (fmt := f.floatFormat) x.rawBits.toNat = x.model := by
  have hlt : x.model.toNatBits < 2 ^ f.bitWidth := by
    simpa [FPFormat.floatFormat_bitWidth] using x.model.toNatBits_lt_two_pow
  simp only [FPValue.rawBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact Model.ofNatBits_toNatBits x.model

/-- Decoding an already canonical floating-point value's raw encoding gives
back that value. -/
public theorem FPValue.ofBits_rawBits {f : FPFormat} (x : FPValue f) :
    FPValue.ofBits f x.rawBits = x := by
  unfold FPValue.ofBits
  rw [FPValue.rawBits_roundtrip]
  cases x with
  | mk model canonical =>
    by_cases hnan : ieeeNaNBits model = true
    · have hmodel : model = canonicalNaN f := by
        rcases canonical with hfalse | heq
        · simp [hfalse] at hnan
        · exact heq
      subst model
      simp [FPValue.ofModel, hnan]
    · simp [FPValue.ofModel, hnan]

end Ayxg.QfAbv
