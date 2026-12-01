import Ayxg.LTS.QfAbv.SymbolicStep

open Ayxg.QfAbv
open FloatLib.Floats.Formats.BinaryInterchange

-- The descriptor and NaN predicate agree with pristine FloatLib.
example (f : FPFormat) :
    f.floatFormat = FloatFormat.ieee f.exponentBits (f.significandBits - 1)
      f.exponent_ge_two (by have := f.significand_ge_two; omega) := rfl

example {fmt : FloatFormat} (x : Model fmt) : ieeeNaNBits x = Model.IEEE.isNaN x :=
  ieeeNaNBits_eq x

/-- info: 'Ayxg.QfAbv.Env' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Ayxg.QfAbv.Env

/-- info: 'Ayxg.LTS.QfAbv.SymbolicTransitionSystem.symbolicStep_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Ayxg.LTS.QfAbv.SymbolicTransitionSystem.symbolicStep_length
