import Lake

open Lake DSL

package ayxg where
  version := v!"0.1.0"

-- Explicitly pin Mathlib to the release matching the Lean toolchain.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

-- Pin the upstream-based FloatLib revision with the IEEE axiom-footprint fix.
require floatlib from git
  "https://github.com/heartpunk/FloatLib.git" @ "20f1ace9c7a5182978bad0416d886f856c004eb1"

@[default_target]
lean_lib Ayxg where
  globs := #[`Ayxg.*]
