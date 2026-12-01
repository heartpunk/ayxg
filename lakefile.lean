import Lake

open Lake DSL

package ayxg where
  version := v!"0.1.0"

-- Explicitly pin Mathlib to the release matching the Lean toolchain.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

-- Match the upstream FloatLib revision in flake.lock.
require floatlib from git
  "https://github.com/lean-dojo/FloatLib.git" @ "7835e85cafd3cc9af7ebfe194fa36c51f5e7a97c"

@[default_target]
lean_lib Ayxg where
  globs := #[`Ayxg.*]
  -- Callers choose how to interpret underspecified floating-point results.
  -- A global FPInterpretation instance would silently choose for them.
  leanOptions := #[⟨`weak.linter.concreteInstances, false⟩]
