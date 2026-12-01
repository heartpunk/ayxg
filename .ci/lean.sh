#!/usr/bin/env bash
set -euo pipefail
lean_checks=(
  tests/lean/FPAxiomRegression.lean
  notes/voogd-symbolic-step/ProofAudit.lean
)
python3 .ci/lean-cache.py "${lean_checks[@]}"
lake build Ayxg
for lean_check in "${lean_checks[@]}"; do
  lake env lean -DwarningAsError=true "$lean_check"
done
nix develop --no-write-lock-file --command bash -euo pipefail -c '
  bazel build --jobs=2 //...
  bazel test --jobs=2 //... --test_output=errors
'
