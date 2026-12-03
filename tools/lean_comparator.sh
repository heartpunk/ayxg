#!/usr/bin/env bash
set -euo pipefail

lean_bin=${1%/*}
scratch=$2
policy=$3
challenge=${4:-}
policy=$(realpath "$policy")
bwrap=${COMPARATOR_BWRAP:-$(command -v bwrap)}

# Keep this list in sync with primitiveTargets and builtinTargets in the
# pinned Lean 4.36.0 Lake.CLI.Check module.
primitives=(
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.mod Nat.div Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList List eagerReduce Nat String String.mk
  Char.ofNat optParam autoParam semiOutParam outParam
)
jq -er '.solution_module' "$policy" > "$scratch/module"
jq -er '(.theorem_names + (.definition_names // []) + .permitted_axioms)[]' \
  "$policy" > "$scratch/declarations"
read -r module < "$scratch/module"
mapfile -t declarations < "$scratch/declarations"
if jq -e '.permitted_axioms | index("Quot.sound") != null' "$policy" >/dev/null; then
  primitives+=(Quot Quot.mk Quot.lift Quot.ind)
fi

mkdir "$scratch/export"
cp -LR --reflink=auto "$LEAN_PATH" "$scratch/export/imports"
env -i "$bwrap" --unshare-all --die-with-parent --new-session \
  --ro-bind /nix/store /nix/store --proc /proc --dev /dev \
  --ro-bind "$scratch/export" /input --chdir /input \
  --setenv LEAN_PATH /input/imports --setenv LEAN_ABORT_ON_PANIC 1 \
  --setenv PATH "$lean_bin" \
  "$lean_bin/leanexport" "$module" -- "${primitives[@]}" "${declarations[@]}" \
  > "$scratch/solution.ndjson"

if [[ -z "$challenge" ]]; then
  cat "$scratch/solution.ndjson"
else
  gzip -dc "$challenge" > "$scratch/challenge.ndjson"
  unset LEAN_PATH LEAN_SRC_PATH
  COMPARATOR_BWRAP="$bwrap" "$lean_bin/lake" comparator --config "$policy" \
    --challenge-from-export "$scratch/challenge.ndjson" \
    --solution-from-export "$scratch/solution.ndjson"
fi
