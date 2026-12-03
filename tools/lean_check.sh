#!/usr/bin/env bash
set -euo pipefail

runfiles=${RUNFILES_DIR:-${TEST_SRCDIR:-"$0.runfiles"}}
runfiles=$(cd "$runfiles" && pwd)
scratch=$(mktemp -d "${TEST_TMPDIR:-${TMPDIR:-/tmp}}/ayxg-lean.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT

export LEAN_PATH="$runfiles/%{import_root}/imports"
export LEAN_SRC_PATH="$runfiles/%{import_root}/sources"
export LEAN_ABORT_ON_PANIC=1
lean='%{lean}'
export PATH="${lean%/*}:$PATH"
cd "$runfiles/${TEST_WORKSPACE:-_main}"
if [[ -n '%{script}' ]]; then
  "$lean" --run "$runfiles/%{script}" %{arguments} "$@"
elif [[ '%{audit}' == 1 ]]; then
  "$lean" %{arguments} "$@" | tee "$scratch/audit.log"
  while IFS= read -r line; do
    if [[ "$line" =~ (^|[^[:alnum:]_])sorryAx([^[:alnum:]_]|$) ]]; then
      echo 'Proof audit found sorryAx' >&2
      exit 1
    fi
  done < "$scratch/audit.log"
else
  "$lean" %{arguments} "$@"
fi
