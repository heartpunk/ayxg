#!/usr/bin/env bash
set -euo pipefail

runfiles=${RUNFILES_DIR:-${TEST_SRCDIR:-"$0.runfiles"}}
runfiles=$(cd "$runfiles" && pwd)
scratch=$(mktemp -d "${TEST_TMPDIR:-${TMPDIR:-/tmp}}/ayxg-lean.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
while IFS=$'\t' read -r destination source; do
  mkdir -p "${destination%/*}"
  ln -s "$runfiles/$source" "$destination"
done < "$runfiles/%{manifest}"

export LEAN_PATH="$scratch/imports"
export LEAN_SRC_PATH="$scratch/sources"
export LEAN_ABORT_ON_PANIC=1
cd "$runfiles/${TEST_WORKSPACE:-_main}"
if [[ -n '%{script}' ]]; then
  '%{lean}' --run "$runfiles/%{script}" %{arguments} "$@"
else
  '%{lean}' %{arguments} "$@"
fi
