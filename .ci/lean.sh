#!/usr/bin/env bash
set -euo pipefail
# The required suite baseline records the verdict of the GitHub job that
# runs the proof audit on BuildBuddy. Avoid compiling the same Lean graph
# on a second GitHub runner.
if [[ ${GITHUB_ACTIONS:-} == true ]]; then
  exec python3 .ci/lean-ci-result.py
fi
bazel test --test_output=all //:proof_audit_test
