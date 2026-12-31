#!/usr/bin/env bash
set -euo pipefail

# The instrumented Python job owns the three unit test targets.
exec ifrl-bazel test --nobuild_tests_only --build_python_zip=false -- \
  //... -//:unit_test -//:fp_test -//:z3_test
