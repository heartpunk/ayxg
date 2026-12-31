#!/usr/bin/env bash
set -euo pipefail

exec bash "${IFRL_CI_ROOT:?}/ci/bazel-coverage.sh" --build_python_zip=false \
  --instrumentation_filter='^//:' //:unit_test //:fp_test //:z3_test
