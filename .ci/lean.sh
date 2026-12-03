#!/usr/bin/env bash
set -euo pipefail
bazel test --jobs=2 --test_output=all //:proof_audit_test
