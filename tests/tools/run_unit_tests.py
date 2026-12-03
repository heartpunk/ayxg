"""Run the pytest suites that do not have their own Bazel targets."""

import ctypes
import os
from pathlib import Path

from python.runfiles import runfiles

if location := os.environ.get("AYXG_LIBSTDCXX_RLOCATION"):
    library = runfiles.Create().Rlocation(location)
    if library is None:
        raise RuntimeError("declared Z3 C++ runtime is missing")
    _LIBSTDCXX = ctypes.CDLL(library, mode=ctypes.RTLD_GLOBAL)

import pytest

if __name__ == "__main__":
    unit_tests = Path(__file__).absolute().parents[1] / "unit"
    raise SystemExit(pytest.main([
        "-p", "no:cacheprovider", "-q", str(unit_tests),
        "--ignore=" + str(unit_tests / "test_fp.py"),
        "--ignore=" + str(unit_tests / "test_z3.py"),
    ]))
