"""Run a differential campaign with the declared Bazel runtime."""

import ctypes
import os
from pathlib import Path
import runpy
import sys

from python.runfiles import runfiles


def main() -> None:
    files = runfiles.Create()
    script, lean = (files.Rlocation(path) for path in sys.argv[1:3])
    if not script or not lean:
        raise SystemExit("Missing differential campaign or Lean runner")
    if location := os.environ.get("AYXG_LIBSTDCXX_RLOCATION"):
        library = files.Rlocation(location)
        if not library:
            raise SystemExit("Missing native Z3 runtime")
        ctypes.CDLL(library, mode=ctypes.RTLD_GLOBAL)
    os.environ.update(files.EnvVars())
    sys.path.insert(0, str(Path(script).parent))
    sys.argv = [script, "--bridge-runner", lean, *sys.argv[3:]]
    runpy.run_path(script, run_name="__main__")


if __name__ == "__main__":
    main()
