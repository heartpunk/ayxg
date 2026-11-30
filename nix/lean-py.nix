{ pkgs, src }:

let
  interpreter = pkgs.python312;
  runtime = interpreter.pkgs.buildPythonPackage {
    pname = "lean-py";
    version = "0.1.0";
    inherit src;
    pyproject = true;
    build-system = [ interpreter.pkgs.hatchling ];
    dependencies = [ interpreter.pkgs.pycparser ];
    doCheck = false;
    postPatch = ''
      substituteInPlace lean_py/_parse.py \
        --replace-fail '_CACHE_DIR = Path(__file__).parent.parent / ".cache"' \
          '_CACHE_DIR = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "lean-py"'
    '';
  };
in
{
  inherit runtime;

  # This is the FFI closure already used by AYXG's expression oracle.
  ffiSource = pkgs.runCommand "ayxg-leanpy-ffi-source" {} ''
    mkdir -p "$out/LeanPy/native"
    for module in Registry TypeRepr Attr Export Python; do
      cp "${src}/LeanPy/$module.lean" "$out/LeanPy/"
    done
    cp ${src}/LeanPy/native/python_bridge.c "$out/LeanPy/native/"
    cp ${src}/LICENSE "$out/"
    cp ${./lean-py/LeanPy.lean} "$out/LeanPy.lean"
    cp ${./lean-py/lakefile.lean} "$out/lakefile.lean"
  '';

  buildBridge = pkgs.writeShellApplication {
    name = "ayxg-build-schema-bridge";
    runtimeInputs = [ pkgs.coreutils pkgs.git pkgs.jq ];
    text = builtins.readFile ./lean-py-bridge/build.sh;
  };
}
