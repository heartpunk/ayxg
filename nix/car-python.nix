{ pkgs, extraRuntime ? [] }:
let
  python = pkgs.python312;
  ps = python.pkgs;
  wheel = pname: version: hash: pkgs.fetchPypi {
    inherit pname version hash;
    format = "wheel";
    dist = "py3";
    python = "py3";
  };
  package = pname: version: hash: dependencies: ps.buildPythonPackage {
    inherit pname version dependencies;
    format = "wheel";
    src = wheel pname version hash;
    pythonImportsCheck = [ pname ];
  };
  # The nixpkgs release of typing-validation requires Python 3.14.
  validation = package "typing_validation" "1.2.12"
    "sha256-1o4ipBvyuYrpHl1kB9tW6e+D6eVgAWSnr/ZKqggvwjI=" [];
  bases = ps.bases.override { typing-validation = validation; };
  formatsWheel = wheel "multiformats" "0.3.1.post4"
    "sha256-Wx1hvYJ1yegXvb7jjb1QGyZikBGWLuPIbEbnzNCxQSk=";
  registryWheel = wheel "multiformats_config" "0.3.1"
    "sha256-3sTJ1C7Q2TBYibZ0QPcujo10uCuAq9chlmd2S1sKjh0=";
  # These distributions import one another. Install them into one output so
  # both modules and both sets of package metadata are available together.
  formats = ps.buildPythonPackage {
    pname = "multiformats-with-registry";
    version = "0.3.1.post4";
    format = "other";
    dontUnpack = true;
    nativeBuildInputs = [ ps.installer ];
    dependencies = [ bases validation ps.typing-extensions ];
    installPhase = ''
      runHook preInstall
      ln -s ${formatsWheel} "${formatsWheel.name}"
      ln -s ${registryWheel} "${registryWheel.name}"
      ${python.interpreter} -m installer --prefix "$out" "${formatsWheel.name}" "${registryWheel.name}"
      runHook postInstall
    '';
    pythonImportsCheck = [ "multiformats" "multiformats_config" ];
  };
  codec = package "dag_cbor" "0.3.3"
    "sha256-4NHEVCftH6IbvRAxY9SyUPTOkGYzfW/7l22h+sOmdFQ="
    [ formats validation ps.typing-extensions ];
  # Storacha's 0.0.1 wheel does not declare its Python runtime dependencies.
  oracle = package "ipld_car" "0.0.1"
    "sha256-E8vBkqTiG5BtD5yLEFBsqTMurWCRrRro/k1vJBWGRHc=" [ codec formats ];
in {
  runtime = python.withPackages (_: [ codec ] ++ extraRuntime);
  tests = python.withPackages (p: [ oracle p.hypothesis ]);
}
