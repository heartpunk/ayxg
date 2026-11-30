{
  description = "AYXG shared formal STS library environment";
  inputs.ifrl.url = "github:heartpunk/ifrl/main";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";
  inputs.floatlib-src = {
    url = "github:lean-dojo/FloatLib/1e83f09ed8c41a953cf8f93d26c210778177b94a";
    flake = false;
  };
  inputs.lean-py-src = {
    url = "github:BasisResearch/lean.py/5c972d1b0ceae56051b1e9960fe907e206a6a3bc";
    flake = false;
  };
  outputs = { self, nixpkgs, ifrl, floatlib-src, lean-py-src, ... }:
    let
      systems = [ "aarch64-darwin" "x86_64-linux" ];
    in {
      packages = nixpkgs.lib.genAttrs systems (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          carPython = import ./nix/car-python.nix { inherit pkgs; };
        in {
          car-python = carPython.runtime;
          car-oracle = carPython.tests;
          car-cargo-config = import ./nix/car-cargo.nix { inherit pkgs; };
        });
      devShells = nixpkgs.lib.genAttrs systems (system:
        let
          pkgs = import nixpkgs { inherit system; };
          leanPy = import ./nix/lean-py.nix { inherit pkgs; src = lean-py-src; };
          bridgePython = import ./nix/car-python.nix {
            inherit pkgs;
            extraRuntime = [ leanPy.runtime pkgs.python312.pkgs.hypothesis ];
          };
        in let floatlib = pkgs.applyPatches {
          name = "floatlib-ayxg-scoped";
          src = floatlib-src;
          patches = [
            # TODO(upstream-floatlib-smt-rna): AYXG #3
            # Propose the five-mode SMT/RNA
            # extension upstream as a separate feature; replace this patch
            # when a compatible upstream implementation covers its semantics.
            ./nix/floatlib-smt-rna.patch
            # TODO(upstream-floatlib-axioms): AYXG #2
            # Port the axiom-footprint cleanup
            # to upstream FloatLib and submit it; retire this patch once a
            # compatible pin includes it and the rfl/axiom regressions pass.
            # If this requires a Lean upgrade, coordinate Mathlib, IFRL, and
            # lean4-nix pins across AYXG and WRUH rather than bumping FloatLib alone.
            ./nix/floatlib-axiom-footprint.patch
          ];
        };
        in let projectShell = extraEnv: pkgs.mkShell ({
            inputsFrom = [ ifrl.devShells.${system}.default ];
            AYXG_CAR_PYTHON = self.packages.${system}.car-python;
            AYXG_CAR_CARGO_CONFIG = self.packages.${system}.car-cargo-config;
            IFRL_ANGR_ENVIRONMENT = "${ifrl.packages.${system}.angr-python}";
            AYXG_NIX_LIBSTDCXX_ROOT =
              pkgs.lib.optionalString pkgs.stdenv.isLinux "${pkgs.stdenv.cc.cc.lib}";
            shellHook = ''
              export AYXG_FLOATLIB_SOURCE="${floatlib}"
              export AYXG_FLOATLIB_SOURCE_KEY="7553d244c7a4e02ffbbdc21eb66b70b9f37bb5e39e6f36a2dedb7834e1f830af"
            '';
          } // extraEnv);
        in {
          default = projectShell {};
          ci = projectShell {
            AYXG_CAR_ORACLE = self.packages.${system}.car-oracle;
          };
          python-bridge = projectShell {
            packages = [ leanPy.buildBridge ];
            AYXG_LEANPY_SOURCE = leanPy.ffiSource;
            AYXG_LEANPY_PYTHON = bridgePython.runtime;
          };
        });
    };
}
