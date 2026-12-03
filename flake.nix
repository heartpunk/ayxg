{
  description = "AYXG shared formal STS library environment";
  inputs.ifrl.url = "github:heartpunk/ifrl/main";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";
  inputs.lean4-nix.follows = "ifrl/lean4-nix";
  inputs.floatlib-src = {
    url = "github:lean-dojo/FloatLib/main";
    flake = false;
  };
  outputs = { nixpkgs, lean4-nix, ifrl, floatlib-src, ... }:
    let
      systems = [ "aarch64-darwin" "x86_64-linux" ];
    in {
      devShells = nixpkgs.lib.genAttrs systems (system:
        let pkgs = import nixpkgs {
          inherit system;
          overlays = [ (lean4-nix.readToolchainFile ./lean-toolchain) ];
        };
          python = pkgs.python312.withPackages (ps: [
            ps.coverage
            ps.hypothesis
            ps.pytest
            ps.z3-solver
          ]);
          bazel = import (ifrl.outPath + "/nix/bazel.nix") { inherit pkgs; };
          projectShell = {
            packages = [ pkgs.git pkgs.curl pkgs.lean python bazel ]
              ++ pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.bubblewrap pkgs.jq ];
            AYXG_NIX_LIBSTDCXX_ROOT =
              pkgs.lib.optionalString pkgs.stdenv.isLinux "${pkgs.stdenv.cc.cc.lib}";
            shellHook = ''
              # The disposable Lean bridge uses this same source as Lake.
              export AYXG_FLOATLIB_SOURCE="${floatlib-src}"
            '';
          };
        in {
          default = pkgs.mkShell (projectShell // {
            inputsFrom = [ ifrl.devShells.${system}.default ];
            IFRL_ANGR_ENVIRONMENT = "${ifrl.packages.${system}.angr-python}";
          });
          ci = pkgs.mkShell projectShell;
        });
    };
}
