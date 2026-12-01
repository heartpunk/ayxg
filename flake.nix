{
  description = "AYXG shared formal STS library environment";
  inputs.ifrl.url = "github:heartpunk/ifrl/57aec6a76653d65a8ed8c3ef67a7551950e2fc01";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";
  inputs.lean4-nix.follows = "ifrl/lean4-nix";
  inputs.floatlib-src = {
    url = "github:heartpunk/FloatLib/20f1ace9c7a5182978bad0416d886f856c004eb1";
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
          z3Python = import ./nix/z3-python.nix { inherit pkgs; };
          python = pkgs.python312.withPackages (ps: [
            z3Python
            ps.coverage
            ps.hypothesis
            ps.pytest
          ]);
          bazel = import (ifrl.outPath + "/nix/bazel.nix") { inherit pkgs; };
          projectShell = {
            packages = [ pkgs.git pkgs.curl pkgs.lean python bazel ];
            AYXG_NIX_LIBSTDCXX_ROOT =
              pkgs.lib.optionalString pkgs.stdenv.isLinux "${pkgs.stdenv.cc.cc.lib}";
            shellHook = ''
              export CPATH="${pkgs.lib.optionalString pkgs.stdenv.isLinux "${pkgs.glibc.dev}/include"}''${CPATH:+:$CPATH}"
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
