{
  description = "AYXG shared formal STS library environment";
  inputs.ifrl.url = "github:heartpunk/ifrl/main";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";
  inputs.lean4-nix.follows = "ifrl/lean4-nix";
  outputs = { nixpkgs, lean4-nix, ifrl, ... }:
    let
      systems = [ "aarch64-darwin" "x86_64-linux" ];
    in {
      devShells = nixpkgs.lib.genAttrs systems (system:
        let pkgs = import nixpkgs {
          inherit system;
          overlays = [ (lean4-nix.readToolchainFile ./lean-toolchain) ];
        };
          python = ifrl.packages.${system}.angr-python;
          bazel = import (ifrl.outPath + "/nix/bazel.nix") { inherit pkgs; };
          projectShell = {
            packages = [
              pkgs.git pkgs.curl pkgs.lean python bazel
              (import (ifrl.outPath + "/nix/bazel-ci.nix") { inherit pkgs; })
            ];
            AYXG_NIX_LIBSTDCXX_ROOT =
              pkgs.lib.optionalString pkgs.stdenv.isLinux "${pkgs.stdenv.cc.cc.lib}";
          };
        in {
          default = pkgs.mkShell (projectShell // {
            inputsFrom = [ ifrl.devShells.${system}.default ];
            IFRL_CI_ROOT = ifrl.outPath;
            IFRL_ANGR_ENVIRONMENT = "${ifrl.packages.${system}.angr-python}";
          });
          ci = pkgs.mkShell projectShell;
          lean-ci-result = pkgs.mkShellNoCC { packages = [ pkgs.python312 ]; };
        });
    };
}
