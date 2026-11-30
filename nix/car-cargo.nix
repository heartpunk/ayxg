{ pkgs }:

let
  vendor = pkgs.rustPlatform.importCargoLock {
    lockFile = ../native/car/Cargo.lock;
  };
in
pkgs.writeText "ayxg-car-cargo.toml" ''
  [source.crates-io]
  replace-with = "ayxg-vendor"

  [source.ayxg-vendor]
  directory = "${vendor}"
''
