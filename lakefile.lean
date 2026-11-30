import Lake

open Lake DSL

package ayxg where
  version := v!"0.1.0"

-- Exact patched source is provided by the qualified Nix environment. Lake
-- fails closed outside it; no accidental upstream/unpatched fallback.
require floatlib from (run_io do
  let some source ← IO.getEnv "AYXG_FLOATLIB_SOURCE"
    | throw <| IO.userError "Run Lake through nix develop: AYXG_FLOATLIB_SOURCE missing"
  let some key ← IO.getEnv "AYXG_FLOATLIB_SOURCE_KEY"
    | throw <| IO.userError "Run Lake through nix develop: AYXG_FLOATLIB_SOURCE_KEY missing"
  -- The content key covers both the SMT extension and axiom-footprint patches.
  let writable := __dir__ / ".lake" / ("floatlib-source-" ++ key)
  unless ← writable.pathExists do
    IO.FS.createDirAll writable
    let copied ← IO.Process.output { cmd := "cp", args := #["-R", source ++ "/.", writable.toString] }
    if copied.exitCode != 0 then throw <| IO.userError copied.stderr
    let permissions ← IO.Process.output { cmd := "chmod", args := #["-R", "u+w", writable.toString] }
    if permissions.exitCode != 0 then throw <| IO.userError permissions.stderr
  return writable)

@[default_target]
lean_lib Ayxg where
  globs := #[`Ayxg.*]

target carArchive pkg : System.FilePath := do
  let some cargoConfig ← IO.getEnv "AYXG_CAR_CARGO_CONFIG"
    | error "Run Lake through nix develop: AYXG_CAR_CARGO_CONFIG missing"
  let configPath := System.FilePath.mk cargoConfig
  let src := pkg.dir / "native" / "car"
  let inputs ← #["Cargo.toml", "Cargo.lock", "build.rs", "lean_car.c",
                 "src/lib.rs", "src/dag_cbor.rs"].mapM fun (name : String) =>
    inputTextFile (src / name)
  let config ← inputTextFile configPath
  let targetDir := pkg.buildDir / "car-native"
  let out := targetDir / "release" / nameToStaticLib "ayxg_car"
  let includeDir ← getLeanIncludeDir
  buildFileAfterDep out (Job.mixArray (inputs.push config)) (fun _ => do
    proc { cmd := "cargo",
           args := #["--config", cargoConfig, "build", "--offline", "--locked", "--release",
                     "--manifest-path", (src / "Cargo.toml").toString, "--target-dir", targetDir.toString],
           -- Cargo also discovers configuration from ancestors of its working directory.
           cwd := configPath.parent,
           env := #[("CARGO_HOME", some (targetDir / "cargo-home").toString),
                    ("LEAN_INCLUDE_DIR", some includeDir.toString)] })
    getLeanTrace

extern_lib ayxgCarNative pkg := fetch <| pkg.target ``carArchive

lean_lib CarSchema where
  srcDir := "tests/car"

lean_exe carDifferential where
  root := `Main
  srcDir := "tests/car"
