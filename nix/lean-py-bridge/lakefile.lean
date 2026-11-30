import Lake

open Lake DSL System

package ayxgSchemaBridge where
  packagesDir := "../../.lake/packages"

require ayxg from "../.."

require LeanPy from (run_io do
  let some source ← IO.getEnv "AYXG_LEANPY_SOURCE"
    | throw <| IO.userError "Run ayxg-build-schema-bridge in nix develop .#python-bridge"
  let some key := (FilePath.mk source).fileName
    | throw <| IO.userError "Invalid Nix lean.py source path"
  return (FilePath.mk ".lake") / key)

lean_lib SchemaBridge where
  srcDir := "../../tests/car"

-- Link the exact transitive module objects. Taking the shared facets of
-- individual imported libraries would compile all of Mathlib here.
target schemaBridge pkg : FilePath := do
  let ws ← getWorkspace
  let some bridge := ws.findModule? `SchemaBridge
    | error "missing SchemaBridge module"
  let some car := ws.findExternLib? `ayxgCarNative
    | error "missing AYXG CAR native library"
  let some python := ws.findExternLib? `leanPyNative
    | error "missing lean.py native library"
  let modules := (← (← bridge.transImports.fetch).await).push bridge
  let objects ← modules.flatMapM fun mod => mod.nativeFacets true |>.mapM (·.fetch mod)
  let objects := objects ++ #[← car.static.fetch, ← python.static.fetch]
  let output := pkg.sharedLibDir / nameToSharedLib "SchemaBridge"
  -- lean.py loads Lean's runtime before it opens this library.
  let args := if Platform.isOSX then #["-Wl,-headerpad_max_install_names"] else #[]
  let lib ← buildLeanSharedLib "SchemaBridge" output objects #[] (traceArgs := args)
  return lib.map (·.path)
