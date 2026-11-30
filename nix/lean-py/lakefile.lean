import Lake

open Lake DSL System

package LeanPy

lean_lib LeanPy

target pythonBridgeO pkg : FilePath := do
  let source ← inputTextFile (pkg.dir / "LeanPy" / "native" / "python_bridge.c")
  let includeDir ← getLeanIncludeDir
  buildO (pkg.buildDir / "python_bridge.o") source #["-I", includeDir.toString]
    #["-fPIC", "-O2"] (compiler := "cc")

extern_lib leanPyNative pkg := do
  let bridge ← fetch (pkg.target ``pythonBridgeO)
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanpy_native") #[bridge]
