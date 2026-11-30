ayxg_root=$(git rev-parse --show-toplevel)
bridge_dir="$ayxg_root/.lake/schema-bridge"
mkdir -p "$bridge_dir"
cp "$ayxg_root/nix/lean-py-bridge/lakefile.lean" "$bridge_dir/lakefile.lean"
cd "$bridge_dir"

leanpy_dir=".lake/$(basename "$AYXG_LEANPY_SOURCE")"
mkdir -p .lake
if [[ ! -f "$leanpy_dir/lakefile.lean" ]]; then
  leanpy_stage=$(mktemp -d .lake/leanpy-source.XXXXXX)
  trap 'rm -rf -- "$leanpy_stage"' EXIT
  cp -R "$AYXG_LEANPY_SOURCE/." "$leanpy_stage"
  chmod -R u+w "$leanpy_stage"
  if ! mv -T "$leanpy_stage" "$leanpy_dir"; then
    test -f "$leanpy_dir/lakefile.lean"
  fi
fi

# Reuse AYXG's manifest and cached dependencies without updating their pins.
bridge_manifest=$(mktemp .lake/manifest.XXXXXX)
jq --arg leanpy "$leanpy_dir" '
  def package($name; $path):
    {type:"path", scope:"", name:$name, manifestFile:"lake-manifest.json",
     inherited:false, dir:$path, configFile:"lakefile.lean"};
  .name = "ayxgSchemaBridge" |
  .packagesDir = "../../.lake/packages" |
  .packages |= ([package("ayxg"; "../.."), package("LeanPy"; $leanpy)] +
    map(.inherited = true | if .type == "path" then .dir = ("../../" + .dir) else . end))
' "$ayxg_root/lake-manifest.json" >"$bridge_manifest"
mv "$bridge_manifest" lake-manifest.json

lake build schemaBridge "$@"
