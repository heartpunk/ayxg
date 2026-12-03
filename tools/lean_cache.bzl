"""Fetch the pinned Mathlib import closure without evaluating a Lake workspace."""

_CACHE = "https://cache.mathlib.org/mathlib4-master/f/"
_LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"

def _fetch_lean_cache(ctx):
    lean = ctx.which("lean")
    if lean == None or not str(lean.realpath).startswith("/nix/store/"):
        fail("Run Bazel from the AYXG Nix development shell")
    version = ctx.execute([lean, "--githash"])
    if version.return_code != 0 or version.stdout.strip() != _LEAN_COMMIT:
        fail("The pinned Mathlib cache requires Lean " + _LEAN_COMMIT)
    leantar = lean.realpath.dirname.get_child("leantar")

    downloads = []
    archives = []
    for record in ctx.read(ctx.attr.hashes).splitlines():
        filename, sha256 = record.split(" ")
        path = ctx.path("archives/" + filename)
        downloads.append(ctx.download(_CACHE + filename, path, sha256 = sha256, block = False))
        archives.append(str(path))
    for download in downloads:
        download.wait()

    ctx.file("archives.json", json.encode(archives))
    unpack = ctx.execute(
        ["/bin/sh", "-c", 'exec "$1" --jobs 4 -x -j - < "$2"', "leantar", leantar, ctx.path("archives.json")],
        timeout = 300,
    )
    if unpack.return_code != 0:
        fail("Could not unpack pinned Mathlib artifacts: " + unpack.stderr)
    ctx.delete("archives")
    ctx.delete("archives.json")

    ctx.symlink(".lake/build/lib/lean", "lib/mathlib")
    packages = ctx.path(".lake/packages")
    for package in packages.readdir() if packages.exists else []:
        library = package.get_child(".lake", "build", "lib", "lean")
        if library.exists:
            ctx.symlink(library, "lib/" + package.basename)

    ctx.file("BUILD.bazel", """
package(default_visibility = ["//visibility:public"])
_artifacts = glob(["lib/**/*.olean", "lib/**/*.olean.*", "lib/**/*.ir", "lib/**/*.ir.sig"], allow_empty = False)
exports_files(_artifacts)
filegroup(name = "artifacts", srcs = _artifacts)
""")

lean_cache_repository = repository_rule(
    implementation = _fetch_lean_cache,
    attrs = {"hashes": attr.label(mandatory = True, allow_single_file = True)},
    environ = ["PATH"],
)
