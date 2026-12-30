"""Make the CAR crate's locked registry sources and Nix tools available to Bazel."""

def _tool(ctx, name):
    path = ctx.which(name)
    if path == None or not str(path.realpath).startswith("/nix/store/"):
        fail("AYXG CAR requires pinned Nix " + name)
    return str(path.realpath)

def _repository(ctx):
    archives = []
    for stanza in ctx.read(ctx.attr.cargo_lock).split("[[package]]")[1:]:
        fields = {}
        for line in stanza.splitlines():
            parts = line.split(" = ", 1)
            if len(parts) == 2 and parts[0] in ["name", "version", "source", "checksum"]:
                fields[parts[0]] = json.decode(parts[1])
        if "source" not in fields:
            continue
        if fields["source"] != "registry+https://github.com/rust-lang/crates.io-index" or not fields.get("checksum"):
            fail("Unpinned or unsupported CAR crate source: " + str(fields))
        stem = fields["name"] + "-" + fields["version"]
        archive = "archives/" + stem + ".tar.gz"
        download = ctx.download(
            "https://static.crates.io/crates/{}/{}.crate".format(fields["name"], stem),
            output = archive,
            sha256 = fields["checksum"],
            block = False,
        )
        archives.append((stem, archive, fields["checksum"], download))
    for stem, archive, checksum, download in archives:
        download.wait()
        ctx.extract(archive, output = "vendor/" + stem, stripPrefix = stem)
        # Bazel verified the entire archive against Cargo.lock before unpacking.
        ctx.file("vendor/" + stem + "/.cargo-checksum.json", json.encode({
            "files": {},
            "package": checksum,
        }))
    ctx.file("vendor/.root", "")
    ctx.file("BUILD.bazel", """
package(default_visibility = ["//visibility:public"])
exports_files(["vendor/.root"])
filegroup(
    name = "sources",
    srcs = glob(["vendor/**/*", "vendor/*/.cargo-checksum.json"]),
)
""")
    ctx.file("tools.bzl", "\n".join([
        key + " = " + repr(_tool(ctx, name))
        for key, name in [("CARGO", "cargo"), ("RUSTC", "rustc"), ("CC", "cc"), ("AR", "ar")]
    ]) + "\n")

car_repository = repository_rule(
    implementation = _repository,
    attrs = {"cargo_lock": attr.label(mandatory = True, allow_single_file = True)},
    environ = ["PATH"],
)
