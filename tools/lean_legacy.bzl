"""Lean actions for AYXG sources that use the legacy import system."""

load("@ifrl//bazel/lean:defs.bzl", "LeanModuleInfo")
load("@ifrl_lean_tools//:tools.bzl", "LEAN")

def _legacy_module(ctx):
    name = ctx.attr.module_name
    source = ctx.file.src
    source_suffix = name.replace(".", "/") + ".lean"
    if not source.path.endswith(source_suffix):
        fail("Source path does not match Lean module " + name)
    root = source.path[:-len(source_suffix)] or "."

    imports = {}
    partitions = []
    for dep in ctx.attr.deps:
        info = dep[LeanModuleInfo]
        if info.server == None:
            imports[info.name] = [[info.olean.path]]
            partitions.append(info.olean)
        else:
            private = [
                file
                for file in dep[DefaultInfo].files.to_list()
                if file.path == info.olean.path + ".private"
            ]
            if len(private) != 1:
                fail("Missing private olean for " + info.name)
            imports[info.name] = [
                [info.olean.path, info.server.path, private[0].path],
                [info.ir_sig.path, info.ir.path],
            ]
            partitions.extend([info.olean, info.server, private[0], info.ir_sig, info.ir])

    external = ctx.files._artifacts
    roots = {}
    for artifact in external:
        prefix, relative = artifact.path.split("/lib/", 1)
        roots[prefix + "/lib/" + relative.split("/", 1)[0]] = True

    stem = ctx.label.name
    olean = ctx.actions.declare_file(stem + ".olean")
    ilean = ctx.actions.declare_file(stem + ".ilean")
    setup = ctx.actions.declare_file(stem + ".setup.json")
    ctx.actions.write(setup, json.encode({
        "name": name,
        "package": "ayxg",
        "isModule": False,
        "options": {"weak.linter.concreteInstances": False},
        "plugins": [],
        "dynlibs": [],
        "importArts": imports,
    }))

    args = ctx.actions.args()
    args.add("--root", root)
    args.add("--setup", setup)
    args.add("-o", olean)
    args.add("-i", ilean)
    args.add(source)
    ctx.actions.run(
        executable = LEAN,
        arguments = [args],
        inputs = depset([source, setup] + partitions + external),
        outputs = [olean, ilean],
        env = {"LEAN_PATH": ":".join(sorted(roots))},
        mnemonic = "LeanModule",
        progress_message = "Compiling " + name,
    )
    return [
        DefaultInfo(files = depset([olean, ilean])),
        LeanModuleInfo(name = name, olean = olean, server = None, ir_sig = None, ir = None),
    ]

lean_legacy_module = rule(
    implementation = _legacy_module,
    attrs = {
        "src": attr.label(mandatory = True, allow_single_file = [".lean"]),
        "module_name": attr.string(mandatory = True),
        "deps": attr.label_list(providers = [LeanModuleInfo]),
        "_artifacts": attr.label(default = Label("@ifrl_lean_artifacts//:artifacts")),
    },
)
