"""Run checks against the artifacts produced by the ordinary Lean module graph."""

load("@ifrl//bazel/lean:defs.bzl", "LeanModuleInfo")
load("@ifrl_lean_tools//:tools.bzl", "LEAN")

_LeanRunfiles = provider(fields = ["entries"])

_ARTIFACT_SUFFIXES = [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]

def _collect(target, ctx):
    transitive = [
        dep[_LeanRunfiles].entries
        for attr_name in ["deps", "srcs"]
        for dep in getattr(ctx.rule.attr, attr_name, [])
        if _LeanRunfiles in dep
    ]
    entries = []
    if LeanModuleInfo in target:
        info = target[LeanModuleInfo]
        stem = info.name.replace(".", "/")
        source = getattr(ctx.rule.file, "src", None)
        priority = 1 if source != None else 0
        files = target[DefaultInfo].files.to_list() + [info.olean, info.server, info.ir, info.ir_sig]
        artifact_stem = info.olean.path[:-len(".olean")]
        for file in files:
            if file != None and file.path.startswith(artifact_stem):
                suffix = file.path[len(artifact_stem):]
                if suffix in _ARTIFACT_SUFFIXES:
                    entries.append(("imports/" + stem + suffix, file, priority))
        if source != None and (info.name == "Ayxg" or info.name.startswith("Ayxg.")):
            entries.append(("sources/" + stem + ".lean", source, priority))
    return [_LeanRunfiles(entries = depset(entries, transitive = transitive))]

_runtime_aspect = aspect(implementation = _collect, attr_aspects = ["deps", "srcs"])

def _runfile_path(ctx, file):
    if file.short_path.startswith("../"):
        return file.short_path[3:]
    return ctx.workspace_name + "/" + file.short_path

def _launcher(ctx):
    files = {}
    priorities = {}
    for dep in ctx.attr.deps:
        for path, file, priority in dep[_LeanRunfiles].entries.to_list():
            current = priorities.get(path, -1)
            if priority == current and files[path] != file:
                fail("Multiple Lean artifacts supply {}: {} and {}".format(path, files[path].path, file.path))
            if priority > current:
                files[path] = file
                priorities[path] = priority
    for file in ctx.files._cache:
        relative = file.path.split("/lib/", 1)[1].split("/", 1)[1]
        path = "imports/" + relative
        if path not in files:
            files[path] = file

    manifest = ctx.actions.declare_file(ctx.label.name + ".lean-files")
    ctx.actions.write(manifest, "".join([
        path + "\t" + _runfile_path(ctx, files[path]) + "\n"
        for path in sorted(files)
    ]))
    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.expand_template(
        template = ctx.file._template,
        output = script,
        substitutions = {
            "%{lean}": LEAN,
            "%{manifest}": _runfile_path(ctx, manifest),
            "%{script}": _runfile_path(ctx, ctx.file.src) if ctx.file.src else "",
            "%{program}": _runfile_path(ctx, ctx.file.program) if ctx.file.program else "",
            "%{arguments}": " ".join(["'" + arg.replace("'", "'\\''") + "'" for arg in ctx.attr.check_args]),
            "%{audit}": "1" if ctx.attr.forbid_sorry_axiom else "0",
        },
        is_executable = True,
    )
    return [DefaultInfo(
        executable = script,
        runfiles = ctx.runfiles(files = files.values() + ctx.files.data + ctx.files.src + ctx.files.program + [manifest]),
    )]

_attrs = {
    "deps": attr.label_list(aspects = [_runtime_aspect]),
    "src": attr.label(allow_single_file = [".lean"]),
    "program": attr.label(allow_single_file = [".sh"]),
    "data": attr.label_list(allow_files = True),
    "check_args": attr.string_list(),
    "forbid_sorry_axiom": attr.bool(),
    "_cache": attr.label(default = "@ifrl_lean_artifacts//:artifacts"),
    "_template": attr.label(default = "//tools:lean_check.sh", allow_single_file = True),
}

lean_check_test = rule(implementation = _launcher, attrs = _attrs, test = True)
lean_check_runner = rule(implementation = _launcher, attrs = _attrs, executable = True)
