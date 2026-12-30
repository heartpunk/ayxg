"""Link AYXG's Cargo/C implementation and Lean ABI wrappers for the interpreter."""

load("@ayxg_car_crates//:tools.bzl", "AR", "CARGO", "CC", "RUSTC")
load("@ifrl//bazel/lean:defs.bzl", "LeanModuleInfo")
load("@ifrl_lean_tools//:tools.bzl", "LEAN")

_PYTHON = "@rules_python//python:toolchain_type"

def _impl(ctx):
    python = ctx.toolchains[_PYTHON].py3_runtime.interpreter_path
    if not python:
        fail("The CAR build requires the shared Nix Python runtime")
    lean = ctx.attr.module[LeanModuleInfo]
    # Car imports only Std. Mirror the module identity supplied by IFRL's
    # Lean action without relying on its private setup file.
    source = ctx.file.source
    module_path = lean.name.replace(".", "/") + ".lean"
    if not source.path.endswith(module_path):
        fail("Source does not match the CAR module")
    setup = ctx.actions.declare_file(ctx.label.name + ".setup.json")
    ctx.actions.write(setup, json.encode({
        "name": lean.name,
        "package": "ayxg",
        "isModule": True,
        "options": {},
        "plugins": [],
        "dynlibs": [],
        "importArts": {},
    }))
    prefix = LEAN.rsplit("/", 2)[0]
    bridge = ctx.actions.declare_file(ctx.label.name + ".c")
    static = ctx.actions.declare_file("lib" + ctx.label.name + "_rust.a")
    shared = ctx.actions.declare_file("lib" + ctx.label.name + ctx.attr.suffix)
    ctx.actions.run(
        executable = ctx.attr.builder[DefaultInfo].files_to_run,
        inputs = depset(
            [ctx.file.manifest, ctx.file.vendor_marker] + ctx.files.crate_sources + ctx.files.sources,
        ),
        outputs = [static],
        arguments = [
            ctx.file.manifest.path, ctx.file.vendor_marker.path, static.path,
            "--cargo", CARGO,
            "--rustc", RUSTC,
            "--cc", CC,
            "--ar", AR,
            "--lean-include", prefix + "/include",
        ],
        env = {"PATH": python.rsplit("/", 1)[0]},
        mnemonic = "AyxgCarCargo",
        progress_message = "Compiling AYXG's locked native CAR implementation",
    )
    ctx.actions.run(
        executable = LEAN,
        inputs = [source, setup, lean.olean],
        outputs = [bridge],
        arguments = [
            "--root", source.path[:-len(module_path)] or ".", "--setup", setup.path,
            "-c", bridge.path, source.path,
        ],
        mnemonic = "AyxgCarLeanC",
        progress_message = "Generating native wrappers for Ayxg.Storage.Car",
    )
    ctx.actions.run(
        executable = prefix + "/bin/leanc",
        inputs = [bridge, static],
        outputs = [shared],
        # Match Lake’s export-enabled C objects so Lean can resolve @[extern] wrappers.
        arguments = ctx.attr.link_flags + ["-fPIC", "-DLEAN_EXPORTING", "-o", shared.path, bridge.path, static.path] + ctx.attr.system_libs,
        mnemonic = "AyxgCarLink",
        progress_message = "Linking the AYXG CAR library for Lean",
    )
    return [DefaultInfo(files = depset([shared])), OutputGroupInfo(cargo_archive = depset([static]))]

car_native_library = rule(
    implementation = _impl,
    toolchains = [_PYTHON],
    attrs = {
        "builder": attr.label(mandatory = True, executable = True, cfg = "exec"),
        "manifest": attr.label(mandatory = True, allow_single_file = True),
        "sources": attr.label_list(allow_files = True),
        "vendor_marker": attr.label(mandatory = True, allow_single_file = True),
        "crate_sources": attr.label(mandatory = True, allow_files = True),
        "source": attr.label(mandatory = True, allow_single_file = [".lean"]),
        "module": attr.label(mandatory = True, providers = [LeanModuleInfo]),
        "suffix": attr.string(mandatory = True),
        "link_flags": attr.string_list(),
        "system_libs": attr.string_list(),
    },
)
