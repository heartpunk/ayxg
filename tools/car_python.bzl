"""Make the flake's CAR codec and its data files available as Bazel runfiles."""

def _car_python(ctx):
    root = ctx.getenv("AYXG_CAR_PYTHON")
    if not root or not root.startswith("/nix/store/"):
        fail("Run Bazel in the project flake with AYXG_CAR_PYTHON set")
    site = ctx.path(root + "/lib/python3.12/site-packages")
    if not site.get_child("dag_cbor/__init__.py").exists:
        fail("AYXG_CAR_PYTHON does not contain dag_cbor")
    ctx.symlink(site, "site-packages")
    ctx.file("BUILD.bazel", """\
load("@rules_python//python:defs.bzl", "py_library")
py_library(
    name = "pkg",
    srcs = glob(["site-packages/**/*.py"]),
    data = glob(["site-packages/**/*"], exclude = ["**/*.py", "**/__pycache__/**"]),
    imports = ["site-packages"],
    precompile = "disabled",
    visibility = ["//visibility:public"],
)
""")

car_python_repository = repository_rule(
    implementation = _car_python,
    configure = True,
    local = True,
)
