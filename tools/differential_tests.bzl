"""Bazel entry points for the AYXG differential campaigns."""

load("@rules_python//python:defs.bzl", "py_test")

def differential_tests():
    scripts = native.glob(["tests/differential_*.py", "tests/array_equality_differential.py"])
    for script in scripts:
        name = script[len("tests/"):-len(".py")]
        py_test(
            name = name + "_test",
            size = "medium",
            timeout = "long",
            main = "tests/tools/run_differential.py",
            srcs = ["tests/tools/run_differential.py"] + scripts,
            args = [
                "$(rlocationpath :{})".format(script),
                "$(rlocationpath :differential_lean)",
            ],
            data = [":differential_lean"] + native.glob(["tests/regressions/*.json"]) + select({
                "@platforms//os:linux": ["@ayxg_native//:libstdc++.so.6"],
                "//conditions:default": [],
            }),
            env = select({
                "@platforms//os:linux": {
                    "AYXG_LIBSTDCXX_RLOCATION": "$(rlocationpath @ayxg_native//:libstdc++.so.6)",
                },
                "//conditions:default": {},
            }),
            deps = [":z3", "@rules_python//python/runfiles"],
        )
