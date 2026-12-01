"""Fetch cached artifacts for AYXG's Lean build and the specified checks."""

from collections.abc import Sequence
import json
import subprocess
import sys


# Cache.IO.isPartOfMathlibCache at Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
# restricted to AYXG's pinned package graph.
CACHE_NAMESPACES = {
    "Aesop",
    "Batteries",
    "Cli",
    "ImportGraph",
    "LeanSearchClient",
    "Mathlib",
    "Plausible",
    "ProofWidgets",
    "Qq",
}
TOOLCHAIN_NAMESPACES = {"Init", "Lake", "Lean", "Std"}


def module_lists(output: str, sources: Sequence[str]) -> list[list[str]]:
    lines = output.splitlines()
    if len(lines) != len(sources):
        raise SystemExit(f"Expected {len(sources)} module lists, got {len(lines)}")

    results = []
    for source, line in zip(sources, lines):
        try:
            names = json.loads(line)
        except json.JSONDecodeError as error:
            raise SystemExit(f"Invalid module list for {source}: {error}") from error
        if not isinstance(names, list) or not all(isinstance(name, str) for name in names):
            raise SystemExit(f"Expected module names for {source}, got {line}")
        results.append(names)
    return results


def lake_query(*targets: str) -> list[list[str]]:
    output = subprocess.check_output(["lake", "query", "--json", *targets], text=True)
    return module_lists(output, targets)


def cache_modules(checks: list[str]) -> list[str]:
    [library_modules] = lake_query("Ayxg:modules")
    if not library_modules:
        raise SystemExit("Lake returned no modules for Ayxg")

    roots = set(library_modules)
    if checks:
        # These files are checked by `lake env lean` outside the library targets.
        output = subprocess.check_output(
            ["lake", "env", "lean", "--run", "tests/lean_bridge/ImportOutline.lean"],
            input="\n".join(checks) + "\n",
            text=True,
        )
        for imports in module_lists(output, checks):
            roots.update(
                name for name in imports if name.split(".", 1)[0] not in TOOLCHAIN_NAMESPACES
            )

    closures = lake_query(*(f"+{name}:transImports" for name in sorted(roots)))
    # An extra check can directly import a cache module, so include the roots.
    return sorted(
        name for name in roots.union(*closures) if name.split(".", 1)[0] in CACHE_NAMESPACES
    )


def main() -> int:
    modules = cache_modules(sys.argv[1:])
    if not modules:
        raise SystemExit("No cache modules found for AYXG's Lean checks")
    print(f"Fetching Mathlib cache for {len(modules)} modules", flush=True)
    return subprocess.run(["lake", "exe", "cache", "get", *modules], check=False).returncode


if __name__ == "__main__":
    sys.exit(main())
