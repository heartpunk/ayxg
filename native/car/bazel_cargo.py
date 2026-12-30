"""Build the existing CAR FFI crate in a temporary, network-free Cargo home."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("manifest", type=Path)
    parser.add_argument("vendor_marker", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--cargo", required=True)
    parser.add_argument("--rustc", required=True)
    parser.add_argument("--cc", required=True)
    parser.add_argument("--ar", required=True)
    parser.add_argument("--lean-include", required=True)
    args = parser.parse_args()
    manifest = args.manifest.absolute()
    vendor = args.vendor_marker.absolute().parent
    archive = args.archive.absolute()

    with tempfile.TemporaryDirectory(prefix="ayxg-bazel-car-") as tmp:
        root = Path(tmp)
        config = root / "config.toml"
        config.write_text(
            '[source.crates-io]\nreplace-with = "ayxg-vendor"\n'
            "[source.ayxg-vendor]\ndirectory = " + json.dumps(str(vendor)) + "\n"
        )
        env = {
            "PATH": os.pathsep.join(
                dict.fromkeys(str(Path(p).parent) for p in (args.cargo, args.rustc, args.cc, args.ar))
            ) + os.pathsep + "/bin:/usr/bin",
            "HOME": tmp,
            "CARGO_HOME": str(root / "cargo-home"),
            "RUSTC": args.rustc,
            "CC": args.cc,
            "AR": args.ar,
            "LEAN_INCLUDE_DIR": args.lean_include,
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER": args.cc,
            "CARGO_TARGET_AARCH64_APPLE_DARWIN_LINKER": args.cc,
            "RUSTFLAGS": "-C relocation-model=pic",
        }
        target = root / "target"
        subprocess.run(
            [
                args.cargo, "--config", str(config), "build", "--offline", "--locked",
                "--release", "--manifest-path", str(manifest), "--target-dir", str(target),
            ],
            cwd=tmp,
            env=env,
            check=True,
        )
        shutil.copyfile(target / "release" / "libayxg_car.a", archive)


if __name__ == "__main__":
    main()
