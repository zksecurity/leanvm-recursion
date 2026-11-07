#!/usr/bin/env python3
"""Build read-only pinned Rust verifier adapters and regenerate the Fibonacci wire fixture."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REVISION = "9d8bce818aa7c7e18e67026e522a9b1539d0a57d"


def main():
    source = Path(sys.argv[1]).resolve()
    assert subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip() == REVISION
    assert not subprocess.check_output(["git", "-C", source, "status", "--porcelain", "--untracked-files=no"])
    destination = ROOT / "tests/fixtures/wire/fibonacci"
    env = dict(os.environ, RUSTFLAGS="-C target-cpu=native", LEANVM_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(prefix="verifier-reference-", dir=ROOT / ".lake") as directory:
        directory = Path(directory)
        (directory / "src").mkdir()
        crate = source / "crates/leanvm_core"
        library = (crate / "src/lib.rs").read_text()
        library = re.sub(r"(?m)^pub mod (\w+);$", lambda match:
            f'#[path = "{crate}/src/{match[1] + ".rs" if (crate / "src" / (match[1] + ".rs")).exists() else match[1] + "/mod.rs"}"]\npub mod {match[1]};', library)
        compiler = source / "crates/lean_compiler/src"
        shutil.copytree(compiler, directory / "src", dirs_exist_ok=True)
        library += "\nextern crate self as leanvm_core;\n" + "\n".join(
            line for line in (compiler / "lib.rs").read_text().splitlines() if not line.startswith("//!"))
        library += f'\n#[path = "{ROOT}/tests/rust/fibonacci-wire-fixture.rs"] pub mod fixture;\n'
        (directory / "src/lib.rs").write_text(library)
        (directory / "src/main.rs").write_text("fn main() { verifier_fixture::fixture::run(); }\n")
        dependencies = "\n".join(f'{name} = {{ path = "{source}/crates/{name}" }}' for name in
            ["parallel", "primitives", "fiat_shamir", "pcs", "keccak_gkr", "verifier"])
        (directory / "Cargo.toml").write_text(
            '[package]\nname="verifier-fixture"\nversion="0.1.0"\nedition="2024"\n'
            '[dependencies]\ntracing="0.1.26"\nbincode="1.3.3"\n' + dependencies +
            '\n[profile.release]\nlto="thin"\ncodegen-units=1\n')
        shutil.copy2(source / "Cargo.lock", directory / "Cargo.lock")
        result = subprocess.run(["cargo", "run", "--release", "--jobs", "4", "--manifest-path",
            directory / "Cargo.toml", "--", destination], check=True, env=env, capture_output=True, text=True)
        print(result.stdout, end="")
        checks = dict(line.split(": ", 1) for line in result.stdout.splitlines() if ": " in line)
        manifest = {"revision": REVISION, "program": "pinned CLI Fibonacci-in-the-exponent N=1000",
            "production_checks": checks, "files": {path.name: {"bytes": path.stat().st_size,
                "sha256": hashlib.sha256(path.read_bytes()).hexdigest()} for path in sorted(destination.glob("*.bin"))}}
        (destination / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
        # The standalone verifier has portable software field arithmetic, exactly as pinned.
        (directory / "src/lib.rs").unlink()
        shutil.copy2(ROOT / "tests/rust/verifier-bench.rs", directory / "src/main.rs")
        subprocess.run(["cargo", "build", "--release", "--jobs", "4", "--manifest-path",
            directory / "Cargo.toml"], check=True, env=env)
        shutil.copy2(directory / "target/release/verifier-fixture", ROOT / ".lake/rust-verifier")
    assert not subprocess.check_output(["git", "-C", source, "status", "--porcelain", "--untracked-files=no"])


if __name__ == "__main__":
    main()
