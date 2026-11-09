#!/usr/bin/env python3
"""Build the unchanged native Rust program-loader and image-copy reference."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REVISION = '9d8bce818aa7c7e18e67026e522a9b1539d0a57d'


def main():
    """Link the diagnostic driver against the pinned, unmodified production crates."""
    if len(sys.argv) != 2:
        raise SystemExit('Usage: tests/rust/build-commit-setup.py LEANMULTISIG')
    source = Path(sys.argv[1]).resolve()
    assert subprocess.check_output(['git', '-C', source, 'rev-parse', 'HEAD'], text=True).strip() == REVISION
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain', '--untracked-files=no'])
    with tempfile.TemporaryDirectory(prefix='program-reference-', dir=ROOT / '.lake') as directory:
        scratch = Path(directory)
        (scratch / 'src').mkdir()
        shutil.copy2(ROOT / 'tests/rust/commit-setup.rs', scratch / 'src/main.rs')
        dependencies = '\n'.join(f'{name} = {{ path = "{source}/crates/{name}" }}'
                                 for name in ['primitives', 'leanvm_core'])
        (scratch / 'Cargo.toml').write_text('[package]\nname = "commit-setup-reference"\n'
            'version = "0.1.0"\nedition = "2024"\n[dependencies]\n' + dependencies +
            '\n[profile.release]\nlto = "thin"\ncodegen-units = 1\n')
        shutil.copy2(source / 'Cargo.lock', scratch / 'Cargo.lock')
        subprocess.run(['cargo', 'build', '--release', '--jobs', '4', '--manifest-path', scratch / 'Cargo.toml'],
                       check=True, env=dict(os.environ, RUSTFLAGS='-C target-cpu=native'))
        shutil.copy2(scratch / 'target/release/commit-setup-reference', ROOT / '.lake/commit-setup-reference')
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain', '--untracked-files=no'])


if __name__ == '__main__':
    main()
