#!/usr/bin/env python3
"""Export pinned Rust witness buffers without editing production source files."""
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
REVISION = '9d8bce818aa7c7e18e67026e522a9b1539d0a57d'


def main():
    source = Path(sys.argv[1]).resolve()
    assert subprocess.check_output(['git', '-C', source, 'rev-parse', 'HEAD'], text=True).strip() == REVISION
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain', '--untracked-files=no'])
    crate = source / 'crates/leanvm_core'
    destination = ROOT / 'tests/fixtures/witness'
    with tempfile.TemporaryDirectory(prefix='witness-', dir=ROOT / '.lake') as temp:
        temp = Path(temp)
        (temp / 'src').mkdir()
        # Absolute module paths retain the original modules, including private buffers.
        # Only the crate root is reproduced, to add a read-only diagnostic child module.
        library = (crate / 'src/lib.rs').read_text()
        library = re.sub(r'(?m)^pub mod (\w+);$',
            lambda m: f'#[path = "{crate}/src/{m[1] + ".rs" if (crate / "src" / (m[1] + ".rs")).exists() else m[1] + "/mod.rs"}"]\npub mod {m[1]};', library)
        compiler = source / 'crates/lean_compiler/src'
        compiler_library = '\n'.join(line for line in (compiler / 'lib.rs').read_text().splitlines()
                                     if not line.startswith('//!'))
        shutil.copytree(compiler, temp / 'src', dirs_exist_ok=True)
        library += '\nextern crate self as leanvm_core;\n' + compiler_library
        library += f'\npub mod witness_fixture {{ include!("{ROOT}/tests/rust/witness-fixture.rs"); }}\n'
        (temp / 'src/lib.rs').write_text(library)
        (temp / 'src/main.rs').write_text('fn main() { witness_reference::witness_fixture::run(); }\n')
        dependencies = '\n'.join(f'{name} = {{ path = "{source}/crates/{name}" }}' for name in
            ['parallel', 'primitives', 'fiat_shamir', 'pcs', 'keccak_gkr', 'verifier'])
        (temp / 'Cargo.toml').write_text('[package]\nname = "witness-reference"\nversion = "0.1.0"\nedition = "2024"\n'
            '[dependencies]\ntracing = "0.1.26"\n' + dependencies + '\n[profile.release]\nlto = "thin"\ncodegen-units = 1\n')
        shutil.copy2(source / 'Cargo.lock', temp / 'Cargo.lock')
        env = dict(os.environ, RUSTFLAGS='-C target-cpu=native', LEANVM_NUM_THREADS=os.environ.get('LEANVM_NUM_THREADS', '1'))
        subprocess.run(['cargo', 'build', '--release', '--jobs', '4', '--manifest-path', temp / 'Cargo.toml'], check=True, env=env)
        shutil.copy2(temp / 'target/release/witness-reference', ROOT / '.lake/witness-reference')
        command = [temp / 'target/release/witness-reference', destination]
        subprocess.run(command, check=True, env=env, stdout=subprocess.DEVNULL)  # warmup
        result = subprocess.run(command, check=True, env=env, capture_output=True, text=True)
        print(result.stdout, end='')
    manifest = {'revision': REVISION, 'workload': 'SET, active even/odd Keccak and pinned CLI Fibonacci-in-the-exponent N=1000',
        'files': {str(p.relative_to(destination)): {'bytes': p.stat().st_size,
            'sha256': hashlib.sha256(p.read_bytes()).hexdigest()}
            for p in sorted(destination.rglob('*.bin'))}}
    (destination / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain', '--untracked-files=no'])


if __name__ == '__main__':
    main()
