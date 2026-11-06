#!/usr/bin/env python3
"""Export pinned two-segment GKR messages without modifying production Rust sources."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REVISION = '9d8bce818aa7c7e18e67026e522a9b1539d0a57d'


def main():
    source = Path(sys.argv[1]).resolve()
    assert subprocess.check_output(['git', '-C', source, 'rev-parse', 'HEAD'], text=True).strip() == REVISION
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain', '--untracked-files=no'])
    crate = source / 'crates/keccak_gkr'
    destination = ROOT / 'tests/fixtures/gkr'
    destination.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='gkr-', dir=ROOT / '.lake') as temp:
        temp = Path(temp)
        (temp / 'src').mkdir()
        library = (crate / 'src/lib.rs').read_text()
        library = re.sub(r'(?m)^(pub )?mod (\w+);$',
            lambda m: f'#[path = "{crate}/src/{m[2]}.rs"]\n{m[1] or ""}mod {m[2]};', library)
        library += f'\npub mod fixture {{ include!("{ROOT}/tests/rust/gkr-fixture.rs"); }}\n'
        (temp / 'src/lib.rs').write_text(library)
        (temp / 'src/main.rs').write_text('fn main() { gkr_reference::fixture::run(); }\n')
        dependencies = '\n'.join(f'{name} = {{ path = "{source}/crates/{name}" }}' for name in
            ['parallel', 'primitives', 'fiat_shamir', 'pcs'])
        (temp / 'Cargo.toml').write_text('[package]\nname = "gkr-reference"\nversion = "0.1.0"\nedition = "2024"\n'
            '[features]\nbench = []\n[dependencies]\ntracing = "0.1.26"\n' + dependencies + '\n[profile.release]\nlto = "thin"\ncodegen-units = 1\n')
        shutil.copy2(source / 'Cargo.lock', temp / 'Cargo.lock')
        env = dict(os.environ, RUSTFLAGS='-C target-cpu=native', LEANVM_NUM_THREADS='1')
        subprocess.run(['cargo', 'build', '--release', '--jobs', '4', '--manifest-path', temp / 'Cargo.toml'], check=True, env=env)
        binary = ROOT / '.lake/gkr-reference'
        shutil.copy2(temp / 'target/release/gkr-reference', binary)
        # The active fixture includes the fourteen real metadata slots from the VM stack.
        active = destination / 'active'
        active.mkdir(exist_ok=True)
        shutil.copy2(ROOT / 'tests/fixtures/witness/keccak/q-keccak.bin', active / 'committed.bin')
        subprocess.run([binary, active, active / 'committed.bin'], check=True, env=env)
        # Four full blocks expose every packed-instance boundary and block weight.
        heavy = destination / 'heavy'
        heavy.mkdir(exist_ok=True)
        n = 2048
        state = 0x123456789abcdef0
        initial = [[0] * n for _ in range(64)]
        for i in range(n):
            for lane in range(25):
                state = (state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
                initial[lane][i] = state
        # Generate the middle using the same production witness builder in a separate diagnostic.
        # Input files contain honest middle states exported by a first native generation pass.
        (heavy / 'committed.bin').write_bytes(b''.join(struct.pack('<Q', v) for row in initial for v in row))
        subprocess.run([binary, heavy, heavy / 'committed.bin', 'generate'], check=True, env=env)
    manifest = {'revision': REVISION, 'files': {str(p.relative_to(destination)): {
        'bytes': p.stat().st_size, 'sha256': hashlib.sha256(p.read_bytes()).hexdigest()}
        for p in sorted(destination.rglob('*.bin'))}}
    (destination / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain', '--untracked-files=no'])


if __name__ == '__main__':
    main()
