#!/usr/bin/env python3
"""Generate a real, pinned three-node aggregation with an unchanged Rust prover."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REVISION = '9d8bce818aa7c7e18e67026e522a9b1539d0a57d'


def main():
    source = Path(sys.argv[1]).resolve()
    assert subprocess.check_output(['git', '-C', source, 'rev-parse', 'HEAD'], text=True).strip() == REVISION
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain'])
    destination = ROOT / 'tests/fixtures/aggregation'
    destination.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='aggregation-reference-', dir=ROOT / '.lake') as directory:
        directory = Path(directory)
        (directory / 'src').mkdir()
        aggregation = (source / 'crates/rec_aggregation/src/aggregation.rs').read_text()
        # Export-only hooks in a diagnostic copy. All dependencies, especially
        # leanvm_core::cpu::prove, are compiled directly from the clean checkout.
        replacements = {
            '    hints.install(&mut program);\n    let (proof, stats) =': '    hints.install(&mut program);\n    fixture::capture(&program, public_input);\n    let (proof, stats) =',
            '    fn install(self, guest: &mut Program) {': '    fn install(self, guest: &mut Program) {\n        fixture::capture_hints(&self);',
            'include_str!("../guests/lean_ethereum.py")': f'include_str!("{source}/crates/rec_aggregation/guests/lean_ethereum.py")',
        }
        for old, new in replacements.items():
            assert aggregation.count(old) >= 1, old
            aggregation = aggregation.replace(old, new)
        aggregation += f'\npub mod fixture {{ include!("{ROOT}/tests/rust/aggregation-fixture.rs"); }}\n'
        (directory / 'src/lib.rs').write_text(aggregation)
        (directory / 'src/main.rs').write_text('fn main() { aggregation_reference::fixture::run(); }\n')
        dependencies = '\n'.join(f'{name} = {{ path = "{source}/crates/{name}" }}' for name in
            ['primitives', 'parallel', 'pcs', 'keccak_gkr', 'leanvm_core', 'lean_compiler', 'signatures', 'lean_da', 'verifier'])
        (directory / 'Cargo.toml').write_text('[package]\nname = "aggregation-reference"\nversion = "0.1.0"\nedition = "2024"\n'
            '[dependencies]\nbincode = "1.3.3"\nserde = "1"\nrand = "0.9"\ntracing = "0.1.26"\n' + dependencies +
            '\n[profile.release]\nlto = "thin"\ncodegen-units = 1\n')
        shutil.copy2(source / 'Cargo.lock', directory / 'Cargo.lock')
        env = dict(os.environ, RUSTFLAGS='-C target-cpu=native', LEANVM_NUM_THREADS='1',
                   AGGREGATION_OUTPUT=str(destination), CARGO_TARGET_DIR=str(ROOT / '.lake/aggregation-reference-target'))
        subprocess.run(['cargo', 'build', '--release', '--jobs', '4', '--manifest-path', directory / 'Cargo.toml'], check=True, env=env)
        result = subprocess.run([ROOT / '.lake/aggregation-reference-target/release/aggregation-reference'], check=True, env=env,
                                capture_output=True, text=True)
        print(result.stdout, end='')
        (destination / 'rust-timings.txt').write_text(result.stdout)
    files = {}
    for path in sorted([*destination.rglob('*.bin'), destination / 'rust-timings.txt']):
        data = path.read_bytes()
        files[str(path.relative_to(destination))] = {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}
        if path.name in ['bytecode.bin', 'memory.bin', 'inputs.bin']:
            compressed = path.with_suffix('.bin.gz')
            compressed.write_bytes(gzip.compress(data, mtime=0))
            path.unlink()
            files[str(path.relative_to(destination))]['storage'] = str(compressed.relative_to(destination))
            files[str(path.relative_to(destination))]['compressed_bytes'] = compressed.stat().st_size
            files[str(path.relative_to(destination))]['compressed_sha256'] = hashlib.sha256(compressed.read_bytes()).hexdigest()
    manifest = {'revision': REVISION, 'kbc': 19, 'nodes': {'left': [], 'right': [], 'parent': ['left', 'right']},
                'signatures': 'five leanXMSS signatures from a full production key, seed 42 repeated 32 times',
                'files': files}
    (destination / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain'])


if __name__ == '__main__':
    main()
