#!/usr/bin/env python3
"""Generate packed ring-switch known answers without changing pinned Rust sources."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REVISION = '9d8bce818aa7c7e18e67026e522a9b1539d0a57d'


def main():
    source = Path(sys.argv[1]).resolve()
    assert subprocess.check_output(['git', '-C', str(source), 'rev-parse', 'HEAD'], text=True).strip() == REVISION
    assert not subprocess.check_output(['git', '-C', str(source), 'status', '--porcelain', '--untracked-files=no'], text=True).strip()
    with tempfile.TemporaryDirectory(prefix='leanvm-pcs-fixtures-') as temporary:
        temporary = Path(temporary)
        (temporary / 'src').mkdir()
        (temporary / 'src/main.rs').write_text((ROOT / 'tests/rust/pcs-fixture.rs').read_text())
        (temporary / 'Cargo.toml').write_text('[package]\nname = "leanvm-pcs-fixture"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\n' + '\n'.join(f'{name} = {{path = "{source}/crates/{name}"}}' for name in ['pcs', 'primitives']) + '\n')
        target = ROOT / '.lake/pcs-fixture-target'
        subprocess.run(['cargo', 'build', '--release', '--manifest-path', str(temporary / 'Cargo.toml'), '-j', '4'], check=True, env={**os.environ, 'CARGO_TARGET_DIR': str(target), 'RUSTFLAGS': '-C target-cpu=native'})
        for name in ['set', 'fibonacci', 'keccak']:
            output = ROOT / f'tests/fixtures/pcs/{name}'
            for threads in [1, 16]:
                destination = output if threads == 1 else temporary / name
                encoding = ROOT / 'tests/fixtures/pcs/encoded.bin' if threads == 1 else temporary / 'encoded.bin'
                subprocess.run([str(target / 'release/leanvm-pcs-fixture'), str(ROOT / f'tests/fixtures/witness/{name}/q-keccak.bin'), str(destination), str(encoding)], check=True, env={**os.environ, 'LEANVM_NUM_THREADS': str(threads)})
                if threads == 16:
                    assert encoding.read_bytes() == (ROOT / 'tests/fixtures/pcs/encoded.bin').read_bytes()
                    for field in ['slices', 'target']:
                        assert (output / f'{field}.bin').read_bytes() == (destination / f'{field}.bin').read_bytes()
            print(f'{name}: all packed slice values and ring target identical on 1 and 16 Rust threads')


if __name__ == '__main__':
    main()
