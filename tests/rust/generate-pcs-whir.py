#!/usr/bin/env python3
"""Export WHIR kernel messages using a diagnostic child, without changing Rust arithmetic."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
from pathlib import Path
import os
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
    crate = source / 'crates/pcs/src'
    with tempfile.TemporaryDirectory(prefix='pcs-whir-') as temporary:
        temporary = Path(temporary)
        shutil.copytree(crate, temporary / 'src')
        # Preserve the entire original module; add only a diagnostic child with access to its kernels.
        (temporary / 'src/whir.rs').write_text((crate / 'whir.rs').read_text() +
            f'\npub mod pcs_fixture {{ include!("{ROOT}/tests/rust/pcs-whir-fixture.rs"); }}\n')
        (temporary / 'src/main.rs').write_text('fn main() { pcs_whir_reference::whir::pcs_fixture::run(std::path::Path::new(&std::env::args().nth(1).unwrap())); }\n')
        dependencies = '\n'.join(f'{name} = {{path = "{source}/crates/{name}"}}'
                                 for name in ['parallel', 'primitives', 'fiat_shamir'])
        (temporary / 'Cargo.toml').write_text('[package]\nname = "pcs-whir-reference"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\ntracing = "0.1.26"\n' + dependencies + '\n')
        shutil.copy2(source / 'Cargo.lock', temporary / 'Cargo.lock')
        target = ROOT / '.lake/pcs-whir-reference-target'
        env = {**os.environ, 'CARGO_TARGET_DIR': str(target), 'RUSTFLAGS': '-C target-cpu=native'}
        subprocess.run(['cargo', 'build', '--release', '--manifest-path', temporary / 'Cargo.toml', '-j', '4'], check=True, env=env)
        output = ROOT / 'tests/fixtures/pcs'
        for threads in [1, 16]:
            destination = output if threads == 1 else temporary / 'many'
            subprocess.run([target / 'release/pcs-whir-reference', destination], check=True,
                           env={**env, 'LEANVM_NUM_THREADS': str(threads)})
            if threads == 16:
                for fixture in output.glob('*.bin'):
                    if (destination / fixture.name).exists():
                        assert fixture.read_bytes() == (destination / fixture.name).read_bytes(), fixture.name
        print('WHIR wire scalar messages: identical on 1 and 16 Rust threads')
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain', '--untracked-files=no'])


if __name__ == '__main__':
    main()
