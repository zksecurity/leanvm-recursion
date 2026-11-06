#!/usr/bin/env python3
"""Generate production bincode proof fixtures and checked single-field corruptions."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
from pathlib import Path
import hashlib
import importlib.util
import os
import json
import shutil
import subprocess
import sys
import tempfile

REVISION = '9d8bce818aa7c7e18e67026e522a9b1539d0a57d'
ROOT = Path(__file__).resolve().parents[2]


def main():
    source = Path(sys.argv[1]).resolve()
    assert subprocess.check_output(['git', '-C', str(source), 'rev-parse', 'HEAD'], text=True).strip() == REVISION
    destination = ROOT / 'tests/fixtures/wire'
    with tempfile.TemporaryDirectory(prefix='wire-', dir=Path(__file__).parent) as directory:
        directory = Path(directory)
        (directory / 'src').mkdir()
        dependencies = '\n'.join(f'{name} = {{ path = "{source}/crates/{name}" }}'
                                 for name in ['leanvm_core', 'primitives', 'verifier'])
        (directory / 'Cargo.toml').write_text('[package]\nname = "wire-fixture"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nbincode = "1.3.3"\n' + dependencies + '\n')
        shutil.copyfile(Path(__file__).with_name('wire-fixture.rs'), directory / 'src/main.rs')
        result = subprocess.run(['cargo', 'run', '--release', '--manifest-path', str(directory / 'Cargo.toml'), '--', str(destination)],
                                check=True, capture_output=True, text=True)
        print(result.stdout, end='')
        checks = dict(line.split(': ', 1) for line in result.stdout.splitlines() if ': ' in line)
        assert all(name in checks for name in ['honest', 'announcement-high-limb', 'inverse-rate',
                                               'digest-high-limb', 'zero-count-root', 'bus-child', 'merkle-sibling'])
    extraction = destination / 'extraction'
    extraction.mkdir(exist_ok=True)
    spec = importlib.util.spec_from_file_location('export_extraction', Path(__file__).with_name('export-extraction.py'))
    hooks = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(hooks)
    with tempfile.TemporaryDirectory(prefix='extraction-', dir=ROOT / '.lake') as directory:
        directory = Path(directory)
        copied = directory / 'source'
        shutil.copytree(source, copied, ignore=shutil.ignore_patterns('.git', 'target'))
        hooks.instrument(copied)
        (directory / 'src').mkdir()
        dependencies = '\n'.join(f'{name} = {{ path = "{copied}/crates/{name}" }}'
                                 for name in ['leanvm_core', 'primitives', 'verifier'])
        (directory / 'Cargo.toml').write_text('[package]\nname = "extraction-fixture"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nbincode = "1.3.3"\n' + dependencies + '\n')
        shutil.copyfile(Path(__file__).with_name('wire-fixture.rs'), directory / 'src/main.rs')
        subprocess.run(['cargo', 'run', '--release', '--manifest-path', str(directory / 'Cargo.toml'), '--', str(extraction)],
                       check=True, env={**os.environ, 'EXTRACTION_OUTPUT': str(extraction)})
        assert (extraction / 'proof.bin').read_bytes() == (destination / 'proof.bin').read_bytes(), 'instrumentation changed proof'
        for name in ['proof.bin', 'bytecode.bin', 'public_input.bin', 'announcement-high-limb.bin',
                     'inverse-rate.bin', 'digest-high-limb.bin', 'zero-count-root.bin', 'bus-child.bin', 'merkle-sibling.bin']:
            (extraction / name).unlink()
    manifest = {'revision': REVISION, 'production_checks': checks, 'files': {
        str(path.relative_to(destination)): {'bytes': path.stat().st_size, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
        for path in sorted(destination.rglob('*')) if path.is_file() and path.name != 'manifest.json'}}
    (destination / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')


if __name__ == '__main__':
    main()
