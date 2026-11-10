#!/usr/bin/env python3
"""Export complete proof bytes and stage boundaries from original pinned Rust modules through a diagnostic child."""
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


def modules(text, directory):
    def path(match):
        name = match[2]
        file = directory / (name + '.rs')
        if not file.exists():
            file = directory / name / 'mod.rs'
        return f'#[path = "{file}"]\n{match[1]}mod {name};'
    return re.sub(r'(?m)^(pub(?:\([^)]*\))? |)mod (\w+);$', path, text)


def build_reference(source, binary):
    """Compile the diagnostic driver and every production dependency for the native CPU."""
    with tempfile.TemporaryDirectory(prefix='prover-reference-', dir=ROOT / '.lake') as temp:
        temp = Path(temp)
        (temp / 'src').mkdir()
        crate = source / 'crates/leanvm_core/src'
        compiler = source / 'crates/lean_compiler/src'
        shutil.copytree(compiler, temp / 'src', dirs_exist_ok=True)
        cpu = modules((crate / 'cpu/mod.rs').read_text(), crate / 'cpu')
        cpu += f'\npub mod prover_fixture {{ include!("{ROOT}/tests/rust/prover-fixture.rs"); }}\n'
        (temp / 'src/cpu.rs').write_text(cpu)
        library = modules((crate / 'lib.rs').read_text(), crate)
        library = library.replace(f'#[path = "{crate}/cpu/mod.rs"]', f'#[path = "{temp}/src/cpu.rs"]')
        library += '\nextern crate self as leanvm_core;\n' + '\n'.join(
            line for line in (compiler / 'lib.rs').read_text().splitlines() if not line.startswith('//!'))
        library += f'\npub mod witness_fixture {{ include!("{ROOT}/tests/rust/witness-fixture.rs");\n'
        library += '''pub fn export_words(path: &std::path::Path, values: impl IntoIterator<Item = u64>) { words(path, values); }
pub fn export_mark(args: &[String], name: &str, phase: &str, command: &str) { mark(args, name, phase, command); }
pub fn bus_programs() -> Vec<(String, Program, [F192; 2])> {
    let mut result = vec![("set".into(), Program::assemble(vec![Op::Set {o: 2, k: F192::new(7, 0, 0)}, Op::Set {o: 3, k: F192::ZERO}], HashMap::new(), 4), [F192::ZERO; 2])];
    for n in [1000, 50000] { let (source, input) = fibonacci_program(n); result.push((if n == 1000 {"fibonacci".into()} else {"fibonacci-50000".into()}, crate::compile(&crate::parse(&source).unwrap()), input)); }
    result
}
}
'''
        (temp / 'src/lib.rs').write_text(library)
        (temp / 'src/main.rs').write_text('fn main() { prover_reference::cpu::prover_fixture::run(); }\n')
        dependencies = '\n'.join(f'{name} = {{ path = "{source}/crates/{name}" }}' for name in
            ['parallel', 'primitives', 'fiat_shamir', 'pcs', 'keccak_gkr', 'verifier'])
        (temp / 'Cargo.toml').write_text('[package]\nname = "prover-reference"\nversion = "0.1.0"\nedition = "2024"\n'
            '[dependencies]\nbincode = \"1.3.3\"\ntracing = "0.1.26"\n' + dependencies + '\n[profile.release]\nlto = "thin"\ncodegen-units = 1\n')
        shutil.copy2(source / 'Cargo.lock', temp / 'Cargo.lock')
        env = dict(os.environ, PROVER_HARNESS_ROOT=str(ROOT), RUSTFLAGS='-C target-cpu=native', LEANVM_NUM_THREADS='1')
        subprocess.run(['cargo', 'build', '--release', '--jobs', '4', '--manifest-path', temp / 'Cargo.toml'], check=True, env=env)
        target = Path(env.get('CARGO_TARGET_DIR', temp / 'target')).resolve()
        shutil.copy2(target / 'release/prover-reference', binary)


def main():
    """Build the pinned production driver and check complete proofs at one and sixteen workers."""
    source = Path(sys.argv[1]).resolve()
    assert subprocess.check_output(['git', '-C', source, 'rev-parse', 'HEAD'], text=True).strip() == REVISION
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain', '--untracked-files=no'])
    destination = ROOT / 'tests/fixtures/prover'
    binary = ROOT / '.lake/prover-reference'
    build_reference(source, binary)
    env = dict(os.environ, LEANVM_NUM_THREADS='1')
    subprocess.run([binary, destination], check=True, env=env)
    with tempfile.TemporaryDirectory(prefix='prover-many-', dir=ROOT / '.lake') as temp:
        many = Path(temp)
        subprocess.run([binary, many], check=True, env={**env, 'LEANVM_NUM_THREADS': '16'})
        for fixture in destination.rglob('*.bin'):
            assert fixture.read_bytes() == (many / fixture.relative_to(destination)).read_bytes(), fixture

    manifest = {'revision': REVISION, 'files': {str(p.relative_to(destination)): {
        'bytes': p.stat().st_size, 'sha256': hashlib.sha256(p.read_bytes()).hexdigest()}
        for p in sorted(destination.rglob('*.bin'))}}
    (destination / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain', '--untracked-files=no'])


if __name__ == '__main__':
    main()
