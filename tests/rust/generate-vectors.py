#!/usr/bin/env python3
"""Run unmodified leanMultisig verifier sources; print the Rust comparison vectors."""
from pathlib import Path
import subprocess
import sys
import tempfile

source = Path(sys.argv[1]).resolve()
revision = subprocess.check_output(['git', '-C', str(source), 'rev-parse', 'HEAD'], text=True).strip()
assert revision == '9d8bce818aa7c7e18e67026e522a9b1539d0a57d'
errors = ('FieldElementLength DigestHalf MultilinearSize NotPowerOfTwo StreamNotWholeElements '
          'StreamExhausted GrindingNonce MerkleOpeningMissing MerkleOpeningShape '
          'MerkleRootMismatch StreamNotConsumed MerkleNotConsumed').split()
wrapper = '#[derive(Debug)] enum VerifierError {' + ','.join(errors) + '}\n'
wrapper += 'fn require(b: bool, e: VerifierError) -> Result<(), VerifierError> { if b { Ok(()) } else { Err(e) } }\n'
for name in ['field', 'hash', 'multilinear', 'merkle', 'transcript']:
    wrapper += f'#[path = "{source}/crates/verifier/src/{name}.rs"] mod {name};\n'
wrapper += Path(__file__).with_name('vectors.rs').read_text()
with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as temp:
    temp = Path(temp)
    (temp / 'main.rs').write_text(wrapper)
    subprocess.run(['rustc', '--edition=2024', '-Awarnings', '-O', str(temp / 'main.rs'), '-o', str(temp / 'vectors')], check=True)
    subprocess.run([str(temp / 'vectors')], check=True)
