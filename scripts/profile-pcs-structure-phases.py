#!/usr/bin/env python3
"""Measure complete byte-checked PCS proofs against the audited native denominators."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parents[1]


def main():
    """Retain three inherited-counter samples and exact build/reference provenance."""
    if len(sys.argv) != 2:
        raise SystemExit('Usage: scripts/profile-pcs-structure-phases.py OUTPUT.json')
    os.chdir(ROOT)
    sources = [*sorted((ROOT / 'LeanVmSecurity/Commit').glob('*.lean')),
               *sorted((ROOT / 'LeanVmSecurity/Prover').rglob('*.lean')),
               *sorted((ROOT / '.lake/packages/CompStark/CompStark/Pcs').glob('*.lean')),
               ROOT / 'lakefile.lean', ROOT / 'lake-manifest.json']
    hashes = lambda: {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    before = hashes()
    subprocess.run(['systemd-run', '--user', '--scope', '-p', 'MemoryMax=12G', '--',
                    'lake', 'build', 'proverStages'], check=True)
    binary = ROOT / '.lake/build/bin/proverStages'
    audit = ROOT / 'docs/prover-counter-audit.json'
    sampler = runpy.run_path(str(ROOT / 'scripts/profile-clmul.py'))['sample']
    report = dict(metadata=dict(recorded_at=datetime.now(timezone.utc).isoformat(),
        revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
        shared_revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT / '.lake/packages/CompStark', text=True).strip(),
        binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
        sources=before,
        manifest=json.loads((ROOT / 'lake-manifest.json').read_text()),
        audited_native_reference=str(audit.relative_to(ROOT)),
        audited_native_sha256=hashlib.sha256(audit.read_bytes()).hexdigest(),
        method='Inherited instructions:u/cycles:u installed before exec; always enabled, acknowledged interval differences. One worker, CPU 5; three repetitions. PCS includes its children; medians are per phase. Native denominators are the audited full-native matching intervals, not remeasured by this script.'), runs=[])
    with tempfile.TemporaryDirectory(prefix='structure-phases-', dir=ROOT / '.lake') as directory:
        for repetition in range(3):
            for fixture in ['set', 'fibonacci']:
                out = Path(directory) / f'{repetition}-{fixture}'
                out.mkdir()
                row = sampler(binary, 'lean', fixture, out)
                assert 'native proof accepted by certified byte verifier' in row['output'], row['output']
                report['runs'].append(dict(repetition=repetition, **row))
                assert before == hashes(), 'Sources changed during the build/phase capture'
                Path(sys.argv[1]).write_text(json.dumps(report, indent=2) + '\n')
                print(repetition, fixture, {k: round(v[0]/1e6, 3) for k, v in row['phases'].items()}, flush=True)


if __name__ == '__main__':
    main()
