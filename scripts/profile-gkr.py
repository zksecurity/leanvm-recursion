#!/usr/bin/env python3
"""Count disjoint production Keccak phases with exact conformance on both fixtures."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PHASES = ['total', 'setup', 'rmfe', 'product', 'pack', 'position', 'batch', 'openings',
          'pack-maps', 'pack-tensor', 'pack-coefficients', 'pack-folds']


def main():
    os.chdir(ROOT)
    if len(sys.argv) != 2:
        raise SystemExit('Usage: scripts/profile-gkr.py OUTPUT.json')
    output = Path(sys.argv[1])
    subprocess.run(['systemd-run', '--user', '--scope', '-p', 'MemoryMax=12G', '--',
                    'lake', 'build', 'keccakGkrTests'], check=True)
    records = []
    with tempfile.TemporaryDirectory(prefix='gkr-phases-', dir='.lake') as scratch:
        scratch = Path(scratch).resolve()
        executable = scratch / 'keccakGkrTests'
        shutil.copy2('.lake/build/bin/keccakGkrTests', executable)
        metadata = dict(cpu=subprocess.check_output(['lscpu'], text=True), affinity_cpu=5,
                        head=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
                        binary_sha256=hashlib.sha256(executable.read_bytes()).hexdigest(),
                        fixture_manifest=json.loads(Path('tests/fixtures/gkr/manifest.json').read_text()),
                        source_sha256={str(p): hashlib.sha256(p.read_bytes()).hexdigest()
                                       for p in [*sorted(Path('LeanVmSecurity/Prover/Keccak').glob('*.lean')),
                                                 Path('bench/KeccakGkr.lean')]})
        with open('/tmp/compstark-bench.lock', 'w') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            for fixture in ['active', 'heavy']:
                for phase in PHASES:
                    control, ack = scratch / 'control', scratch / 'ack'
                    for fifo in [control, ack]:
                        fifo.unlink(missing_ok=True)
                        os.mkfifo(fifo)
                    counts = scratch / 'counts.csv'
                    command = ['perf', 'stat', '--delay=-1', f'--control=fifo:{control},{ack}',
                               '-x,', '-o', str(counts), '-e', 'instructions:u,cycles:u', '--',
                               'taskset', '-c', '5', str(executable), fixture,
                               phase, str(control), str(ack)]
                    before = Path('/proc/loadavg').read_text().split()[:3]
                    result = subprocess.run(command, text=True, capture_output=True, timeout=1800,
                                            env=dict(os.environ, LEAN_NUM_THREADS='1'))
                    if result.returncode:
                        raise SystemExit(result.stdout + result.stderr)
                    events = {}
                    for line in counts.read_text().splitlines():
                        fields = line.split(',')
                        if len(fields) >= 5 and fields[2] in ['instructions:u', 'cycles:u']:
                            if not fields[0].strip().isdigit() or float(fields[4]) < 99.99:
                                raise SystemExit(f'Unavailable or multiplexed counter: {line}')
                            events[fields[2]] = int(fields[0])
                    if len(events) != 2:
                        raise SystemExit(f'Missing counters: {counts.read_text()}')
                    match = re.search(r'phase_ns=(\d+)', result.stdout)
                    if not match or 'match Rust' not in result.stdout:
                        raise SystemExit(f'Missing phase time or conformance: {result.stdout}')
                    record = dict(fixture=fixture, phase=phase, counters=events,
                                  phase_ns=int(match[1]), load_before=before,
                                  load_after=Path('/proc/loadavg').read_text().split()[:3],
                                  output=result.stdout.strip())
                    records.append(record)
                    output.write_text(json.dumps(dict(metadata=metadata, runs=records), indent=2) + '\n')
                    print(json.dumps(record), flush=True)


if __name__ == '__main__':
    main()
