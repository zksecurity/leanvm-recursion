#!/usr/bin/env python3
"""Measure the complete native opening and unchanged Rust production tracing spans."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PHASES = ['pcs', 'ring', 'basis', 'lanes', 'commit', 'open', 'induce', 'introduce', 'folds', 'final']


def main():
    os.chdir(ROOT)
    if len(sys.argv) != 2:
        raise SystemExit('Usage: scripts/profile-pcs.py OUTPUT.json')
    output = Path(sys.argv[1])
    subprocess.run(['systemd-run', '--user', '--scope', '-p', 'MemoryMax=12G', '--',
                    'lake', 'build', 'proverStages'], check=True)
    binaries = {'lean': ROOT / '.lake/build/bin/proverStages', 'rust': ROOT / '.lake/prover-reference'}
    report = dict(metadata=dict(cpu=subprocess.check_output(['lscpu'], text=True), affinity_cpu=5,
        head=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
        rust_revision='9d8bce818aa7c7e18e67026e522a9b1539d0a57d',
        binaries={engine: hashlib.sha256(binary.read_bytes()).hexdigest() for engine, binary in binaries.items()},
        fixtures=json.loads(Path('tests/fixtures/prover/manifest.json').read_text()),
        sources={str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in [
            Path('LeanVmSecurity/Prover/PcsNative.lean'), Path('LeanVmSecurity/Prover/PcsBasis.lean'),
            Path('LeanVmSecurity/Prover/PcsBasisOpen.lean'),
            Path('LeanVmSecurity/Prover/PcsNativeInduceSpec.lean'),
            Path('LeanVmSecurity/Prover/PcsNativeDispatch.lean'),
            Path('LeanVmSecurity/Prover/PcsNativeRows.lean'), Path('lake-manifest.json'),
            Path('bench/ProverStages.lean'),
            Path('tests/rust/prover-fixture.rs'), Path('tests/rust/prover-profile.rs')]}), runs=[])
    with tempfile.TemporaryDirectory(prefix='pcs-profile-', dir='.lake') as directory:
        scratch = Path(directory).resolve()
        with open('/tmp/compstark-bench.lock', 'w') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            for repetition in range(3):
                for fixture in ['set', 'fibonacci']:
                    for phase in PHASES:
                        for engine, binary in binaries.items():
                            control, acknowledgment = scratch / 'control', scratch / 'ack'
                            for fifo in [control, acknowledgment]:
                                fifo.unlink(missing_ok=True)
                                os.mkfifo(fifo)
                            counts = scratch / 'counts.csv'
                            args = [fixture, phase, str(control), str(acknowledgment)]
                            if engine == 'rust':
                                args.insert(0, str(scratch / 'rust'))
                            command = ['perf', 'stat', '--delay=-1', f'--control=fifo:{control},{acknowledgment}',
                                '-x,', '-o', str(counts), '-e', 'instructions:u,cycles:u', '--',
                                'taskset', '-c', '5', str(binary), *args]
                            before = Path('/proc/loadavg').read_text().split()[:3]
                            result = subprocess.run(command, text=True, capture_output=True, timeout=1800,
                                env=dict(os.environ, LEAN_NUM_THREADS='1', LEANVM_NUM_THREADS='1'))
                            if result.returncode:
                                raise SystemExit(result.stdout + result.stderr)
                            events = {}
                            for line in counts.read_text().splitlines():
                                fields = line.split(',')
                                if len(fields) >= 5 and fields[2] in ['instructions:u', 'cycles:u']:
                                    if not fields[0].strip().isdigit() or float(fields[4]) < 99.99:
                                        raise SystemExit(f'Unavailable or multiplexed counter: {line}')
                                    events[fields[2]] = int(fields[0])
                            match = re.search(r'phase_ns=(\d+)', result.stdout)
                            if len(events) != 2 or not match:
                                raise SystemExit(f'Missing measurement: {counts.read_text()}\n{result.stdout}')
                            if engine == 'rust':
                                for expected in Path(f'tests/fixtures/prover/{fixture}').glob('*.bin'):
                                    assert expected.read_bytes() == (scratch / 'rust' / fixture / expected.name).read_bytes()
                            elif 'complete proof bytes identical to Rust' not in result.stdout:
                                raise SystemExit(f'Missing complete conformance: {result.stdout}')
                            record = dict(engine=engine, fixture=fixture, phase=phase, repetition=repetition,
                                counters=events, phase_ns=int(match[1]), load_before=before,
                                load_after=Path('/proc/loadavg').read_text().split()[:3], output=result.stdout.strip())
                            report['runs'].append(record)
                            output.write_text(json.dumps(report, indent=2) + '\n')
                            print(f'{fixture} {engine} {phase}: {events["instructions:u"]:,} instructions, {int(match[1])/1e6:.3f} ms', flush=True)


if __name__ == '__main__':
    main()
