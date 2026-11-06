#!/usr/bin/env python3
"""Measure the complete Keccak reduction with exact fixtures and synchronized counters."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import fcntl
import hashlib
import platform
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def main():
    os.chdir(ROOT)
    binary = Path('.lake/gkr-reference').resolve()
    if not binary.exists():
        raise SystemExit('Run tests/rust/generate-gkr.py against the pinned Rust checkout first')
    subprocess.run(['systemd-run', '--user', '--scope', '-p', 'MemoryMax=12G', '--',
                    'lake', 'build', 'keccakGkrTests'], check=True)
    metadata = dict(
        platform=platform.platform(),
        cpu=subprocess.check_output(['lscpu'], text=True),
        lean=subprocess.check_output(['systemd-run', '--user', '--scope', '-p', 'MemoryMax=12G',
            '--', 'lean', '--version'], text=True).strip(),
        rust=subprocess.check_output(['rustc', '--version'], text=True).strip(),
        head=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
        source_sha256={str(p): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(Path('LeanVmSecurity/Prover/Keccak').glob('*.lean'))},
        binary_sha256={str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in
            [Path('.lake/build/bin/keccakGkrTests'), binary]},
        fixture_manifest=json.loads(Path('tests/fixtures/gkr/manifest.json').read_text()),
        affinity_cpu=5, setup='Witness construction and output claims excluded; all reduction stages included',
        diagnostic='Loaded host; no release baseline ratchet')
    records = []
    with open('/tmp/compstark-bench.lock', 'w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        with tempfile.TemporaryDirectory(prefix='gkr-perf-', dir='.lake') as scratch:
            scratch = Path(scratch).resolve()
            for repetition in range(4):
                for name in ['active', 'heavy']:
                    for engine, threads in [('lean', 1), ('rust', 1), ('rust', 16)]:
                        control, ack = scratch / 'control', scratch / 'ack'
                        for fifo in [control, ack]:
                            fifo.unlink(missing_ok=True)
                            os.mkfifo(fifo)
                        fixture = ROOT / 'tests/fixtures/gkr' / name
                        workload = ([str(binary), str(scratch / name), str(fixture / 'committed.bin')]
                                    if engine == 'rust' else ['.lake/build/bin/keccakGkrTests', name, 'total'])
                        workload += [str(control), str(ack)]
                        counts = scratch / 'counts.csv'
                        rss = scratch / 'rss.txt'
                        command = ['/usr/bin/time', '-f', '%M', '-o', str(rss), 'perf', 'stat', '--delay=-1', f'--control=fifo:{control},{ack}',
                                   '-x,', '-o', str(counts), '-e', 'instructions:u,cycles:u', '--']
                        if threads == 1:
                            command += ['taskset', '-c', '5']
                        command += workload
                        before = Path('/proc/loadavg').read_text().split()[:3]
                        start = time.monotonic_ns()
                        result = subprocess.run(command, text=True, capture_output=True, timeout=900,
                            env=dict(os.environ, LEANVM_NUM_THREADS=str(threads), LEAN_NUM_THREADS=str(threads)))
                        elapsed = time.monotonic_ns() - start
                        if result.returncode:
                            raise SystemExit(result.stdout + result.stderr)
                        if engine == 'rust':
                            for expected in fixture.glob('*.bin'):
                                if expected.name == 'committed.bin':
                                    continue
                                actual = scratch / name / expected.name
                                if actual.read_bytes() != expected.read_bytes():
                                    raise SystemExit(f'Rust byte mismatch: {actual}')
                        events = {}
                        for line in counts.read_text().splitlines():
                            fields = line.split(',')
                            if len(fields) >= 5 and fields[2] in ['instructions:u', 'cycles:u']:
                                if not fields[0].strip().isdigit() or float(fields[4]) < 99.99:
                                    raise SystemExit(f'Unavailable or multiplexed counter: {line}')
                                events[fields[2]] = int(fields[0])
                        if len(events) != 2:
                            raise SystemExit(f'Missing counters: {counts.read_text()}')
                        record = dict(engine=engine, threads=threads, fixture=name, repetition=repetition,
                            warmup=repetition == 0, elapsed_ns=elapsed, load_before=before,
                            load_after=Path('/proc/loadavg').read_text().split()[:3],
                            peak_rss_kib=int(rss.read_text().strip()), counters=events, output=result.stdout.strip())
                        records.append(record)
                        Path('.lake/gkr-benchmark.json').write_text(json.dumps(dict(metadata=metadata, runs=records), indent=2) + '\n')
                        print(json.dumps(record), flush=True)


if __name__ == '__main__':
    main()
