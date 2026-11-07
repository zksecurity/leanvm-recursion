#!/usr/bin/env python3
"""Measure the marked native setup components with the shared benchmark lock."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def main():
    os.chdir(ROOT)
    subprocess.run(['lake', 'build', 'witnessBench'], check=True)
    digest = hashlib.sha256()
    for source in sorted([*Path('LeanVmSecurity').rglob('*.lean'), Path('bench/Witness.lean'),
                          Path('lakefile.lean'), Path('lake-manifest.json')]):
        digest.update(str(source).encode() + b'\0' + source.read_bytes() + b'\0')
    records = []
    with open('/tmp/compstark-bench.lock', 'w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        with tempfile.TemporaryDirectory(prefix='witness-setup-', dir='.lake') as scratch:
            scratch = Path(scratch).resolve()
            for repetition in range(4):
                for phase in ['book', 'decode', 'memory', 'loop']:
                    control, ack = scratch / 'control', scratch / 'ack'
                    for fifo in [control, ack]:
                        fifo.unlink(missing_ok=True)
                        os.mkfifo(fifo)
                    counts = scratch / 'counts.csv'
                    before = Path('/proc/loadavg').read_text().split()[:3]
                    start = time.monotonic_ns()
                    result = subprocess.run(['perf', 'stat', '--delay=-1',
                        f'--control=fifo:{control},{ack}', '-x,', '-o', str(counts),
                        '-e', 'instructions:u,cycles:u', '--', 'taskset', '-c', '5',
                        'lake', 'exe', 'witnessBench', 'fibonacci', phase, str(control), str(ack)],
                        text=True, capture_output=True, check=True, timeout=900,
                        env=dict(os.environ, LEAN_NUM_THREADS='1'))
                    events = {}
                    for line in counts.read_text().splitlines():
                        if not line.strip() or line.startswith('#'):
                            continue
                        fields = line.split(',')
                        if len(fields) >= 5 and fields[2] in ['instructions:u', 'cycles:u']:
                            if not fields[0].strip().isdigit() or float(fields[4]) < 99.99:
                                raise SystemExit(f'Unavailable or multiplexed counter: {line}')
                            events[fields[2]] = int(fields[0])
                    if len(events) != 2:
                        raise SystemExit(f'Missing counters: {counts.read_text()}')
                    record = dict(source_sha256=digest.hexdigest(), phase=phase,
                        repetition=repetition, warmup=repetition == 0,
                        elapsed_ns=time.monotonic_ns() - start, load_before=before,
                        load_after=Path('/proc/loadavg').read_text().split()[:3],
                        counters=events, output=result.stdout.strip())
                    records.append(record)
                    Path('.lake/witness-setup-benchmark.json').write_text(json.dumps(records, indent=2) + '\n')
                    print(json.dumps(record), flush=True)


if __name__ == '__main__':
    main()
