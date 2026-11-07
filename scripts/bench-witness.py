#!/usr/bin/env python3
"""Build and measure native witness phases with byte checks and the shared benchmark lock."""
import fcntl
import json
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def main():
    os.chdir(ROOT)
    if not Path('.lake/witness-reference').exists():
        raise SystemExit('Run tests/rust/generate-witness.py against the pinned checkout first')
    subprocess.run(['lake', 'build', 'witnessBench'], check=True)
    subprocess.run(['.lake/witness-reference', '.lake/witness-workloads', 'fibonacci-50000'], check=True,
                   env=dict(os.environ, LEANVM_NUM_THREADS='1'))
    sources = sorted([*Path('LeanVmSecurity').rglob('*.lean'),
        Path('tests/LeanVmSecurityTests/Witness.lean'), Path('bench/Witness.lean'),
        Path('lakefile.lean'), Path('lake-manifest.json'), Path('scripts/bench-witness.py')])
    digest = hashlib.sha256()
    for source in sources:
        digest.update(str(source).encode() + b'\0' + source.read_bytes() + b'\0')
    source_sha256 = digest.hexdigest()
    records = []
    with open('/tmp/compstark-bench.lock', 'w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        with tempfile.TemporaryDirectory(prefix='witness-perf-', dir='.lake') as scratch:
            scratch = Path(scratch).resolve()
            for repetition in range(4):
                for name in ['fibonacci', 'fibonacci-50000']:
                    for phase in ['execute', 'build']:
                        for engine, threads in [('lean-native', 1), ('rust', 1), ('rust', 16)]:
                            control, acknowledgment = scratch / 'control', scratch / 'ack'
                            for fifo in [control, acknowledgment]:
                                fifo.unlink(missing_ok=True)
                                os.mkfifo(fifo)
                            if engine == 'rust':
                                workload = ['.lake/witness-reference', str(scratch / 'dumps'), name, phase]
                            else:
                                workload = ['lake', 'exe', 'witnessBench', name, phase]
                            workload += [str(control), str(acknowledgment)]
                            counts = scratch / 'counts.csv'
                            command = ['perf', 'stat', '--delay=-1',
                                f'--control=fifo:{control},{acknowledgment}', '-x,', '-o', str(counts),
                                '-e', 'instructions:u,cycles:u', '--']
                            if threads == 1:
                                command += ['taskset', '-c', '5']
                            command += workload
                            before = Path('/proc/loadavg').read_text().split()[:3]
                            start = time.monotonic_ns()
                            result = subprocess.run(command, text=True, capture_output=True,
                                env=dict(os.environ, LEANVM_NUM_THREADS=str(threads), LEAN_NUM_THREADS=str(threads)), timeout=900)
                            elapsed = time.monotonic_ns() - start
                            if result.returncode:
                                raise SystemExit(result.stdout + result.stderr)
                            if engine == 'rust':
                                reference = Path('.lake/witness-workloads') if name == 'fibonacci-50000' else Path('tests/fixtures/witness')
                                for expected_file in sorted((reference / name).glob('*.bin')):
                                    actual_file = scratch / 'dumps' / name / expected_file.name
                                    if actual_file.read_bytes() != expected_file.read_bytes():
                                        raise SystemExit(f'Rust byte mismatch: {actual_file}')
                                manifest = json.loads(Path('tests/fixtures/witness/manifest.json').read_text())
                                for relative, expected in manifest['files'].items():
                                    if relative.startswith(name + '/'):
                                        actual = hashlib.sha256((scratch / 'dumps' / relative).read_bytes()).hexdigest()
                                        if actual != expected['sha256']:
                                            raise SystemExit(f'Rust byte mismatch: {relative}')
                            events = {}
                            for line in counts.read_text().splitlines():
                                if line.startswith('#') or not line.strip():
                                    continue
                                fields = line.split(',')
                                if len(fields) >= 5 and fields[2] in ['instructions:u', 'cycles:u']:
                                    if not fields[0].strip().isdigit() or float(fields[4]) < 99.99:
                                        raise SystemExit(f'Unavailable or multiplexed counter: {line}')
                                    events[fields[2]] = int(fields[0])
                            if len(events) != 2:
                                raise SystemExit(f'Missing counters: {counts.read_text()}')
                            record = dict(source_sha256=source_sha256,
                                engine=engine, threads=threads, fixture=name, phase=phase,
                                repetition=repetition, warmup=repetition == 0, elapsed_ns=elapsed,
                                load_before=before, load_after=Path('/proc/loadavg').read_text().split()[:3],
                                counters=events, output=result.stdout.strip())
                            records.append(record)
                            Path('.lake/witness-benchmark.json').write_text(json.dumps(records, indent=2) + '\n')
                            print(json.dumps(record), flush=True)


if __name__ == '__main__':
    main()
