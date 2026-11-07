#!/usr/bin/env python3
"""Measure actual native bus/GKR/table spans with synchronized hardware counters and byte checks."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def main():
    output, = sys.argv[1:]
    os.chdir(ROOT)
    for name in ['bus-reference', 'witness-reference']:
        if not Path(f'.lake/{name}').exists():
            raise SystemExit('Build the pinned Rust bus and witness reference harnesses first')
    subprocess.run(['systemd-run', '--user', '--scope', '-p', 'MemoryMax=12G', '--',
        'lake', 'build', 'busTests', 'busBench'], check=True)
    subprocess.run(['.lake/witness-reference', '.lake/witness-workloads', 'fibonacci-50000'], check=True,
        env=dict(os.environ, LEANVM_NUM_THREADS='1'))
    subprocess.run(['.lake/bus-reference', '.lake/bus-workloads', 'fibonacci-50000'], check=True,
        env=dict(os.environ, LEANVM_NUM_THREADS='1'))
    subprocess.run(['.lake/build/bin/busTests', 'set', 'fibonacci', 'fibonacci-50000'], check=True)
    sources = sorted([*(p for p in Path('LeanVmSecurity/Prover/Bus').rglob('*.lean') if p.name not in ['Honest.lean', 'Tree.lean', 'GroupedRefinement.lean', 'InputRefinement.lean', 'EndpointRefinement.lean', 'DescentRefinement.lean', 'TableRefinement.lean', 'MessageRefinement.lean', 'LayerMessageRefinement.lean', 'TableMessageRefinement.lean', 'TableAggregateRefinement.lean']),
        Path('bench/Bus.lean'), Path('tests/LeanVmSecurityTests/ProverBus.lean'),
        Path('LeanVmSecurity/Arithmetization/Tables/Deref.lean'), Path('lake-manifest.json'), Path('lakefile.lean')])
    digest = hashlib.sha256()
    for source in sources:
        digest.update(str(source).encode() + b'\0' + source.read_bytes() + b'\0')
    records = []
    with open('/tmp/compstark-bench.lock', 'w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        with tempfile.TemporaryDirectory(prefix='bus-perf-', dir='.lake') as temporary:
            scratch = Path(temporary).resolve()
            for repetition in range(3):
                for name in ['fibonacci', 'fibonacci-50000']:
                    for phase in ['bus', 'gkr', 'constraints']:
                        for engine, threads in [('lean', 1), ('rust', 1)]:
                            ctl, ack = scratch / 'control', scratch / 'ack'
                            for fifo in [ctl, ack]:
                                fifo.unlink(missing_ok=True)
                                os.mkfifo(fifo)
                            workload = (['.lake/bus-reference', str(scratch / 'dumps'), name, phase]
                                if engine == 'rust' else ['.lake/build/bin/busBench', name, phase])
                            workload += [str(ctl), str(ack)]
                            counts = scratch / 'counts.csv'
                            command = ['perf', 'stat', '--delay=-1', f'--control=fifo:{ctl},{ack}',
                                '-x,', '-o', str(counts), '-e', 'instructions:u,cycles:u', '--']
                            if threads == 1:
                                command += ['taskset', '-c', '5']
                            command += ['/usr/bin/time', '-f', 'peak_rss_kib=%M'] + workload
                            before = Path('/proc/loadavg').read_text().split()[:3]
                            start = time.monotonic_ns()
                            result = subprocess.run(command, text=True, capture_output=True, timeout=900,
                                env=dict(os.environ, LEANVM_NUM_THREADS=str(threads), LEAN_NUM_THREADS=str(threads)))
                            elapsed = time.monotonic_ns() - start
                            if result.returncode:
                                raise SystemExit(result.stdout + result.stderr)
                            if engine == 'rust':
                                directory = Path('.lake/bus-workloads') if name == 'fibonacci-50000' else Path('tests/fixtures/bus')
                                for expected in (directory / name).glob('*.bin'):
                                    actual = scratch / 'dumps' / name / expected.name
                                    if actual.read_bytes() != expected.read_bytes():
                                        raise SystemExit(f'Rust byte mismatch: {actual}')
                            events = {}
                            for line in counts.read_text().splitlines():
                                fields = line.split(',')
                                if len(fields) >= 5 and fields[2] in ['instructions:u', 'cycles:u']:
                                    if not fields[0].strip().isdigit() or float(fields[4]) < 99.99:
                                        raise SystemExit(f'Unavailable or multiplexed counter: {line}')
                                    events[fields[2]] = int(fields[0])
                            if set(events) != {'instructions:u', 'cycles:u'}:
                                raise SystemExit('Missing phase counters')
                            entry = dict(repetition=repetition, fixture=name, phase=phase, engine=engine,
                                threads=threads, counters=events, process_ns=elapsed, stdout=result.stdout,
                                stderr=result.stderr, load_before=before,
                                load_after=Path('/proc/loadavg').read_text().split()[:3])
                            records.append(entry)
                            print(f'{repetition} {name} {phase} {engine}/{threads}: {events}', flush=True)
    report = dict(source_sha256=digest.hexdigest(), runtime_sources=[str(p) for p in sources], rust_revision='9d8bce818aa7c7e18e67026e522a9b1539d0a57d',
        cpu=Path('/proc/cpuinfo').read_text().split('model name')[1].split('\n')[0].strip(' :\t'),
        rustc=subprocess.check_output(['rustc', '--version'], text=True).strip(),
        lean_toolchain=Path('lean-toolchain').read_text().strip(),
        affinity='CPU 5; one worker for both engines',
        setup='bytecode decode, execution, logical rows, statement seed and commitment prefix excluded',
        correctness='native complete transcript bytes; Rust all exported binary buffers', records=records)
    Path(output).write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
