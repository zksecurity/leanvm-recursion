#!/usr/bin/env python3
"""Count native bus kernels on a fixed fixture with exact transcript checks after every replay."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    fixture, output = sys.argv[1:]
    if fixture not in ['fibonacci', 'fibonacci-50000']:
        raise SystemExit('expected fibonacci or fibonacci-50000 and an output JSON path')
    os.chdir(ROOT)
    subprocess.run(['systemd-run', '--user', '--scope', '-p', 'MemoryMax=12G', '--',
        'lake', 'build', 'busProfile'], check=True, stdout=subprocess.DEVNULL)
    sources = sorted([*(p for p in Path('LeanVmSecurity/Prover/Bus').glob('*.lean') if p.name not in ['Honest.lean', 'Tree.lean', 'GroupedRefinement.lean', 'InputRefinement.lean', 'EndpointRefinement.lean', 'DescentRefinement.lean', 'TableRefinement.lean', 'MessageRefinement.lean', 'LayerMessageRefinement.lean', 'TableMessageRefinement.lean', 'TableAggregateRefinement.lean']), Path('bench/BusProfile.lean'),
        Path('lake-manifest.json'), Path('lakefile.lean')])
    digest = hashlib.sha256()
    for source in sources:
        digest.update(str(source).encode() + b'\0' + source.read_bytes() + b'\0')
    phases = ['fingerprint-setup', 'fingerprinting', 'leaf-build',
        *[f'tree-{k}' for k in range(2, 20 if fixture == 'fibonacci-50000' else 18, 2)],
        'tree-binary', 'gkr-equality', 'gkr-pack', 'gkr-messages', 'gkr-prepare', 'gkr-folds',
        'xi-batching', 'table-equality', 'table-pack', 'table-join', 'table-summands', 'table-prepare',
        'table-folds', 'table-opening-prepare', 'table-openings',
        *[f'table-summands-{m}' for m in range(16 if fixture == 'fibonacci-50000' else 10)]]
    report = dict(fixture=fixture, source_sha256=digest.hexdigest(),
        sources=[str(p) for p in sources], threads=1, cpu=5,
        toolchain=Path('lean-toolchain').read_text().strip(),
        method='One replay per kernel; acknowledged FIFO boundaries around eager production-kernel calls; '
            'counts include control-boundary overhead; complete leaves/transcript/challenges checked after counting',
        records=[])
    with open('/tmp/compstark-bench.lock', 'w') as lock:
        print('Waiting for shared benchmark lock', flush=True)
        fcntl.flock(lock, fcntl.LOCK_EX)
        with tempfile.TemporaryDirectory(prefix='bus-profile-', dir='.lake') as tmp:
            temporary = Path(tmp).resolve()
            for phase in phases:
                ctl, ack, counts = [temporary / n for n in ['control', 'ack', 'counts.csv']]
                for fifo in [ctl, ack]:
                    fifo.unlink(missing_ok=True)
                    os.mkfifo(fifo)
                command = ['perf', 'stat', '--delay=-1', f'--control=fifo:{ctl},{ack}', '-x,',
                    '-o', str(counts), '-e', 'instructions:u,cycles:u', '--', 'taskset', '-c', '5',
                    '.lake/build/bin/busProfile', fixture, phase, str(ctl), str(ack)]
                load = Path('/proc/loadavg').read_text().split()[:3]
                run = subprocess.run(command, capture_output=True, text=True, timeout=600,
                    env=dict(os.environ, LEAN_NUM_THREADS='1'))
                if run.returncode:
                    raise SystemExit(run.stdout + run.stderr)
                events = {}
                for line in counts.read_text().splitlines():
                    fields = line.split(',')
                    if len(fields) >= 5 and fields[2] in ['instructions:u', 'cycles:u']:
                        if not fields[0].strip().isdigit() or float(fields[4]) < 99.99:
                            raise SystemExit(f'Unavailable or multiplexed counter: {line}')
                        events[fields[2]] = int(fields[0])
                if set(events) != {'instructions:u', 'cycles:u'}:
                    raise SystemExit('Missing kernel counters')
                result = dict(phase=phase, counters=events, stdout=run.stdout, stderr=run.stderr,
                    load_before=load, load_after=Path('/proc/loadavg').read_text().split()[:3])
                report['records'].append(result)
                Path(output).write_text(json.dumps(report, indent=2) + '\n')
                print(f'{fixture} {phase}: {events} {run.stdout.strip()}', flush=True)


if __name__ == '__main__':
    main()
