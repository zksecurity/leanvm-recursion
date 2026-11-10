#!/usr/bin/env python3
"""Compare complete checked proofs at every production phase boundary."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import hashlib
import json
import os
from pathlib import Path
import runpy
import select
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
GATE = runpy.run_path(str(ROOT / 'scripts/perf-gate'))


def measure(binary, engine, fixture):
    """Count one complete proof, retaining nested phases once at their outer boundary."""
    with tempfile.TemporaryDirectory(prefix='pcs-comparison-', dir=ROOT / '.lake') as directory:
        scratch = Path(directory)
        control, ack = scratch / 'control', scratch / 'ack'
        os.mkfifo(control)
        os.mkfifo(ack)
        go_r, go_w = os.pipe()
        log = (scratch / 'output').open('wb')
        pid = os.fork()
        if pid == 0:
            os.close(go_w)
            os.read(go_r, 1)
            os.dup2(log.fileno(), 1)
            os.dup2(log.fileno(), 2)
            os.sched_setaffinity(0, {5})
            args = [str(binary)]
            if engine == 'rust':
                args += [str(scratch / 'rust')]
            args += [fixture, 'all', str(control), str(ack)]
            os.execve(binary, args, dict(os.environ, LEAN_NUM_THREADS='1', LEANVM_NUM_THREADS='1'))
        os.close(go_r)
        log.close()
        descriptors, status = [], None
        try:
            instructions = GATE['counter'](pid, GATE['PERF_COUNT_HW_INSTRUCTIONS'])
            descriptors.append(instructions)
            cycles = GATE['counter'](pid, GATE['PERF_COUNT_HW_CPU_CYCLES'])
            descriptors.append(cycles)
            ctl = os.open(control, os.O_RDWR | os.O_NONBLOCK)
            descriptors.append(ctl)
            acknowledgment = os.open(ack, os.O_RDWR)
            descriptors.append(acknowledgment)
            os.write(go_w, b'x')
            os.close(go_w)
            go_w = None
            starts, phases, pending = {}, {}, b''
            load_before = os.getloadavg()
            while status is None:
                ready, _, _ = select.select([ctl], [], [], 0.2)
                if ready:
                    pending += os.read(ctl, 4096)
                    while b'\n' in pending:
                        line, pending = pending.split(b'\n', 1)
                        action, phase = line.decode().split(' ', 1)
                        now = [GATE['read_counter'](instructions), GATE['read_counter'](cycles),
                            time.monotonic_ns()]
                        if action == 'begin':
                            starts.setdefault(phase, []).append(now)
                        else:
                            assert action == 'end' and phase in starts, line
                            prior = starts[phase].pop()
                            if not starts[phase]:
                                del starts[phase]
                                acc = phases.setdefault(phase, [0, 0, 0])
                                for k in range(3):
                                    acc[k] += now[k] - prior[k]
                        os.write(acknowledgment, b'ack\n')
                done, child_status, usage = os.wait4(pid, os.WNOHANG)
                if done:
                    status = child_status
            output = (scratch / 'output').read_text()
            assert os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0, output
            assert not starts, starts
            if engine == 'rust':
                assert output.count('complete Rust proof accepted') == 1, output
                for expected in (ROOT / 'tests/fixtures/prover' / fixture).glob('*.bin'):
                    assert expected.read_bytes() == (scratch / 'rust' / fixture / expected.name).read_bytes(), expected
            else:
                assert output.count('complete proof bytes identical to Rust') == 1, output
                assert output.count('native proof accepted by certified byte verifier') == 1, output
            return dict(phases={p: dict(instructions=v[0], cycles=v[1], boundary_ns=v[2])
                for p, v in phases.items()}, output=output, load_before=load_before,
                load_after=os.getloadavg(), max_rss_kib=usage.ru_maxrss)
        finally:
            if go_w is not None:
                os.close(go_w)
            for descriptor in descriptors:
                os.close(descriptor)
            if status is None:
                os.kill(pid, 15)
                os.waitpid(pid, 0)


def main():
    """Run three alternating before/after/native-Rust comparisons for both fixtures."""
    if len(sys.argv) != 3:
        raise SystemExit('Usage: scripts/profile-pcs-comparison.py OUTPUT.json BEFORE_BINARY')
    os.chdir(ROOT)
    output, before = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    binaries = dict(before=before, after=ROOT / '.lake/build/bin/proverStages', rust=ROOT / '.lake/prover-reference')
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    entry = next(p for p in manifest['packages'] if p['name'] == 'CompStark')
    shared = ROOT / entry['dir'] if entry['type'] == 'path' else ROOT / '.lake/packages/CompStark'
    sources = list((ROOT / 'LeanVmSecurity/Prover').glob('PcsBasis*.lean'))
    report = dict(metadata=dict(affinity_cpu=5, workers=1, repetitions=3,
        head=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
        rust_revision='9d8bce818aa7c7e18e67026e522a9b1539d0a57d',
        method='User instructions at acknowledged nested boundaries of complete checked proofs; each parent includes its children. Loaded-host clocks are diagnostic.',
        manifest=manifest,
        binaries={k: hashlib.sha256(p.read_bytes()).hexdigest() for k, p in binaries.items()},
        sources={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(sources)},
        shared_sources={str(p.relative_to(shared)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted((shared / 'CompStark/Pcs').glob('*.lean'))},
        fixtures=json.loads((ROOT / 'tests/fixtures/prover/manifest.json').read_text())), runs=[])
    for repetition in range(3):
        for fixture in ['set', 'fibonacci']:
            for engine, binary in binaries.items():
                record = measure(binary, engine, fixture)
                record.update(engine=engine, fixture=fixture, repetition=repetition)
                report['runs'].append(record)
                output.write_text(json.dumps(report, indent=2) + '\n')
                print(engine, fixture, repetition,
                    {p: v['instructions'] for p, v in record['phases'].items()}, flush=True)


if __name__ == '__main__':
    main()
