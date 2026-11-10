#!/usr/bin/env python3
"""Count production Basis/lane functions while checking both complete Rust proofs."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import hashlib
import json
import os
from pathlib import Path
import re
import select
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN_PREFIX = 'lp_LeanVmSecurity_LeanVmSecurity_Prover_PcsNative_'
LEAN_FUNCTIONS = [LEAN_PREFIX + name for name in [
    'prepareOpeningBasisTensor', 'combineOpeningBasisTensor', 'pointBasisWindow', 'openingBasisCellsPrepared',
    'factoredLaneRoundsShared', 'basisLaneChallenges', 'finishOpeningTensor', 'foldMatrixMachine', 'roundMachine']]
LEAN_FUNCTIONS += ['lp_CompStark_CompStark_Pcs_' + name for name in [
    'projectTensorFactoredRing', 'tensorWindowMatrixScalar', 'prepareTensorLift']]
RUST_FUNCTIONS = ['<pcs::stack_open::basis::Terms>::project::{closure#0}',
    '<primitives::bit_fold::BitFold>::new', 'pcs::stack_open::basis::extend_table',
    'pcs::whir::fold_blocks', 'pcs::whir::round_msg_blocks',
    'pcs::whir::fold_all_lanes::<<pcs::stack_open::basis::Terms>::blocks::{closure#2}>::{closure#0}::{closure#0}']


def annotate(annotator, profiles):
    """Sum inclusive function counts across Callgrind dump parts and caller contexts."""
    functions = {}
    for profile in profiles:
        result = subprocess.check_output([str(annotator), '--inclusive=yes', '--show-percs=no',
            '--threshold=100', str(profile)], text=True)
        for line in result.splitlines():
            match = re.match(r'\s*([\d,]+)\s+\?\?\?:(.*?) \[', line)
            if match:
                name = re.sub(r"'\d+$", '', match[2])
                functions[name] = functions.get(name, 0) + int(match[1].replace(',', ''))
    return functions


def production_profile(bindir, binary, engine, scratch):
    """Instrument the marked production phases after native module initialization."""
    outputs, profiles = [], []
    for fixture in ['set', 'fibonacci']:
        directory = scratch / (engine + '-' + fixture)
        directory.mkdir()
        control, ack = directory / 'control', directory / 'ack'
        os.mkfifo(control)
        os.mkfifo(ack)
        ctl = os.open(control, os.O_RDWR | os.O_NONBLOCK)
        acknowledgment = os.open(ack, os.O_RDWR)
        profile = directory / 'callgrind'
        command = ['systemd-run', '--user', '--scope', '-p', 'MemoryMax=12G', '--',
            str(bindir / 'valgrind'), '--tool=callgrind', '--instr-atstart=no',
            f'--callgrind-out-file={profile}', str(binary)]
        if engine == 'rust':
            command += [str(directory / 'rust')]
        command += [fixture, 'all', str(control), str(ack)]
        with (directory / 'stdout').open('w+') as stdout, (directory / 'stderr').open('w+') as stderr:
            child = subprocess.Popen(command, stdout=stdout, stderr=stderr,
                env=dict(os.environ, LEAN_NUM_THREADS='1', LEANVM_NUM_THREADS='1'))
            pending = ''
            try:
                while child.poll() is None:
                    ready, _, _ = select.select([ctl], [], [], 0.2)
                    if not ready:
                        continue
                    pending += os.read(ctl, 4096).decode()
                    while '\n' in pending:
                        message, pending = pending.split('\n', 1)
                        action, phase = message.split(' ', 1)
                        if phase in ['basis', 'lanes']:
                            controller = [str(bindir / 'callgrind_control')]
                            if action == 'end':
                                subprocess.run([*controller, '-d', str(child.pid)], check=True,
                                    stdout=subprocess.DEVNULL, stderr=stderr)
                            subprocess.run([*controller, '-i', 'on' if action == 'begin' else 'off', str(child.pid)],
                                check=True, stdout=subprocess.DEVNULL, stderr=stderr)
                        os.write(acknowledgment, b'ack\n')
                stdout.seek(0)
                output = stdout.read()
                stderr.seek(0)
                if child.returncode:
                    raise RuntimeError(f'{engine} failed: {output}\n{stderr.read()}')
                if engine == 'lean':
                    assert output.count('complete proof bytes identical to Rust') == 1
                    assert output.count('native proof accepted by certified byte verifier') == 1
                else:
                    for expected in Path('tests/fixtures/prover', fixture).glob('*.bin'):
                        assert expected.read_bytes() == (directory / 'rust' / fixture / expected.name).read_bytes()
                    assert output.count('complete Rust proof accepted') == 1
                outputs.append(output)
                profiles += [profile] + sorted(directory.glob('callgrind.[0-9]*'))
            finally:
                os.close(ctl)
                os.close(acknowledgment)
                if child.poll() is None:
                    child.terminate()
                    child.wait()
    return annotate(bindir / 'callgrind_annotate', profiles), ''.join(outputs)


def main():
    if len(sys.argv) != 3:
        raise SystemExit('Usage: scripts/profile-pcs-functions.py OUTPUT.json VALGRIND_BIN_DIRECTORY')
    output, bindir = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    os.chdir(ROOT)
    binaries = {'lean': ROOT / '.lake/build/bin/proverStages', 'rust': ROOT / '.lake/prover-reference'}
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    shared_entry = next(p for p in manifest['packages'] if p['name'] == 'CompStark')
    shared = ROOT / shared_entry['dir'] if shared_entry['type'] == 'path' else ROOT / '.lake/packages/CompStark'
    report = {'head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
        'rust_revision': '9d8bce818aa7c7e18e67026e522a9b1539d0a57d',
        'compstark_source_commit': subprocess.check_output(
            ['git', '-C', str(shared), 'rev-parse', 'HEAD'], text=True).strip(),
        'comppoly_source_commit': subprocess.check_output(
            ['git', '-C', str(ROOT / '.lake/packages/CompPoly'), 'rev-parse', 'HEAD'], text=True).strip(),
        'scope': 'SET plus Fibonacci, one worker; inclusive Callgrind Ir over marked production Basis and lane intervals; initialization and differential replay excluded',
        'shared_sources': {str(p.relative_to(shared)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted((shared / 'CompStark/Pcs').glob('*.lean'))},
        'binaries': {k: hashlib.sha256(p.read_bytes()).hexdigest() for k, p in binaries.items()},
        'functions': {}, 'symbols': {}, 'outputs': {}, 'hot_functions': {},
        'diagnostics': 'Hot lists omit inclusive counts above 10^12 caused by Callgrind instrumentation-boundary counter wraparound in runtime handlers.',
        'sources': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted((ROOT / 'LeanVmSecurity/Prover').glob('PcsBasis*.lean'))}}
    with tempfile.TemporaryDirectory(prefix='pcs-functions-', dir=ROOT / '.lake') as directory:
        scratch = Path(directory)
        for engine, binary in binaries.items():
            functions, output_text = production_profile(bindir, binary, engine, scratch)
            report['hot_functions'][engine] = dict(sorted(((k, v) for k, v in functions.items() if v < 10**12), key=lambda kv: kv[1], reverse=True)[:120])
            names = LEAN_FUNCTIONS if engine == 'lean' else RUST_FUNCTIONS
            symbols = {}
            for name in names:
                candidates = [name + '___redArg', name] if engine == 'lean' else [name]
                symbol = next((candidate for candidate in candidates if candidate in functions), None)
                if symbol is None:
                    raise RuntimeError(f'Measured function is absent from Callgrind: {name}')
                symbols[name] = symbol
            report['symbols'][engine] = symbols
            report['functions'][engine] = {name: functions[symbol]
                for name, symbol in symbols.items()}
            report['outputs'][engine] = output_text
            output.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
