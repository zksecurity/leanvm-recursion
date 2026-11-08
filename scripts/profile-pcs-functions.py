#!/usr/bin/env python3
"""Count production Basis/lane functions while checking both complete Rust proofs."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN_PREFIX = 'lp_LeanVmSecurity_LeanVmSecurity_Prover_PcsNative_'
LEAN_FUNCTIONS = [LEAN_PREFIX + name for name in [
    'prepareOpeningBasisTensor', 'combineOpeningBasisTensor', 'pointBasisWindow', 'openingBasisCellsPrepared',
    'factoredLaneRoundsShared', 'basisLaneChallenges', 'materializeWordLanes', 'materializeLanesShared', 'foldMatrix', 'round']]
LEAN_FUNCTIONS += ['lp_CompStark_CompStark_Pcs_' + name for name in [
    'projectTensorPointWindow', 'tensorWindowMatrixPacked', 'liftTensorPointBinaryScatter', 'dotMixedPlan']]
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


def main():
    if len(sys.argv) != 3:
        raise SystemExit('Usage: scripts/profile-pcs-functions.py OUTPUT.json VALGRIND_BIN_DIRECTORY')
    output, bindir = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    os.chdir(ROOT)
    binaries = {'lean': ROOT / '.lake/build/bin/proverStages', 'rust': ROOT / '.lake/prover-reference'}
    report = {'head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
        'rust_revision': '9d8bce818aa7c7e18e67026e522a9b1539d0a57d',
        'compstark_source_commit': subprocess.check_output(
            ['git', '-C', str(ROOT / '.lake/packages/CompStark'), 'rev-parse', 'HEAD'], text=True).strip(),
        'comppoly_source_commit': subprocess.check_output(
            ['git', '-C', str(ROOT / '.lake/packages/CompPoly'), 'rev-parse', 'HEAD'], text=True).strip(),
        'scope': 'SET plus Fibonacci, one worker; inclusive Callgrind Ir, Lean duplicate conformance replay divided by two',
        'binaries': {k: hashlib.sha256(p.read_bytes()).hexdigest() for k, p in binaries.items()},
        'functions': {}, 'symbols': {}, 'outputs': {}}
    with tempfile.TemporaryDirectory(prefix='pcs-functions-', dir=ROOT / '.lake') as directory:
        scratch = Path(directory)
        for engine, binary in binaries.items():
            profile = scratch / (engine + '.callgrind')
            command = ['systemd-run', '--user', '--scope', '-p', 'MemoryMax=12G', '--',
                str(bindir / 'valgrind'), '--tool=callgrind', f'--callgrind-out-file={profile}']
            if engine == 'lean':
                command += ['--collect-atstart=no', f'--toggle-collect={LEAN_PREFIX}prepareOpeningBasisTensor',
                    f'--toggle-collect={LEAN_PREFIX}factoredLaneRoundsShared']
            command += [str(binary)]
            if engine == 'rust':
                command += [str(scratch / 'rust')]
            result = subprocess.run(command, text=True, capture_output=True, check=True,
                env=dict(os.environ, LEAN_NUM_THREADS='1', LEANVM_NUM_THREADS='1'))
            if engine == 'lean':
                assert result.stdout.count('complete proof bytes identical to Rust') == 2
                assert result.stdout.count('native proof accepted by certified byte verifier') == 2
            else:
                for expected in Path('tests/fixtures/prover').rglob('*.bin'):
                    assert expected.read_bytes() == (scratch / 'rust' / expected.relative_to('tests/fixtures/prover')).read_bytes()
                assert result.stdout.count('complete Rust proof accepted') == 2
            profiles = [profile] + sorted(scratch.glob(profile.name + '.[0-9]*'))
            functions = annotate(bindir / 'callgrind_annotate', profiles)
            names = LEAN_FUNCTIONS if engine == 'lean' else RUST_FUNCTIONS
            symbols = {}
            for name in names:
                candidates = [name + '___redArg', name] if engine == 'lean' else [name]
                symbol = next((candidate for candidate in candidates if candidate in functions), None)
                if symbol is None:
                    raise RuntimeError(f'Measured function is absent from Callgrind: {name}')
                symbols[name] = symbol
            report['symbols'][engine] = symbols
            report['functions'][engine] = {name: functions[symbol] / (2 if engine == 'lean' else 1)
                for name, symbol in symbols.items()}
            report['outputs'][engine] = result.stdout
            output.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
