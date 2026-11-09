#!/usr/bin/env python3
"""Count ranked PCS functions in four complete, byte-checked production proofs."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('round_functions', ROOT / 'scripts/profile-round-functions.py')
profiler = importlib.util.module_from_spec(spec)
spec.loader.exec_module(profiler)
PATTERNS = [
    r'CompStark_Pcs_(CompactRows_create|occupiedWindowsCached|stripRunPlanned|tiledInduceSparse|prepareStripLayer|splitDotRowsPacked|materializeTensorPairs|prepareTensorLift|foldMessageNative|foldMessageSurvivors|roundCoefficientsDirect|windowScatter|windowRunCached|windowStripInput|materializeStripsDirect|collapseRows|collapseRowsNative|tensorWindowMatrixScalar|projectTensorFactoredRing)(___redArg)?$',
    r'Prover_Bus_(proveGkr|roundTailWordLoopDirect___redArg|ScalarBuffer_foldChildrenFour|PackedColumns_endpointRoundWordLoop)$',
    r'Prover_PcsNative_(induceSparse|induceDensePacked|finishOpeningTensor|factoredLaneRoundsShared|foldRoundNative|roundMachine|foldMatrixMachine|basisLaneChallenges|prepareOpeningBasisTensor|combineOpeningBasisTensor)(___redArg)?$',
]


def main():
    """Retain counters and source provenance; discard raw debugger output on success."""
    if len(sys.argv) != 2:
        raise SystemExit('Usage: scripts/profile-pcs-structure.py OUTPUT.json')
    os.chdir(ROOT)
    shared = ROOT / '.lake/packages/CompStark'
    sources = [ROOT / 'LeanVmSecurity/Commit/WordRead.lean', *sorted((shared / 'CompStark/Pcs').glob('*.lean')),
               *sorted((ROOT / 'LeanVmSecurity/Prover').glob('Pcs*.lean')),
               *sorted((ROOT / 'LeanVmSecurity/Prover/Bus').glob('*.lean')),
               ROOT / 'lakefile.lean', ROOT / 'lake-manifest.json']
    hashes = lambda: {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    before = hashes()
    scope = ['systemd-run', '--user', '--scope', '-p', 'MemoryMax=12G', '--']
    subprocess.run([*scope, 'lake', 'build', 'proverStages'], check=True)
    binary = ROOT / '.lake/build/bin/proverStages'
    selected = profiler.symbols(binary, PATTERNS)
    with tempfile.TemporaryDirectory(prefix='structure-functions-', dir=ROOT / '.lake') as directory:
        scratch = Path(directory)
        config, measured = scratch / 'config.json', scratch / 'counts.json'
        config.write_text(json.dumps(dict(symbols=selected, output=str(measured))))
        run = subprocess.run([*scope, 'gdb', '--batch', '-x', str(ROOT / 'scripts/round-functions-gdb.py'),
                              '--args', str(binary)], text=True, capture_output=True,
                             env=dict(os.environ, LEAN_NUM_THREADS='1', LEANVM_NUM_THREADS='1', ROUNDS_GDB_CONFIG=str(config)))
        if run.returncode or 'exited normally' not in run.stdout:
            raise SystemExit(run.stdout + run.stderr)
        for fixture in ['set', 'fibonacci']:
            for message in ['native proof accepted by certified byte verifier', 'complete proof bytes identical to Rust']:
                assert f'{fixture}: {message}' in run.stdout, run.stdout
        counts = json.loads(measured.read_text())
        assert not counts['errors'], counts
        assert before == hashes(), 'Sources changed during the build/profile capture'
        report = dict(head=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
                      method='Inclusive instructions:u at GDB entry/return, one worker. Raw counts cover four proofs; divide by two for a SET/Fibonacci pair. Inclusive rows overlap.',
                      binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
                      sources=before,
                      runs=dict(lean=counts), stdout=run.stdout)
        Path(sys.argv[1]).write_text(json.dumps(report, indent=2) + '\n')
        for name, row in counts['results'].items():
            print(f"{name}: {row['instructions']/2e6:.3f} M, {row['calls']} calls")


if __name__ == '__main__':
    main()
