#!/usr/bin/env python3
"""Count hot functions in complete checked SET/Fibonacci production drivers."""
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
LEAN = [
    r'CompStark_Pcs_((CompactRows_create|occupiedWindowsCached|stripRunPlanned|tiledInduceSparse|prepareStripLayer)(___redArg)?|splitDotRowsPacked|inductionConstants___redArg|inductionFactors___redArg|roundCoefficientsDirect|foldMessageNative)$',
    r'Prover_Bus_(proveGkr|proveTables___redArg|roundTailWordLoop(?:Direct)?___redArg|ScalarBuffer_foldChildren(?:Four)?)$',
    r'Prover_Keccak_(product(?:Native|Columns)?|packedTable|packedTableShared|packedSharedRowsDirect|expandRowsLoop|renderBlockLoop|blockWordsLoop|packEndpoints|foldPacked|foldArrayShared|positionRows|earlyValues(?:Rows)?|prepareWeightMaps|mixedEmbeddings|weightedPayloadNative|instDecidableUniformLayer)$',
    r'Prover_Keccak_proveLayerM(?:Shared|Uniform)?___at___00LeanVmSecurity_Prover_Keccak_proveM(?:Shared)?___at___00LeanVmSecurity_Prover_Keccak_prove(?:Shared)?_spec__0_spec__0(?:___redArg)?$',
    r'Prover_PcsNative_(fold|foldRoundNative|round|induceDense|induceDensePacked|induceSparse)$',
]
RUST = [
    r'pcs::whir_induce::induce_basis$',
    r'pcs::whir_induce::transpose_forward_ntt_sparse_ext::\{closure#[13]\}$',
    r'<pcs::whir::SumcheckProver>::fold$',
    r'pcs::whir::fold_and_msg_lsb::\{closure#0\}$',
    r'prover_reference::gkr::prove_product_triple$',
    r'prover_reference::constraints::prove$',
    r'keccak_gkr::prover::prove_layer$',
    r'<keccak_gkr::kernels::SkipBlock>::run$',
    r'<keccak_gkr::basis::PolyEval>::new$',
    r'<prover_reference::gkr::QuaternaryLayerState>::(round_message_scalar::\{closure#1\}|fold_and_message_scalar::\{closure#0\})$',
    r'<pcs::ntt::twiddles::AdditiveNttF64>::standard$',
]


def symbols(binary, patterns):
    """Resolve emitted linker symbols against their demangled function names."""
    def table(demangle):
        """Index text-section symbols by their emitted addresses."""
        args = ['nm', *(['-C'] if demangle else []), str(binary)]
        result = {}
        for line in subprocess.check_output(args, text=True).splitlines():
            match = re.fullmatch(r'([0-9a-f]+) [Tt] (.+)', line)
            if match:
                result[match[1]] = match[2]
        return result
    raw, pretty = table(False), table(True)
    selected = []
    for pattern in patterns:
        found = [(address, name) for address, name in pretty.items() if re.search(pattern, name)]
        if not found:
            raise SystemExit(f'Missing emitted function: {pattern}')
        selected.extend(dict(symbol=raw[address], name=name) for address, name in found)
    return selected


def main():
    """Profile unchanged drivers, rejecting incomplete counters and nonconforming proofs."""
    os.chdir(ROOT)
    if len(sys.argv) != 2:
        raise SystemExit('Usage: scripts/profile-round-functions.py OUTPUT.json')
    output = Path(sys.argv[1])
    scope = ['systemd-run', '--user', '--scope', '-p', 'MemoryMax=12G', '--']
    subprocess.run([*scope, 'lake', 'build', 'proverStages'], check=True)
    binaries = {'lean': ROOT / '.lake/build/bin/proverStages', 'rust': ROOT / '.lake/prover-reference'}
    report = dict(
        head=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
        rust_revision='9d8bce818aa7c7e18e67026e522a9b1539d0a57d',
        method='Inclusive Linux perf_event_open instructions:u at GDB entry/return breakpoints; '
               'one worker; raw SET and Fibonacci combined. Lean executes staged and retained '
               'proofs (four proofs); Rust executes two proofs. Divide raw Lean counts by two '
               'for one SET/Fibonacci pair. Inclusive rows overlap. '
               'Caller stacks distinguish production PCS from the extra dense lane regression. '
               'Inlined Rust functions belong to their enclosing emitted symbols.',
        binaries={engine: hashlib.sha256(binary.read_bytes()).hexdigest() for engine, binary in binaries.items()},
        fixtures=json.loads(Path('tests/fixtures/prover/manifest.json').read_text()),
        sources={str(path): hashlib.sha256(path.read_bytes()).hexdigest() for path in [
            *sorted(Path('LeanVmSecurity/Prover/Keccak').glob('*.lean')),
            Path('LeanVmSecurity/Prover/Retained.lean'),
            Path('tests/LeanVmSecurityTests/ProverStages.lean'),
            Path('LeanVmSecurity/Prover/Bus/Gkr.lean'),
            Path('LeanVmSecurity/Prover/Bus/Scalar.lean'),
            Path('LeanVmSecurity/Prover/Bus/Packed.lean'),
            Path('LeanVmSecurity/Prover/PackedWords.lean'),
            Path('LeanVmSecurity/Prover/Bus/Table.lean'),
            Path('LeanVmSecurity/Prover/Bus/Grouped.lean'),
            Path('LeanVmSecurity/Prover/Bus/GroupedRefinement.lean'),
            Path('LeanVmSecurity/Prover/Bus/FormSize.lean'),
            Path('LeanVmSecurity/Prover/Bus/PackedColumns.lean'),
            Path('LeanVmSecurity/Prover/Bus/Endpoint.lean'),
            Path('LeanVmSecurity/Prover/Bus/ColumnWords.lean'),
            Path('tests/LeanVmSecurityTests/ProverBus.lean'),
            Path('LeanVmSecurity/Prover/PcsBasis.lean'),
            Path('LeanVmSecurity/Prover/PcsFusedRound.lean'),
            Path('LeanVmSecurity/Prover/PcsNative.lean'),
            Path('LeanVmSecurity/Prover/PcsOodScalar.lean'),
            Path('LeanVmSecurity/Prover/PcsNativeBoundary.lean'),
            Path('LeanVmSecurity/Prover/PcsNativeDispatch.lean'),
            Path('lakefile.lean'), Path('lake-manifest.json'),
            Path('.lake/packages/CompStark/CompStark/Pcs/CompactInduction.lean'),
            Path('.lake/packages/CompStark/CompStark/Pcs/TwiddleRow.lean'),
            Path('.lake/packages/CompStark/CompStark/Pcs/TiledInduction.lean'),
            Path('.lake/packages/CompStark/CompStark/Pcs/SparseStrip.lean'),
            Path('.lake/packages/CompStark/CompStark/Pcs/PackedInductionDot.lean'),
            Path('.lake/packages/CompStark/CompStark/Pcs/FusedRound.lean'),
            Path('.lake/packages/CompStark/CompStark/Pcs/ChallengeFold.lean')]}, runs={})
    with tempfile.TemporaryDirectory(prefix='round-functions-', dir='.lake') as directory:
        scratch = Path(directory).resolve()
        for engine, binary in binaries.items():
            measured = scratch / f'{engine}.json'
            config = scratch / 'config.json'
            selected = symbols(binary, LEAN if engine == 'lean' else RUST)
            config.write_text(json.dumps(dict(symbols=selected, output=str(measured))))
            args = [str(scratch / 'rust')] if engine == 'rust' else []
            command = [*scope, 'gdb', '--batch', '-x', str(ROOT / 'scripts/round-functions-gdb.py'), '--args', str(binary), *args]
            run = subprocess.run(command, text=True, capture_output=True,
                env=dict(os.environ, LEAN_NUM_THREADS='1', LEANVM_NUM_THREADS='1', ROUNDS_GDB_CONFIG=str(config)))
            if run.returncode or 'exited normally' not in run.stdout:
                raise SystemExit(run.stdout + run.stderr)
            for fixture in ['set', 'fibonacci']:
                if engine == 'rust':
                    for expected in Path(f'tests/fixtures/prover/{fixture}').glob('*.bin'):
                        if expected.read_bytes() != (scratch / 'rust' / fixture / expected.name).read_bytes():
                            raise SystemExit(f'Rust fixture mismatch: {expected}')
                    if f'{fixture}: complete Rust proof accepted' not in run.stdout:
                        raise SystemExit(f'Missing Rust acceptance: {fixture}')
                else:
                    for message in ['native proof accepted by certified byte verifier', 'complete proof bytes identical to Rust']:
                        if f'{fixture}: {message}' not in run.stdout:
                            raise SystemExit(f'Missing conformance: {fixture}: {message}')
            counts = json.loads(measured.read_text())
            if counts['errors']:
                raise SystemExit(counts['errors'])
            for entry in selected:
                counts['results'].setdefault(entry['name'], dict(instructions=0, calls=0, stacks={}))
            report['runs'][engine] = dict(**counts, symbols=selected, stdout=run.stdout, stderr=run.stderr)
            output.write_text(json.dumps(report, indent=2) + '\n')
            print(f'{engine}: complete proofs checked; function counts written to {output}', flush=True)


if __name__ == '__main__':
    main()
