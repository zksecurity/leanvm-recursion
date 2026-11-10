#!/usr/bin/env python3
"""Render the audited PCS phase, inclusive function and main-ceiling comparisons."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import hashlib
import json
from pathlib import Path
import statistics
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    """Read a recorded measurement artifact."""
    return json.loads((ROOT / 'docs' / name).read_text())


def phase(runs, engine, fixture, key):
    """Use matching interval medians, with the audit's explicit grinding spans."""
    return statistics.median(r['phases'][key][0] for r in runs
        if r['engine'] == engine and r['fixture'] == fixture and key in r['phases'])


def function(capture, needle, divisor=2):
    """Normalize four complete Lean proofs to one SET/Fibonacci pair."""
    rows = [(n, r) for n, r in capture['runs']['lean']['results'].items() if needle in n]
    assert len(rows) == 1, (needle, len(rows))
    name, row = rows[0]
    if '_foldRoundNative' in name:
        return sum(v for stack, v in row['stacks'].items()
            if '_PcsNative_laneRounds /' not in stack) / divisor
    return row['instructions'] / divisor


def main():
    """Append tables only after every measured gate entry passes main's ceiling."""
    audit = read('prover-counter-audit.json')
    current = read('pcs-structure-phases.json')
    gates = read('pcs-structure-gates.json')
    assert all(r['passed'] for r in gates['comparison'])
    before, after = [read('pcs-structure-' + x + '-functions.json') for x in ['before', 'final']]
    digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    for name, expected in after['sources'].items():
        if name not in ['lakefile.lean', 'lake-manifest.json']:
            assert digest(ROOT / name) == expected, f'Stale function source: {name}'
    for name, expected in current['metadata']['sources'].items():
        assert digest(ROOT / name) == expected, f'Stale phase source: {name}'
    binary_hash = digest(ROOT / '.lake/build/bin/proverStages')
    assert binary_hash == after['binary_sha256'] == current['metadata']['binary_sha256']
    assert binary_hash == gates['binaries']['proverStages']
    main_rev = subprocess.check_output(['git', 'rev-parse', 'origin/main'], cwd=ROOT, text=True).strip()
    assert gates['main_revision'] == main_rev, 'Gate comparison does not use fetched main'
    validation = read('pcs-structure-validation.json')
    assert validation['full_lake_test'] == 'passed'
    assert validation['binary_sha256'] == binary_hash
    validation.update(dict(
        main_revision=main_rev, shared_revision=current['metadata']['shared_revision'],
        binary_sha256=binary_hash, function_code_sources_match=True,
        phase_sources_match=True, function_capture_pin_changes=[name for name, expected in
            after['sources'].items() if digest(ROOT / name) != expected],
        method='Final phase source hashes match the checkout. Every function-capture code source and its executable match; only publishing the gated dependency revision changes its two package pins. Gate, phase and function executable hashes agree.'))
    (ROOT / 'docs/pcs-structure-validation.json').write_text(json.dumps(validation, indent=2) + '\n')
    lane_before = read('pcs-structure-scalar-functions.json')
    bus_before = read('gkr-packed-functions.json')
    text = ['## Complete production phases', '',
        'Millions of inherited hardware instructions. Each fixture uses three complete proofs. Rust uses the audited full-native one-worker intervals; OOD and grinding use the audit’s explicit spans. The PCS row includes its child phases.', '']
    names = [('initial-commit', 'Initial commitment'), ('bus', 'Bus'), ('tables', 'Tables'),
        ('keccak', 'Keccak GKR'), ('pcs', 'PCS inclusive'), ('ring', 'Ring switch'),
        ('basis', 'Basis'), ('lanes', 'Initial lanes'), ('commit', 'WHIR commitments'),
        ('ood', 'OOD'), ('grind', 'Grinding'), ('open', 'Authentication'),
        ('induce', 'Induction'), ('introduce', 'Introductions'), ('folds', 'Later rounds'),
        ('final', 'Final')]
    for fixture in ['set', 'fibonacci']:
        text += [f'### {fixture.upper() if fixture == "set" else "Fibonacci"}', '',
            '| Phase | Main M | Candidate M | Change | Native Rust M | Candidate / Rust |',
            '| --- | ---: | ---: | ---: | ---: | ---: |']
        for key, label in names:
            a = phase(audit['runs'], 'lean', fixture, key)
            b = phase(current['runs'], 'lean', fixture, key)
            c = phase(audit['runs'], 'rust' if key in ['ood', 'grind'] else 'rust_control', fixture, key)
            text.append(f'| {label} | {a/1e6:.3f} | {b/1e6:.3f} | {b/a-1:+.1%} | {c/1e6:.3f} | {b/c:.2f}× |')
        text.append('')
    text += ['## Inclusive functions', '',
        'Millions of instructions for one SET/Fibonacci pair. Rows overlap and must not be added. Lane preparation baselines use the unchanged lane sources in the scalar-induction experiment; its provenance caveat is retained in that artifact. Bus baselines use the unchanged bus sources in `gkr-packed-functions.json`, whose raw two proofs already form one fixture pair. The [final source check](pcs-structure-validation.json) verifies that gate, phase and function executables agree and every measured code source matches the final checkout; publishing the gated dependency changes only the function capture’s two package pins. A dash means no matching native function interval was captured. Native function denominators are diagnostic historical counters with the scopes below, separate from the audited phase counters.', '',
        '| Function | Main M | Candidate M | Change | Native Rust M / scope | Candidate / Rust |',
        '| --- | ---: | ---: | ---: | --- | ---: |']
    rows = [
        ('Sparse induction entry', '_PcsNative_induceSparse', '_PcsNative_induceSparse', '7.430; occupied window/strip closures, excludes setup'),
        ('Occupied low windows', '_Pcs_occupiedWindowsCached', '_Pcs_occupiedWindowsCached', '—'),
        ('High strips', '_Pcs_stripRunPlanned', '_Pcs_stripRunPlanned', '—'),
        ('Dense induction entry', '_PcsNative_induceDensePacked', '_PcsNative_induceDensePacked', '1.372; Rust induce_basis'),
        ('Dense mixed dot', '_Pcs_splitDotRowsPacked', '_Pcs_splitDotRowsPacked', '—'),
        ('Prepare survivor weights', '_Pcs_prepareTensorLift', '_Pcs_prepareTensorLift', '—'),
        ('Materialize survivors', '_Pcs_materializeTensorPairs', '_Pcs_materializeTensorPairs', '20.264; Callgrind fold_all_lanes survivor closure, differs in setup scope'),
        ('Finish initial lanes', '_PcsNative_finishOpeningTensor', '_PcsNative_finishOpeningTensor', '—'),
        ('All initial lanes', '_PcsNative_factoredLaneRoundsShared', '_PcsNative_factoredLaneRoundsShared', '—'),
        ('Fused later fold/message', '_Pcs_foldMessageNative', '_Pcs_foldMessageSurvivors', '2.212; fold_and_msg_lsb closure'),
        ('Production later rounds', '_PcsNative_foldRoundNative', '_PcsNative_foldRoundNative', '—'),
        ('Standalone lane folds', '_PcsNative_foldMatrixMachine', '_PcsNative_foldMatrixMachine', '2.545; Callgrind fold_blocks'),
        ('Standalone lane messages', '_PcsNative_roundMachine', '_PcsNative_roundMachine', '2.158; Callgrind round_msg_blocks'),
        ('Bus quartic messages', '_Bus_roundTailWordLoopDirect', '_Bus_roundTailWordLoopDirect', '33.482; quartic messages'),
        ('Bus child folds', '_Bus_ScalarBuffer_foldChildrenFour', '_Bus_ScalarBuffer_foldChildrenFour', '57.775; broader fused native fold+message'),
        ('Bus GKR', '_Bus_proveGkr', '_Bus_proveGkr', '95.317; prove_product_triple'),
    ]
    native_comparable = {'Dense induction entry': 1.372195e6,
        'Standalone lane folds': 2.545430e6, 'Standalone lane messages': 2.158016e6,
        'Fused later fold/message': 2.212103e6, 'Bus GKR': 95.316737e6,
        'Bus quartic messages': 33.482e6}
    for label, old, new, native in rows:
        if any(old in n for n in before['runs']['lean']['results']):
            a = function(before, old)
        elif any(old in n for n in lane_before['runs']['lean']['results']):
            a = function(lane_before, old)
        else:
            a = function(bus_before, old, divisor=1)
        b = function(after, new)
        ratio = f'{b/native_comparable[label]:.2f}×' if label in native_comparable else '—'
        text.append(f'| {label} | {a/1e6:.3f} | {b/1e6:.3f} | {b/a-1:+.1%} | {native} | {ratio} |')
    text += ['', 'Basis decomposition is captured on the candidate:', '']
    for label, needle in [('Preparation', '_PcsNative_prepareOpeningBasisTensor'),
            ('Combination', '_PcsNative_combineOpeningBasisTensor'),
            ('Projected matrix', '_Pcs_projectTensorFactoredRing'),
            ('Point matrix', '_Pcs_tensorWindowMatrixScalar')]:
        text.append(f'- {label}: {function(after, needle)/1e6:.3f}M.')
    text += ['', 'The projected-matrix native Callgrind scope is 170.465M for the fixture pair. The main phase table is the authoritative comparison for Basis, including decoding and materialization.', '',
        '## Generated C loop census', '',
        'Static call sites inside cyclic control flow, excluding exit-only constructors. These are emitted-site counts, not dynamic allocations. The generic byte-addressing reference and its machine-addressed replacement are both emitted by the same build, allowing direct comparison.', '',
        '| Loop | Boxed UInt64 | Constructors | Indirect apply | Nat | Boxed array |',
        '| --- | ---: | ---: | ---: | ---: | ---: |']
    census = read('pcs-structure-census.json')['functions']
    selected = [
        ('Butterfly, generic byte addressing', 'Fin_foldl_loop___at___00CompStark_Pcs_scalarBlockSweep_spec__0'),
        ('Butterfly, native byte addressing', 'Fin_foldl_loop___at___00CompStark_Pcs_scalarBlockSweepMachine_spec__0'),
        ('Replica collapse', 'Fin_foldl_loop___at___00CompStark_Pcs_collapseRowsNative_spec__0'),
        ('Later fused fold/message', 'Pcs_survivorLoop___at___00CompStark_Pcs_foldMessageSurvivors_spec__0___redArg'),
        ('Point-pattern scatter', 'Pcs_patternScatter___at___00CompStark_Pcs_patternCoefficientsScatter_spec__0___redArg'),
        ('Point-matrix inner dot', 'Pcs_mixedWideLoop___at___00CompStark_Pcs_tensorWindowMatrixScalar_spec__0___redArg'),
        ('Bus child-fold output', 'Sumcheck_fillScalarsLoop___at___00CompStark_Sumcheck_fillScalars___at___00LeanVmSecurity_Prover_Bus_ScalarBuffer_foldChildrenFour_spec__0_spec__0___redArg'),
    ]
    for label, suffix in selected:
        matches = [r for r in census if r['function'].endswith(suffix)]
        assert len(matches) == 1, (suffix, len(matches))
        sites = matches[0]['loops']
        text.append('| ' + label + ' | ' + ' | '.join(str(sites[k]) for k in
            ['box_uint64', 'alloc_ctor', 'apply', 'nat', 'boxed_array']) + ' |')
    text += ['',
        '## Every gate entry against main', '',
        f"Main revision: `{gates['main_revision']}`. Actual medians are compared before baseline clamping. All {len(gates['comparison'])} entries pass their existing main tolerance; the committed baseline never increases a ceiling or tolerance.", '',
        '| Entry | Main M | Actual candidate M | Change | Main tolerance | Result |',
        '| --- | ---: | ---: | ---: | ---: | --- |']
    for r in gates['comparison']:
        text.append(f"| {r['entry']} | {r['main']/1e6:.3f} | {r['candidate']/1e6:.3f} | {r['change']:+.3%} | {r['tolerance']:.2%} | Pass |")
    path = ROOT / 'docs/pcs-structure-performance.md'
    prose = path.read_text().split('## Complete production phases')[0].rstrip()
    path.write_text(prose + '\n\n' + '\n'.join(text) + '\n')


if __name__ == '__main__':
    main()
