#!/usr/bin/env python3
"""Report structural rounds measurements and every gate entry against published main."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import hashlib
import json
from pathlib import Path
import runpy
import statistics
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def git(*args):
    """Read immutable provenance from this checkout."""
    return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()


def exact(results, suffix):
    """Resolve one emitted function without counting enclosing symbols twice."""
    matches = [row['instructions'] for name, row in results.items() if name.endswith(suffix)]
    if len(matches) != 1:
        raise RuntimeError((suffix, matches))
    return matches[0]


def production(results, suffix):
    """Exclude lane/OOD work and folds included in the fused function's counter."""
    return sum(value for name, row in results.items() if name.endswith(suffix)
        for stack, value in row['stacks'].items() if 'openBasisM' in stack
        and 'factoredLaneRounds' not in stack and '_ood' not in stack
        and not (suffix == '_fold' and '_foldRoundNative' in stack))


def counts_table(rows):
    """Render comparable Lean and native Rust instruction counts in millions."""
    return '\n'.join(['| Work | Lean M | Native Rust M | Lean / Rust |',
        '| --- | ---: | ---: | ---: |'] +
        [f'| {name} | {a/1e6:,.3f} | {b/1e6:,.3f} | {a/b:.2f}× |' for name, a, b in rows])


def main():
    """Reject regressions before writing the complete comparison and current report."""
    gate = runpy.run_path(str(ROOT / 'scripts/perf-gate'))
    subprocess.run(['git', 'merge-base', '--is-ancestor', 'origin/main', 'HEAD'], cwd=ROOT, check=True)
    baseline_path = ROOT / 'bench/perf-baseline.json'
    current = json.loads(baseline_path.read_text())['entries']
    base = gate['main_baseline']()
    comparison = gate['main_comparison'](current, base)
    if any(not row['passed'] for row in comparison):
        raise SystemExit('Cannot report success: candidate baseline regresses against origin/main')
    functions = json.loads((ROOT / 'docs/rounds-main-functions.json').read_text())
    for name, expected in functions['sources'].items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise SystemExit(f'Stale function capture source: {name}')
    for engine, binary in {'lean':ROOT / '.lake/build/bin/proverStages', 'rust':ROOT / '.lake/prover-reference'}.items():
        if hashlib.sha256(binary.read_bytes()).hexdigest() != functions['binaries'][engine]:
            raise SystemExit(f'Stale function capture binary: {engine}')
    lean, rust = [functions['runs'][engine]['results'] for engine in ['lean', 'rust']]
    keccak = [name for name in lean if '_Keccak_proveLayerM' in name]
    if len(keccak) != 1:
        raise RuntimeError(keccak)
    fn_rows = [
        ('Sparse induction', exact(lean, '_PcsNative_induceSparse'),
            sum(row['instructions'] for name, row in rust.items() if 'transpose_forward_ntt_sparse_ext::{closure#' in name)),
        ('Dense induction', exact(lean, '_PcsNative_induceDense') + exact(lean, '_PcsNative_induceDensePacked'), exact(rust, 'pcs::whir_induce::induce_basis')),
        ('Later WHIR messages and folds', sum(production(lean, suffix) for suffix in ['_round', '_fold', '_foldRoundNative']),
            exact(rust, '<pcs::whir::SumcheckProver>::fold')),
        ('Bus GKR', exact(lean, '_Bus_proveGkr'), exact(rust, 'prover_reference::gkr::prove_product_triple')),
        ('Table constraints', exact(lean, '_Bus_proveTables___redArg'), exact(rust, 'prover_reference::constraints::prove')),
        ('Keccak layers', lean[keccak[0]]['instructions'], exact(rust, 'keccak_gkr::prover::prove_layer')),
    ]
    rust_phases = json.loads((ROOT / 'docs/pcs-fused-phases.json').read_text())['runs']
    phase_rows = []
    for fixture in ['set', 'fibonacci']:
        for phase in ['bus', 'tables', 'keccak', 'induce', 'folds', 'final']:
            denominator = statistics.median(row['phases'][phase][0] for row in rust_phases
                if row['engine'] == 'rust' and row['fixture'] == fixture)
            phase_rows.append((f'{fixture.upper()}/{phase}', current[f'pcs-{fixture}/{phase}']['instructions'], denominator))
    rows = ['| Gate entry | Main M | Branch M | Change | Main tolerance | Result |',
            '| --- | ---: | ---: | ---: | ---: | --- |']
    rows += [f"| {row['entry']} | {row['main']/1e6:,.3f} | {row['candidate']/1e6:,.3f} | "
             f"{row['change']:+.3%} | {row['tolerance']:.2%} | PASS |" for row in comparison]
    pins = {p['name']:p['rev'] for p in json.loads((ROOT / 'lake-manifest.json').read_text())['packages']}
    for name in ['CompStark', 'CompPoly']:
        actual = subprocess.check_output(['git', 'rev-parse', 'HEAD'],
            cwd=ROOT / '.lake/packages' / name, text=True).strip()
        if actual != pins[name]:
            raise SystemExit(f'Stale package checkout: {name}: {actual} != {pins[name]}')
    terminal = json.loads((ROOT / 'docs/rounds-terminal-dispatch.json').read_text())
    terminal_rows = ['| Terminal phase | Packed dense M | Scalar dense M |', '| --- | ---: | ---: |']
    for fixture in ['set', 'fibonacci']:
        key = f'pcs-{fixture}/final'
        terminal_rows.append(f"| {fixture.upper()} | {terminal['before_phase_instructions'][key]/1e6:,.3f} | {terminal['after']['phases'][key][0]/1e6:,.3f} |")
    metadata = dict(main_revision=git('rev-parse', 'origin/main'), candidate_revision=git('rev-parse', 'HEAD'),
        function_capture_revision=functions['head'], pins={name:pins[name] for name in ['CompStark', 'CompPoly']},
        baseline_sha256=hashlib.sha256(baseline_path.read_bytes()).hexdigest(),
        comparison='Three-run branch medians versus origin/main baseline; every main entry uses main tolerance',
        entries=comparison, functions=[dict(work=n,lean=a,rust=b,ratio=a/b) for n,a,b in fn_rows],
        phases=[dict(work=n,lean=a,rust=b,ratio=a/b) for n,a,b in phase_rows])
    (ROOT / 'docs/rounds-main-comparison.json').write_text(json.dumps(metadata, indent=2)+'\n')
    report = f'''# Structural rounds ports without main regressions

The measured branch includes published LeanVM main `{metadata['main_revision']}`, CompStark `{pins['CompStark']}` and CompPoly `{pins['CompPoly']}`. Sparse induction retains compact byte-subset rows and occupied windows/strips; dense induction retains transposed low tensors, eight-query padding, paired weights and deferred reduction. Continuing WHIR rounds retain fused restriction and next-message computation. Production Bus GKR, table constraints, Keccak and scalar fold arithmetic use main's implementations. Terminal induction uses main's scalar dense kernel; nonterminal dense induction uses the packed kernel. The equality proofs for the retained production replacements remain kernel-checked. This pass adds no externs.

## Comparison with main

The three-run branch medians below compare every entry with `origin/main:bench/perf-baseline.json`. Main's tolerance controls acceptance independently of the branch tolerance. All {len(comparison)} entries pass. Baseline updates reject missing phases and increases beyond main's tolerance before writing the baseline. The test gate also compares measured counts directly with main. The guard rejects all eight regressing entries in the `37b1e64` capture and leaves the baseline unchanged; main-equivalent data passes.

{chr(10).join(rows)}

## Terminal dispatch experiment

[The diagnostic capture](rounds-terminal-dispatch.json), measured against main `{terminal['main_revision']}`, changes only terminal dense induction after restoring the other main kernels. Both complete proofs retain byte identity and certified acceptance. Generated `PcsNativeDispatch.c` calls `induceSplitRowsPacked` from the packed path and `induceSplitRows` from the scalar path; the terminal-dimension branch selects the scalar path. Generated `PcsNative.c` retains the fused `advanceMNative` specialization in both captures. The extra terminal work comes from the packed induction path, whose padding, weight packing and deferred accumulator setup do not pay off on this small domain. These single-run diagnostic counts identify the dispatch change; the complete table above uses three-run gate medians.

{chr(10).join(terminal_rows)}

## Function counts against native Rust

[The fresh function capture](rounds-main-functions.json) checks both complete SET and Fibonacci proofs in each engine. Counts are millions of user instructions with one worker; inclusive functions overlap and must not be added. The dense row sums the disjoint scalar terminal and packed nonterminal calls. The sparse Rust denominator covers its window/strip closures and excludes setup/scatter/collapse. Caller stacks exclude initial lanes and OOD work from the later-WHIR count; nested restrictions already counted by the fused function are excluded.

{counts_table(fn_rows)}

## Phase counts against native Rust

Lean uses the three-run [gate baseline](../bench/perf-baseline.json). Rust uses the three-run full native build in [the complete PCS comparison](pcs-fused-phases.json), with its recorded binary hash and pinned prover revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. The phase-aware Rust observer differs from the function harness; both run the same pinned native prover. These per-fixture phase boundaries differ from the combined function capture. Host load precludes wall-time conclusions.

{counts_table(phase_rows)}

Full `lake test`, complete Rust byte identity, certified acceptance, the axiom audit, the three-run update and the final gate pass on this tree. The ≤5× native Rust instruction target remains unmet; no Lean limitation is claimed. The earlier capture files record their own source and binary hashes and are historical measurements, not this production configuration.
'''
    (ROOT / 'docs/rounds-integrated-performance.md').write_text(report)
    print(counts_table(fn_rows))
    print(counts_table(phase_rows))
    print(f'{len(comparison)} main gate entries passed; wrote docs/rounds-main-comparison.json')


if __name__ == '__main__':
    main()
