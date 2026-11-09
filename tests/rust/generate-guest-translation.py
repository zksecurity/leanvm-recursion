#!/usr/bin/env python3
"""Export the pinned compiler's program, ranges and call graph from a disposable copy."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import ast
import collections
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REVISION = '9d8bce818aa7c7e18e67026e522a9b1539d0a57d'
OUTPUT = ROOT / 'tests/fixtures/guest-translation'
EDGE_HOOK = '''    println!("EDGEBEGIN");
    for low in &lowered {
        for ins in &low.code {
            match &ins.op {
                LOp::Set { k: KVal::Entry(target), .. } => println!("EDGE\\t{}\\t{}", low.name, target),
                LOp::Slot { first, .. } => {
                    for (targets, start) in &tables.shared {
                        if *first as usize == *start { for target in targets { println!("EDGE\\t{}\\t{}", low.name, target); } }
                    }
                },
                _ => (),
            }
        }
    }
'''


def records(metadata):
    """Keep the fixed-point compilation's edges and the final program's records."""
    ops, ranges, edges = [], [], set()
    for line in metadata.splitlines():
        if line == 'EDGEBEGIN':
            edges.clear()
            continue
        if line.startswith('EDGE\t'):
            _, caller, callee = line.split('\t')
            edges.add((caller, callee))
            continue
        kind, pc, size, body = line.split('\t')
        if kind == 'FUNC':
            ranges.append(dict(name=body, entry=int(pc), size=int(size)))
            continue
        assert kind == 'OP' and int(pc) == len(ops)
        name = body.split(' ')[0]
        nums = list(map(int, re.findall(r': (\d+)', body)))
        if name in ['Xor', 'Mul', 'Set', 'Jump']:
            tag = {'Xor': 0, 'Mul': 1, 'Set': 2, 'Jump': 4}[name]
        elif name == 'Deref':
            tag = 3
            nums += [{'Cell': 0, 'Pc': 1, 'Fp': 2}[re.search(r'mode: (\w+)', body)[1]]]
        elif name == 'Keccak':
            tag = 5
            nums = list(map(int, re.search(r'm: \[([^]]+)\]', body)[1].split(', '))) + nums
            nums += [int(v == 'true') for v in re.findall(r'(?:in|out)_odd: (true|false)', body)]
        else:
            raise ValueError(body)
        ops.append(dict(pc=int(pc), line=int(size), raw=[tag, *nums], debug=body))
    assert len(ops) == 488806 and len(ranges) == 992
    assert sum(row['size'] for row in ranges) == len(ops)
    names = {row['name'] for row in ranges}
    assert all(a in names and b in names for a, b in edges)
    return ops, ranges, sorted(edges)


def tensor_bytes(ops):
    """Independently encode all sixteen production tensor slots, including padding."""
    import array
    size = 2 ** 19
    powers, power = [], 1
    for _ in range(max(max(op['raw'][1:2] if op['raw'][0] == 2 else op['raw'][1:]) for op in ops) + 1):
        powers.append(power)
        power = ((power << 1) & ((1 << 64) - 1)) ^ (0x1b if power >> 63 else 0)
    # encodeSlots stores three zero coordinates before the eleven instruction coordinates.
    columns = [array.array('Q', [0]) * size for _ in range(16)]
    for pc in range(size):
        raw = ops[pc]['raw'] if pc < len(ops) else [2, 0, 0, 0, 0]
        tag, *a = raw
        # The coordinate convention is checked against the fixture, not inferred from op order.
        if tag == 0:
            entry = [1, powers[a[0]], powers[a[1]], powers[a[2]], 0, 0, 0, 0, 0, 0, 0]
        elif tag == 1:
            entry = [2, powers[a[0]], powers[a[1]], powers[a[2]], 0, 0, 0, 0, 0, 0, 0]
        elif tag == 2:
            entry = [4, powers[a[0]], *a[1:], 0, 0, 0, 0, 0, 0]
        elif tag == 3:
            entry = [8, *[powers[x] for x in a[:3]], int(a[3] == 1), int(a[3] == 2), 0, 0, 0, 0, 0]
        elif tag == 4:
            entry = [16, *[powers[x] for x in a], 0, 0, 0, 0, 0, 0, 0]
        else:
            entry = [32, *[powers[x] for x in a[:8]], *a[8:]]
        assert len(entry) == 11
        for j, value in enumerate(entry):
            columns[3 + j][pc] = value
    assert sys.byteorder == 'little'
    return b''.join(col.tobytes() for col in columns)


def spec_for(name, line):
    """Map each source helper to its intended proof layer and an engineering estimate."""
    if line < 569:
        return 'Field.Basic: IsCanonical128, E.ofLimbs, exact limb serialization', '0.5–2'
    if line < 694:
        return 'Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor', '1–4'
    if line < 922:
        return 'Field.Generator; Wire.{Announcement,Opening}: bounded exponents, query windows and grinding', '1–4'
    if line < 1145:
        return 'Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks', '1–4'
    if line < 1220:
        return 'Commit.{Merkle,Bytes}; Semantics.Keccak: ordered digest pairs and authenticated paths/caps', '2–5'
    if line < 1772:
        return 'Pcs.{Verifier,Weights}; Wire.{Readers,ScalarMerkle}: transcript order, queried rows, shared caps and terminal claims', '3–8' if name != 'open_stacked' else '12–20'
    if line < 1947:
        return 'Protocol.Bus; Wire: bus GKR transcript and emitted algebraic claims', '8–15'
    if line < 2543:
        return 'Arithmetization; Wire: selector weights, six instruction tables and public-input cells', '1–4' if name != 'verify_tables' else '12–20'
    if line < 3097:
        return 'Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript', '2–5' if name != 'verify_keccak' else '12–20'
    if line < 3325:
        return 'Protocol.RingSwitch; Compiled.Terminal: placement, selectors and opening endpoint', '2–6'
    if line < 3529:
        return 'Recursion.verifyDeferred: exact announced layout and fresh emitted bytecode claim', '8–15'
    if line < 3731:
        return 'Signatures.{Xmss.Scheme,Verify}: byte-exact leanXMSS address, WOTS and Merkle folds', '2–5' if name != 'verify_lean_xmss' else '8–15'
    if line < 3973:
        return 'Signatures.{Sphincs.Scheme,Verify}: byte-exact FORS/WOTS/hypertree verification', '2–5' if name != 'verify_sig_lean_sphincs' else '8–15'
    if name == 'statement_digest':
        return 'Recursion.Statement.publicInput: hash the guest-decoded lists, DA and carried claim to the actual VM input', '3–6'
    if line < 4238:
        return 'Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists', '2–6'
    if line < 4406:
        return 'GuestInterface.DaChecked: direct DA dual-code membership and digest; separate leanDA specification bridge required', '3–8'
    if name == 'main':
        return 'GuestChecks on GuestData.statement; decoded statement.publicInput = execution input; signature/child/coverage/DA composition', '10–20'
    return 'Recursion.Batch: transcript, fresh-before-carried powers, compressed sumcheck and leaf zero-point arm', '6–12'


def inventory(source, ops, ranges, edges):
    text = (source / 'crates/rec_aggregation/guests/lean_ethereum.py').read_text()
    funcs = [node for node in ast.parse(text).body if isinstance(node, ast.FunctionDef)]
    byname = {f.name: f for f in funcs}
    owners = {line: f.name for f in funcs for line in range(f.lineno, f.end_lineno + 1)}
    own_counts = collections.Counter(owners.get(op['line']) for op in ops)
    for row in ranges:
        explicit = row['name'].split('__L')[0]
        owner = explicit if explicit in byname else None
        if owner is None and row['name'] != '__jump_tables':
            counts = collections.Counter(owners.get(op['line']) for op in ops[row['entry']:row['entry'] + row['size']])
            counts.pop(None, None)
            owner = counts.most_common(1)[0][0] if counts else None
        row['source_owner'] = owner
        row['spec'], row['effort_days'] = spec_for(owner, byname[owner].lineno) if owner else ('Compiler jump-table initialization; global entry-point and dispatch binding', '2–4')
        row['callees'] = sorted(b for a, b in edges if a == row['name'])
    result = []
    for f in funcs:
        calls = collections.Counter(n.func.id for n in ast.walk(f) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name))
        spec, effort = spec_for(f.name, f.lineno)
        if own_counts[f.name] == 0:
            effort = '0 (not emitted)'
        result.append(dict(name=f.name, line=f.lineno, end_line=f.end_lineno,
            inline=any(isinstance(d, ast.Name) and d.id == 'inline' for d in f.decorator_list),
            const_parameters=[a.arg for a in f.args.args if isinstance(a.annotation, ast.Name) and a.annotation.id == 'Const'],
            emitted_instructions=own_counts[f.name],
            ranges=[r['name'] for r in ranges if r['source_owner'] == f.name],
            callees=sorted(k for k in calls if k in byname),
            builtins={k: v for k, v in sorted(calls.items()) if k not in byname},
            spec=spec, effort_days=effort,
            discrepancies=(["statement-order-and-iv"] if f.name in ['main', 'statement_digest', 'claim_list_digest', 'child_claim_list_digest'] else
                           ["merkle-bit-precondition"] if f.name == 'verify_merkle_path' else
                           ["da-specification-boundary"] if f.name.startswith('da_') else [])))
    stubs = [f for f in ast.parse((source / 'crates/lean_compiler/snark_lib.py').read_text()).body
             if isinstance(f, ast.FunctionDef)]
    builtin_functions = []
    for f in stubs:
        callers = [row['name'] for row in result if f.name in row['builtins']]
        if f.name.startswith('hint_'):
            spec = 'Universally quantified committed-memory advice; no semantic guarantee from the hint'
        elif f.name.startswith('keccak'):
            spec = 'Semantics.Keccak: exact byte padding, cell layouts and permutation constraints'
        elif f.name == 'assert_in_k':
            spec = 'Semantics.Step.executeWith.jump: all three operands are base-field values even on fall-through'
        elif f.name == 'assert_gpow':
            spec = 'Semantics.Step.executeWith.deref and MemImage.read: bounded exponent address'
        else:
            spec = 'Compiler lowering and frame/heap layout; no linked Python implementation'
        builtin_functions.append(dict(name=f.name, line=f.lineno, called_by=callers, standalone_slots=0, spec=spec))
    data = dict(revision=REVISION, padded_slots=2**19, emitted_slots=len(ops), functions=result,
                builtin_functions=builtin_functions, compiled_ranges=ranges, compiled_edges=edges,
                discrepancy_definitions={
                    'statement-order-and-iv': 'Guest hashes memory-order claims and an advised IV; Statement.preimage sorts claims and fixes the setup IV. See docs/guest-translation.md.',
                    'merkle-bit-precondition': 'This helper is not emitted; selection-address correctness requires caller-proved Boolean directions.',
                    'da-specification-boundary': 'Direct DA dual-code membership requires a concrete specification bridge; decoding and digest propagation do not prove availability.'})
    (OUTPUT / 'inventory.json').write_text(json.dumps(data, indent=2) + '\n')
    table = ['# Guest function inventory', '',
        f'Compiler/source revision: `{REVISION}`. All {len(funcs)} guest functions and {len(ranges)} compiled ranges are included in [the machine-readable inventory](../tests/fixtures/guest-translation/inventory.json). The [compiled call graph](../tests/fixtures/guest-translation/compiled-calls.dot) includes specialized functions, recursive loop helpers and jump-table-dispatched calls; the [source graph](../tests/fixtures/guest-translation/source-calls.dot) retains inline calls.', '',
        'The guest emits 488,806 instructions and pads to 524,288. Bytecode occupies 64 MiB in the production sixteen-slot tensor; one instruction contributes 128 bytes. “Own slots” counts instructions attributed by compiler source-line metadata, including repeated inline expansions. The JSON gives every exact entry and length; source ownership of anonymous loop helpers is an attribution by majority nonzero source line, not a proof of correspondence. Effort is estimated person-days for each helper after the common VC framework; shared lemmas overlap, so rows must not be added as independent project estimates.', '',
        '| Function | Line | Own slots | Compiled ranges | Spec obligation | Days |',
        '| --- | ---: | ---: | ---: | --- | --- |']
    for f in result:
        mode = ' (inline)' if f['inline'] else ' (Const template)' if f['const_parameters'] else ''
        table.append(f"| `{f['name']}`{mode} | {f['line']} | {f['emitted_instructions']} | {len(f['ranges'])} | {f['spec']} | {f['effort_days']} |")
    table += ['', 'Builtin calls are compiler syntax, rather than imported Python implementations. The `builtins` field records every used name and static source occurrence count; `snark_lib.py` supplies editor stubs and contributes no separately linked bytecode. Advice builtins contribute unconstrained memory choices; source assertions and ISA relations must justify every property. `StackBuf`, `HeapBuf`, slices, loops, matches and arithmetic require compiler-layout/operation contracts rather than proofs of the Python stubs.', '']
    table += ['## Compiler builtin stubs', '', '| Builtin | Line | Guest callers | Contract |', '| --- | ---: | ---: | --- |']
    table += [f"| `{f['name']}` | {f['line']} | {len(f['called_by'])} | {f['spec']} |" for f in builtin_functions]
    table.append('')
    (ROOT / 'docs/guest-function-inventory.md').write_text('\n'.join(table))
    for filename, pairs in [('compiled-calls.dot', edges), ('source-calls.dot', [(f['name'], c) for f in result for c in f['callees']])]:
        nodes = [r['name'] for r in ranges] if filename.startswith('compiled') else list(byname)
        graph = ['digraph guest {'] + [f'  "{n}";' for n in nodes]
        graph += [f'  "{a}" -> "{b}";' for a, b in pairs] + ['}', '']
        (OUTPUT / filename).write_text('\n'.join(graph))


def write_export(source, metadata, bytecode):
    expected = gzip.decompress((ROOT / 'tests/fixtures/aggregation/bytecode.bin.gz').read_bytes())
    assert bytecode == expected, 'compiler bytecode differs from the pinned fixture'
    ops, ranges, edges = records(metadata)
    assert tensor_bytes(ops) == expected, 'raw-instruction import differs from the full production tensor'
    OUTPUT.mkdir(exist_ok=True)
    (OUTPUT / 'program.txt').write_text('\n'.join(','.join(map(str, op['raw'])) for op in ops))
    stable = ['EDGEBEGIN'] + [f'EDGE\t{a}\t{b}' for a, b in edges]
    stable += [line for line in metadata.splitlines() if line.startswith(('FUNC\t', 'OP\t'))]
    (OUTPUT / 'metadata.tsv.gz').write_bytes(gzip.compress(('\n'.join(stable) + '\n').encode(), mtime=0))
    (OUTPUT / 'functions.json').write_text(json.dumps(ranges, indent=2) + '\n')
    (OUTPUT / 'ranges.txt').write_text('\n'.join(f"{r['name']},{r['entry']},{r['size']}" for r in ranges))
    slices = [op for op in ops if 17401 <= op['pc'] < 17409 or 23420 <= op['pc'] < 23423 or 58056 <= op['pc'] < 58061]
    (OUTPUT / 'slices.json').write_text(json.dumps(slices, indent=2) + '\n')
    inventory(source, ops, ranges, edges)
    coverage = []
    for row in ranges:
        jumps = [op['pc'] for op in ops[row['entry']:row['entry'] + row['size']] if op['raw'][0] == 4]
        coverage.append(dict(name=row['name'], entry=row['entry'], size=row['size'],
            status='unsupported', reason=('control-flow-simulation' if jumps else 'source-dispatch-initialization'),
            jump_instructions=len(jumps), first_jump=(jumps[0] if jumps else None)))
    coverage_path = OUTPUT / 'validator-coverage.json'
    coverage_path.write_text(json.dumps(dict(revision=REVISION, validated_ranges=0,
        unsupported_ranges=len(coverage), ranges=coverage), indent=2) + '\n')
    (OUTPUT / 'manifest.json').write_text(json.dumps(dict(revision=REVISION,
        bytecode_sha256=hashlib.sha256(expected).hexdigest(),
        raw_sha256=hashlib.sha256((OUTPUT / 'program.txt').read_bytes()).hexdigest(),
        source_ast_sha256=hashlib.sha256((ROOT / 'LeanVmSecurity/Recursion/Guest/Translation/Dsl/Source.lean').read_bytes()).hexdigest(),
        validator_coverage_sha256=hashlib.sha256(coverage_path.read_bytes()).hexdigest(),
        emitted_slots=len(ops), padded_slots=2**19, compiled_ranges=len(ranges), compiled_edges=len(edges)), indent=2) + '\n')


def main():
    source = Path(sys.argv[1]).resolve()
    assert subprocess.check_output(['git', '-C', source, 'rev-parse', 'HEAD'], text=True).strip() == REVISION
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain'])
    with tempfile.TemporaryDirectory(prefix='guest-translation-', dir='/tmp') as directory:
        directory = Path(directory)
        checkout = directory / 'upstream'
        shutil.copytree(source, checkout, ignore=shutil.ignore_patterns('.git', 'target'))
        for path in checkout.rglob('*'):
            path.chmod(path.stat().st_mode | 0o200)
        compiler = checkout / 'crates/lean_compiler/src/lib.rs'
        text = compiler.read_text()
        anchor = '    // Assign entry program counters and frame sizes.'
        assert text.count(anchor) == 1
        text = text.replace(anchor, EDGE_HOOK + anchor)
        source_hook = 'pub fn compile(ast: &Ast) -> Program {'
        assert text.count(source_hook) == 1
        text = text.replace(source_hook, source_hook + '\n    if let Ok(path) = std::env::var("GUEST_SOURCE_EXPORT") { guest_source_export::export(ast, &path); }')
        compiler.write_text(text.replace('mod ast;', 'mod ast;\nmod guest_source_export;'))
        shutil.copy2(ROOT / 'tests/rust/guest-source-export.rs', compiler.parent / 'guest_source_export.rs')
        examples = checkout / 'crates/rec_aggregation/examples'
        examples.mkdir(exist_ok=True)
        shutil.copy2(ROOT / 'tests/rust/guest-translation.rs', examples / 'guest-translation.rs')
        env = dict(os.environ, RUSTFLAGS='-C target-cpu=native', GUEST_SOURCE_EXPORT=str(directory / 'Source.lean'))
        subprocess.run(['cargo', 'build', '--release', '--jobs', '4', '-p', 'rec_aggregation', '--example', 'guest-translation'], cwd=checkout, env=env, check=True)
        metadata = subprocess.check_output([checkout / 'target/release/examples/guest-translation', directory], env=env, text=True)
        source_ast = ROOT / 'LeanVmSecurity/Recursion/Guest/Translation/Dsl/Source.lean'
        shutil.copy2(directory / 'Source.lean', source_ast)
        write_export(source, metadata, (directory / 'bytecode.bin').read_bytes())
    assert not subprocess.check_output(['git', '-C', source, 'status', '--porcelain'])
    print('Exported full program, source/compiled inventories and call graphs; both bytecode comparisons passed.')


if __name__ == '__main__':
    main()
