#!/usr/bin/env python3
"""Consume the pinned compiler certificate into untrusted nested source-flow occurrences."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import gzip
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / 'tests/fixtures/guest-translation'
MODULE = ROOT / 'LeanVmSecurity/Recursion/Guest/Translation/Dsl/FlowHints.lean'
spec = importlib.util.spec_from_file_location('validation', Path(__file__).with_name('generate-guest-validation.py'))
validation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(validation)


def main():
    """Read existing exported events without running the compiler, VM or proof extraction."""
    functions = json.loads((FIXTURES / 'functions.json').read_text())[1:]
    code = [list(map(int, row.split(','))) for row in (FIXTURES / 'program.txt').read_text().splitlines()]
    selected = {f['name']: i for i, f in enumerate(functions)
                if sum(ins[0] == 4 for ins in code[f['entry']:f['entry'] + f['size']]) > 1
                and all(ins[0] != 5 for ins in code[f['entry']:f['entry'] + f['size']])}
    occurrences = {name: [] for name in selected}
    stack, state = [], {}
    with gzip.open(FIXTURES / 'certificate.jsonl.gz', 'rt') as source:
        for row in source:
            event = json.loads(row)
            name, kind = event.get('function'), event['kind']
            if name not in selected or 'bindings' not in event:
                continue
            if kind == 'function':
                assert not stack
                state = {}
            for variable, value in event['bindings']:
                if value is None:
                    del state[variable]
                else:
                    state[variable] = value
            if kind == 'enter':
                statement = event['source']
                tag, line = re.match(r'\(\.(\w+) (\d+)', statement).groups()
                variables = []
                if tag in ['let_', 'letHintWitness']:
                    variables = [json.loads(re.match(r'\(\.\w+ \d+ ("(?:[^"\\]|\\.)*")', statement)[1])]
                elif tag == 'letTuple':
                    variables = json.loads(re.match(r'\(\.letTuple \d+ (\[.*?\])', statement)[1])
                stack.append((event['id'], int(line), event['pc'], variables, []))
            elif kind == 'exit':
                ident, line, start, variables, children = stack.pop()
                assert ident == event['id']
                destinations = ', '.join(validation.binding(state[v]) for v in variables)
                children = ', '.join(children)
                node = f'(.node {line} {start} {event["pc"]} [{destinations}] [{children}])'
                (stack[-1][4] if stack else occurrences[name]).append(node)
    assert not stack
    for namespace, keep in [('FlowHints', False), ('LoopFlowHints', True)]:
        write_module(namespace, {name: index for name, index in selected.items()
                                if name.startswith('__loop') == keep}, occurrences)


def write_module(namespace, selected, occurrences):
    """Emit exact occurrence trees while retaining all selected compiler identities."""
    output = ['/-', 'Copyright (c) 2026 zkSecurity.',
              'Released under Apache 2.0 license as described in the file LICENSE.', '-/', 'module', '',
              'public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowOccurrence', '',
              '/-! Untrusted nested occurrences generated from the pinned certificate by tests/rust/generate-guest-flow.py. -/', '',
              'set_option maxRecDepth 16384', '@[expose] public section',
              f'namespace LeanVmSecurity.Recursion.Translation.Dsl.{namespace}', '']
    for name, index in selected.items():
        output += [f'/-- Complete nested source occurrences for `{name}`. -/',
                   f'def function{index} : List FlowOccurrence := [',
                   ',\n'.join('  ' + node for node in occurrences[name]), ']', '']
    output += ['/-- Every candidate retains its exact compiler function index. -/',
               'def candidates : List (Nat × List FlowOccurrence) := [',
               ',\n'.join(f'  ({i}, function{i})' for i in selected.values()), ']', '',
               f'end LeanVmSecurity.Recursion.Translation.Dsl.{namespace}', '']
    (MODULE.parent / f'{namespace}.lean').write_text('\n'.join(output))
    print(f'Imported {len(selected)} nested source-flow candidates from the pinned certificate.')


if __name__ == '__main__':
    main()
