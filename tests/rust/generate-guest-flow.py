#!/usr/bin/env python3
"""Consume the pinned compiler certificate into untrusted nested source-flow occurrences."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import gzip
import json
from pathlib import Path
import re
from guest_occurrence_data import bindings, text, header

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / 'tests/fixtures/guest-translation'
DSL = ROOT / 'LeanVmSecurity/Recursion/Guest/Translation/Dsl'


def main():
    """Read existing exported events without running the compiler, VM or proof extraction."""
    functions = json.loads((FIXTURES / 'functions.json').read_text())[1:]
    selected = {f['name']: i for i, f in enumerate(functions)}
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
                elif tag == 'match_':
                    targets = re.match(r'\(\.match_ \d+ (\[.*?\])', statement)[1]
                    depth, begin = 0, 1
                    for position, char in enumerate(targets[1:-1], 1):
                        if char == '(':
                            depth += 1
                        elif char == ')':
                            depth -= 1
                        elif char == ',' and depth == 0:
                            target = targets[begin:position].strip()
                            match = re.fullmatch(r'\(\.var ("(?:[^"\\]|\\.)*")\)', target)
                            if match:
                                variables.append(json.loads(match[1]))
                            else:
                                assert target.startswith('(.index '), target
                            begin = position + 1
                    target = targets[begin:-1].strip()
                    match = re.fullmatch(r'\(\.var ("(?:[^"\\]|\\.)*")\)', target)
                    if match:
                        variables.append(json.loads(match[1]))
                    else:
                        assert not target or target.startswith('(.index '), target
                stack.append((event['id'], int(line), event['pc'], variables, []))
            elif kind == 'exit':
                ident, line, start, variables, children = stack.pop()
                assert ident == event['id']
                node = [line, start, event['pc']] + bindings([state[v] for v in variables])
                node += [len(children)] + [n for child in children for n in child]
                (stack[-1][4] if stack else occurrences[name]).append(node)
    assert not stack
    for namespace, keep in [('FlowHints', False), ('LoopFlowHints', True)]:
        retained = {name: index for name, index in selected.items() if name.startswith('__loop') == keep}
        output = header(namespace)
        for name, index in retained.items():
            data = text([len(occurrences[name])] + [n for node in occurrences[name] for n in node])
            output += [f'/-- Complete ordered occurrence transport for `{name}`. -/',
                       f'def function{index} : String := "{data}"', '']
        output += ['/-- Every compiler identity resolves to its complete independently decoded forest. -/',
                   'def candidates : OccurrenceData.FlowCorpus := ⟨[',
                   ',\n'.join(f'  ({index}, function{index})' for index in retained.values()), ']⟩', '',
                   f'end LeanVmSecurity.Recursion.Translation.Dsl.{namespace}', '']
        (DSL / f'{namespace}.lean').write_text('\n'.join(output))
        print(f'Imported {len(retained)} nested source-flow candidates from the pinned certificate.')


if __name__ == '__main__':
    main()
