#!/usr/bin/env python3
"""Export untrusted finite loop occurrences with their complete lexical frame maps."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import gzip
import json
from pathlib import Path
import re
from guest_occurrence_data import bindings as encode_bindings, text, header

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / 'tests/fixtures/guest-translation'
MODULE = ROOT / 'LeanVmSecurity/Recursion/Guest/Translation/Dsl/LoopHints.lean'


def constant_bindings(values):
    """Retain original Const formals as exact source scalar and integer descriptors."""
    result = {}
    for name, source in values:
        match = re.fullmatch(r'\(\.(lit|gpow) (\d+)\)', source)
        assert match, source
        kind, number = match.groups()
        number = int(number)
        value = ({'kind': 'constant', 'limbs': [number % 2**64, number // 2**64, 0]}
                 if kind == 'lit' else {'kind': 'address', 'base': None, 'exponent': number, 'run': None})
        result[name] = {'integer': number if kind == 'lit' else None, 'value': value}
    return result


def main():
    """Retain every candidate loop header and every nested iteration-body destination."""
    functions = json.loads((FIXTURES / 'functions.json').read_text())[1:]
    selected = {f['name']: i for i, f in enumerate(functions) if f['name'].startswith('__loop')}
    instances = {}
    with gzip.open(FIXTURES / 'certificate.jsonl.gz', 'rt') as source:
        for row in source:
            event = json.loads(row)
            if event['kind'] == 'specialization':
                constants = constant_bindings(event['constants'])
                assert event['instance'] not in instances or instances[event['instance']] == constants
                instances[event['instance']] = constants
    headers, hints, state, stack = {}, {name: [] for name in selected}, {}, []
    constants, scopes = {}, []
    with gzip.open(FIXTURES / 'certificate.jsonl.gz', 'rt') as source:
        for row in source:
            event = json.loads(row)
            kind, name = event['kind'], event.get('function')
            if 'bindings' not in event:
                continue
            if kind == 'function':
                assert not stack
                state = {}
                assert not scopes
                constants = instances.get(name, {})
            for variable, value in event['bindings']:
                if value is None:
                    del state[variable]
                else:
                    state[variable] = value
            if kind == 'inline':
                scopes.append(constants)
                constants = constant_bindings(event['constants'])
            elif kind == 'inline_exit':
                constants = scopes.pop()
            if kind == 'enter':
                statement = event['source']
                tag, source_line = re.match(r'\(\.(\w+) (\d+)', statement).groups()
                variables = []
                if tag in ['let_', 'letHintWitness']:
                    variables = [json.loads(re.match(r'\(\.\w+ \d+ ("(?:[^"\\]|\\.)*")', statement)[1])]
                elif tag == 'letTuple':
                    variables = json.loads(re.match(r'\(\.letTuple \d+ (\[.*?\])', statement)[1])
                stack.append((event['id'], tag, int(source_line), variables, statement))
            elif kind == 'exit':
                ident, tag, source_line, variables, _ = stack.pop()
                assert ident == event['id']
                if name in selected and tag not in ['if_', 'unroll', 'for_', 'return_', 'callIfNe']:
                    hints[name].append([source_line] + encode_bindings([state[v] for v in variables]))
            elif kind == 'loop' and event['helper'] in selected:
                assert stack[-1][1] == 'for_'
                assert event['helper'] not in headers
                outer = dict(constants) | state
                headers[event['helper']] = (outer, stack[-1][4])
                instances[event['helper']] = dict(constants)
    assert not stack and headers.keys() == selected.keys()
    output = header('LoopHints')
    for name, index in selected.items():
        outer, statement = headers[name]
        names = sorted(outer)
        lexical = text(encode_bindings([outer[name] for name in names]))
        body = text([len(hints[name])] + [n for hint in hints[name] for n in hint])
        output += [f'/-- Exact lexical map, original statement and body destinations for `{name}`. -/',
                   f'def function{index} : OccurrenceData.LoopRecord :=',
                   f'  ⟨{index}, {json.dumps(names)}, {statement}, "{lexical}", "{body}"⟩', '']
    output += ['/-- Every helper must independently decode its complete compiler occurrence data. -/',
               'def candidates : OccurrenceData.LoopCorpus := ⟨[',
               ',\n'.join(f'  function{i}' for i in selected.values()), ']⟩', '',
               'end LeanVmSecurity.Recursion.Translation.Dsl.LoopHints', '']
    MODULE.write_text('\n'.join(output))
    print(f'Exported {len(selected)} finite loop candidates and {sum(map(len, hints.values()))} body destinations.')



if __name__ == '__main__':
    main()
