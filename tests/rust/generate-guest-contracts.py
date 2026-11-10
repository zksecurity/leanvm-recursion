#!/usr/bin/env python3
"""Consume pinned specialization certificates without compiling or running guest proofs."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / 'tests/fixtures/guest-translation'
OUTPUT = ROOT / 'LeanVmSecurity/Recursion/Guest/Translation/Dsl/ContractHints.lean'


def main():
    """Retain every ordinary function's exact original template and advised Const substitutions."""
    functions = json.loads((FIXTURES / 'functions.json').read_text())[1:]
    instances = {}
    with gzip.open(FIXTURES / 'certificate.jsonl.gz', 'rt') as source:
        for line in source:
            event = json.loads(line)
            if event['kind'] != 'specialization':
                continue
            value = (event['callee'], event['constants'])
            if event['instance'] in instances:
                assert instances[event['instance']] == value
            instances[event['instance']] = value
    output = ['/-', 'Copyright (c) 2026 zkSecurity.',
              'Released under Apache 2.0 license as described in the file LICENSE.', '-/', 'module', '',
              'public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Ast', '',
              '/-! Exact untrusted template and Const hints consumed from the pinned compiler certificate. -/', '',
              '@[expose] public section',
              'namespace LeanVmSecurity.Recursion.Translation.Dsl.ContractHints', '',
              '/-- Every ordinary function retains its compiler index, original template and complete Const tuple. -/',
              'def candidates : List (Nat × String × List (String × Expr)) := [']
    rows = []
    for index, function in enumerate(functions):
        name = function['name']
        if name.startswith('__loop'):
            continue
        template, constants = instances.get(name, (name, []))
        bindings = ', '.join(f'({json.dumps(key)}, {value})' for key, value in constants)
        rows.append(f'  ({index}, {json.dumps(template)}, [{bindings}])')
    output += [',\n'.join(rows), ']', '',
               'end LeanVmSecurity.Recursion.Translation.Dsl.ContractHints', '']
    OUTPUT.write_text('\n'.join(output))
    print(f'Imported {len(rows)} complete function/template/Const hints from the pinned certificate.')


if __name__ == '__main__':
    main()
