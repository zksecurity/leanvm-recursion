#!/usr/bin/env python3
"""Join generated GKR, PCS and program-loader C control-flow loop sites with measured function instructions."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import collections
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TOKEN = re.compile(r'//[^\n]*|/\*[\s\S]*?\*/|^[ \t]*\#[^\n]*|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_]\w*|\d+|[^\s]', re.M)
CALL = re.compile(r'\b(lean_box_uint64|lean_alloc_ctor|lean_apply_\w+|lean_nat_\w+|lean_array_\w+)\s*\(')
CATEGORIES = ['box_uint64', 'alloc_ctor', 'apply', 'nat', 'boxed_array']


def category(name):
    """Classify runtime API sites without treating every Nat operation as an allocation."""
    if name == 'lean_box_uint64': return 'box_uint64'
    if name == 'lean_alloc_ctor': return 'alloc_ctor'
    if name.startswith('lean_apply_'): return 'apply'
    if name.startswith('lean_nat_'): return 'nat'
    return 'boxed_array'


class Flow:
    """Parse emitted C statements and construct a continuation-based control-flow graph."""
    def __init__(self, source):
        self.source = source
        self.tokens = [(m.group(), m.start(), m.end()) for m in TOKEN.finditer(source)
                       if not m.group().startswith(('//', '/*', '#'))]
        self.pos = 0
        self.nodes = []
        self.edges = collections.defaultdict(set)
        self.labels = {}
        self.gotos = []

    def peek(self, offset=0):
        """Read one lexical token without changing the parser position."""
        p = self.pos + offset
        return self.tokens[p][0] if p < len(self.tokens) else ''

    def pop(self, expected=None):
        """Consume a token, rejecting unsupported or malformed generated C."""
        value = self.peek()
        if not value or expected is not None and value != expected:
            raise ValueError((expected, value, self.pos))
        self.pos += 1
        return value

    def enclosed(self, opening='(', closing=')'):
        """Retain an entire balanced expression, including GNU statement expressions."""
        start = self.tokens[self.pos][1]
        self.pop(opening)
        depth = 1
        while depth:
            value = self.pop()
            depth += (value == opening) - (value == closing)
        return self.source[start:self.tokens[self.pos-1][2]]

    def statement(self):
        """Parse blocks, generated branches, labels, gotos and ordinary C loops."""
        value = self.peek()
        if value == '{':
            self.pop(); out = []
            while self.peek() != '}': out.append(self.statement())
            self.pop('}'); return ('seq', out)
        if value == 'if':
            self.pop(); condition = self.enclosed(); yes = self.statement(); no = ('seq', [])
            if self.peek() == 'else': self.pop(); no = self.statement()
            return ('if', condition, yes, no)
        if value == 'switch':
            self.pop(); return ('switch', self.enclosed(), self.statement())
        if value in ['while', 'for']:
            self.pop(); header = self.enclosed()[1:-1]
            if value == 'while': return ('while', header, self.statement())
            parts = header.split(';')
            if len(parts) != 3: raise ValueError('Unsupported for header: ' + header)
            return ('for', *parts, self.statement())
        if value == 'do':
            self.pop(); body = self.statement(); self.pop('while'); condition = self.enclosed(); self.pop(';')
            return ('do', condition, body)
        if value in ['case', 'default']:
            start = self.tokens[self.pos][1]
            while self.pop() != ':': pass
            return ('case', self.source[start:self.tokens[self.pos-1][2]])
        if self.peek(1) == ':':
            self.pop(); self.pop(':'); return ('label', value)
        start = self.tokens[self.pos][1]
        depth = 0
        while True:
            t = self.pop()
            depth += t in ['(', '[', '{']
            depth -= t in [')', ']', '}']
            if t == ';' and depth == 0: break
        text = self.source[start:self.tokens[self.pos-1][2]]
        if value == 'goto': return ('goto', text, text.split()[1].rstrip(';'))
        if value in ['return', 'break', 'continue']: return (value, text)
        return ('raw', text)

    def node(self, text, targets=()):
        """Create one executable statement or branch condition."""
        n = len(self.nodes); self.nodes.append(text); self.edges[n].update(x for x in targets if x is not None)
        return n

    def build(self, ast, after=None, stop=None, again=None, cases=None):
        """Connect statements while keeping exits outside backward-edge components."""
        kind, *xs = ast
        if kind == 'seq':
            for child in reversed(xs[0]): after = self.build(child, after, stop, again, cases)
            return after
        if kind == 'if':
            return self.node(xs[0], [self.build(xs[1], after, stop, again, cases),
                                    self.build(xs[2], after, stop, again, cases)])
        if kind == 'switch':
            targets = []; self.build(xs[1], after, after, again, targets)
            # A switch without a default may pass directly to its successor.
            return self.node(xs[0], targets + ([] if any(self.nodes[n].startswith('default') for n in targets) else [after]))
        if kind in ['while', 'for', 'do']:
            initial, condition, increment, body = ('', xs[0], '', xs[1]) if kind != 'for' else xs
            test = self.node(condition)
            step = self.node(increment, [test]) if increment else test
            entry = self.build(body, step, after, step, cases)
            self.edges[test].update(x for x in [entry, after] if x is not None)
            entry = entry if kind == 'do' else test
            return self.node(initial, [entry]) if initial else entry
        if kind == 'goto':
            n = self.node(xs[0]); self.gotos.append((n, xs[1])); return n
        if kind == 'return': return self.node(xs[0])
        if kind == 'break': return self.node(xs[0], [stop])
        if kind == 'continue': return self.node(xs[0], [again])
        if kind in ['label', 'case']:
            n = self.node(xs[0], [after])
            if kind == 'label': self.labels[xs[0]] = n
            else:
                if cases is None: raise ValueError('Case outside switch')
                cases.append(n)
            return n
        return self.node(xs[0], [after])

    def analyze(self):
        """Identify reachable cyclic strongly connected components, excluding exit branches."""
        entry = self.build(self.statement())
        if self.pos != len(self.tokens): raise ValueError('Unparsed C tokens')
        for node, label in self.gotos: self.edges[node].add(self.labels[label])
        seen, order = set(), []
        stack = [(entry, False)] if entry is not None else []
        while stack:
            n, done = stack.pop()
            if done: order.append(n); continue
            if n in seen: continue
            seen.add(n); stack.append((n, True))
            stack.extend((t, False) for t in self.edges[n] if t not in seen)
        reverse = collections.defaultdict(set)
        for n in seen:
            for t in self.edges[n]: reverse[t].add(n)
        assigned, loops = set(), set()
        for n in reversed(order):
            if n in assigned: continue
            component, todo = set(), [n]
            while todo:
                p = todo.pop()
                if p in assigned: continue
                assigned.add(p); component.add(p); todo.extend(reverse[p] - assigned)
            if len(component) > 1 or n in self.edges[n]: loops.update(component)
        total = collections.Counter(); repeated = collections.Counter(); sites = []
        for n in seen:
            for match in CALL.finditer(self.nodes[n]):
                key = category(match[1]); total[key] += 1
                if n in loops: repeated[key] += 1
                sites.append(dict(api=match[1], category=key, in_loop=n in loops, statement=self.nodes[n].strip()))
        return dict(total={k:total[k] for k in CATEGORIES}, loops={k:repeated[k] for k in CATEGORIES}, sites=sites)


def functions(source):
    """Extract emitted function bodies with balanced braces rather than delimiter guesses."""
    starts = re.compile(r'^(?:LEAN_EXPORT |static )[^;\n]*?\b(\w+)\([^;\n]*\)\s*\{', re.M)
    for match in starts.finditer(source):
        start = source.index('{', match.start(), match.end()); depth = 0
        for token in TOKEN.finditer(source, start):
            depth += token.group() == '{'; depth -= token.group() == '}'
            if depth == 0:
                yield match[1], source[start:token.end()], source.count('\n', 0, start)+1
                break
        else: raise ValueError('Unterminated function: ' + match[1])


def main():
    """Count emitted GKR, PCS and program-loader functions and rank the joined instruction measurements."""
    if len(sys.argv) != 3: raise SystemExit('Usage: scripts/census-gkr-c.py FUNCTIONS.json OUTPUT.json')
    profile_path, output = map(Path, sys.argv[1:]); profile = json.loads(profile_path.read_text())
    measured = {name: dict(row) for name, row in profile['runs']['lean']['results'].items()}
    excluded = {}
    for name, row in measured.items():
        # The complete driver also checks an independent dense-lane implementation.
        if name.endswith('_PcsNative_foldRoundNative'):
            replay = sum(value for stack, value in row.get('stacks', {}).items()
                         if '_PcsNative_laneRounds /' in stack)
            if replay:
                excluded[name] = dict(instructions=replay, raw_calls=row['calls'])
                row['instructions'] -= replay
                row['calls'] = None  # Stack aggregates do not retain per-stack call counts.
    rows, hashes = [], {}
    paths = [path for directory in ['Prover/Keccak', 'Prover/Bus', 'Commit']
             for path in sorted((ROOT / '.lake/build/ir/LeanVmSecurity' / directory).glob('*.c'))]
    paths.append(ROOT / '.lake/build/ir/bench/CommitSetup.c')
    if all('_Pcs' in name for name in measured):
        paths = []
    paths.extend(sorted((ROOT / '.lake/build/ir/LeanVmSecurity/Prover').glob('Pcs*.c')))
    shared = ROOT / '.lake/packages/CompStark'
    paths.extend(sorted((shared / '.lake/build/ir/CompStark/Pcs').glob('*.c')))
    for path in paths:
        # Stale generated files for deleted modules are not production source.
        owner = shared if path.is_relative_to(shared) else ROOT
        source_path = owner / path.relative_to(owner / '.lake/build/ir').with_suffix('.lean')
        if not source_path.exists(): continue
        source = path.read_text(); hashes[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
        for name, body, line in functions(source):
            stats = Flow(body).analyze()
            counts = measured.get(name)
            rows.append(dict(function=name, file=str(path.relative_to(ROOT)), line=line,
                             instructions=counts['instructions'] if counts else None,
                             calls=counts['calls'] if counts else None,
                             callees=sorted(set(re.findall(r'\b((?:_init_)?lp_\w+)\b', body))), **stats))
    indexed = {r['function']:r for r in rows}
    for root in rows:
        if root['instructions'] is None: continue
        seen, todo = set(), [(root['function'], 0)]
        while todo:
            name, distance = todo.pop(0)
            if name in seen or name not in indexed: continue
            seen.add(name); row = indexed[name]; todo.extend((callee, distance + 1) for callee in row['callees'])
            row.setdefault('measured_ancestors', {})[root['function']] = distance
        root['reachable_loop_sites'] = {category: sum(indexed[name]['loops'][category] for name in seen) for category in CATEGORIES}
    for row in rows:
        ancestors = row.get('measured_ancestors', {})
        nearest = min(ancestors.values(), default=0)
        contexts = [name for name, distance in ancestors.items() if distance == nearest]
        row['ranking_instructions'] = row['instructions'] if row['instructions'] is not None else max((measured[n]['instructions'] for n in contexts), default=0)
        row['ranking_contexts'] = contexts
    rows = [r for r in rows if r['instructions'] is not None or r.get('measured_ancestors')]
    rows.sort(key=lambda r:(r['ranking_instructions'],sum(r['loops'].values())), reverse=True)
    report = dict(head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
                  method='Static runtime API call sites in reachable cyclic CFG components. Exit-only branches are excluded. Counts are not dynamic allocations; inclusive instruction rows overlap. Unmeasured callees are ranked by their nearest measured caller contexts, not assigned an own instruction estimate. Reachable-loop totals count each emitted function once and are static call-graph counts, not dynamic allocation counts.',
                  excluded_dense_lane_replay=excluded,
                  profile=str(profile_path), profile_sha256=hashlib.sha256(profile_path.read_bytes()).hexdigest(),
                  generated_c_sha256=hashes, functions=rows)
    output.write_text(json.dumps(report,indent=2)+'\n')
    print('| Function | Instructions M | box | ctor | apply | Nat | boxed array |')
    print('| --- | ---: | ---: | ---: | ---: | ---: | ---: |')
    for row in (r for r in rows if r['instructions'] is not None or any(r['loops'].values())):
        count = f"{row['instructions']/1e6:.3f}" if row['instructions'] is not None else f"context {row['ranking_instructions']/1e6:.3f}"
        print(f"| {row['function'].split('_Prover_')[-1]} | {count} | " + ' | '.join(str(row['loops'][k]) for k in CATEGORIES) + ' |')


if __name__ == '__main__': main()
