"""Ordered expansion of the pinned execution verifier's absorb/squeeze table."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
from collections import Counter


def compare(metadata, records):
    cursor = 0
    rows = []

    def take(row, op, count, typed, typed_count=None, tag=None):
        nonlocal cursor
        events = records[cursor:cursor + count]
        assert len(events) == count, (row, count, cursor)
        for i, event in enumerate(events):
            assert event['op'] == op, (row, i, event)
            if tag is not None:
                assert event['tag'] == tag, (row, event)
            event.update(row=row, item=i, typed=typed)
        rows.append({'row':row, 'op':op, 'count':count, 'tag':tag,
                     'typed':typed, 'typed_count':typed_count, 'record_start':cursor})
        cursor += count
        return events

    def absorb(row, count, typed='same encoding', typed_count=None, tag=1):
        return take(row, 'absorb', count, typed, count if typed_count is None else typed_count, tag)

    def squeeze(row, count=1, typed='same draw shape'):
        return take(row, 'squeeze', count, typed, count)

    def polynomial(row, degree, kind='plain', typed=None, typed_count=None):
        if typed is None:
            typed = f'different encoding: full {degree + 1}-coefficient vector'
        sent = absorb(row, degree, typed, degree + 1 if typed_count is None else typed_count)
        expanded = take(row + '.decoded', 'polynomial', 1, 'derived; not absorbed', 0)[0]['coefficients']
        assert len(expanded) == degree + 1
        assert [event['value'] for event in sent] == [v for i, v in enumerate(expanded) if i != (0 if kind == 'cofactor' else 1)], row
        return expanded

    take('seed', 'seed', 1, 'same canonical 16-column program bytes and seed layout', 1)
    absorb('setup.memory', 1)
    absorb('setup.rows', 6)
    absorb('setup.rate', 1)
    assert [event['value'] for event in records[1:9]] == [[value, 0, 0] for value in [metadata['memory_log']] + metadata['table_rows'] + [metadata['rate']]]
    absorb('initial.root', 2)
    squeeze('bus.alpha', 4)
    squeeze('bus.beta')
    absorb('bus.roots', 2)
    remaining = metadata['bus_depth']
    used = 0
    layer = 0
    while remaining:
        step = 1 if remaining % 2 else 2
        squeeze(f'bus.layer{layer}.lambda')
        for i in range(used):
            polynomial(f'bus.layer{layer}.round{i}', 2 ** step, 'cofactor',
                       'same cofactor tail; constant decoded with equality coordinate', 2 ** step)
            squeeze(f'bus.layer{layer}.round{i}.challenge')
        absorb(f'bus.layer{layer}.children', 3 * 2 ** step)
        squeeze(f'bus.layer{layer}.interpolation', step)
        used += step
        remaining -= step
        layer += 1
    absorb('bus.memory', 3)
    absorb('bus.memory_final', 1)
    absorb('bus.bytecode_final', 1)
    squeeze('table.xi')
    for i in range(max(metadata['table_heights'])):
        polynomial(f'table.round{i}', 3, typed='same compressed cubic (c0,c2,c3)')
        rows[-2]['typed_count'] = 3
        squeeze(f'table.round{i}.challenge')
    for t, width in enumerate(metadata['widths']):
        absorb(f'table.values{t}', width)
    squeeze('public_input.challenge')
    squeeze('keccak.segment')
    squeeze('keccak.lanes', 5)
    absorb('keccak.middle', 1)
    for layer in range(12):
        absorb(f'keccak.layer{layer}.product', 47)
        squeeze(f'keccak.layer{layer}.product_point')
        for i in range(metadata['keccak_p'] + 1):
            polynomial(f'keccak.layer{layer}.pack{i}', 2, 'cofactor',
                       'different encoding: 2 cofactor scalars versus 4 full cubic coefficients including equality factor')
            rows[-2]['typed_count'] = 4
            squeeze(f'keccak.layer{layer}.pack{i}.challenge')
        for i in range(11):
            polynomial(f'keccak.layer{layer}.position{i}', 3)
            squeeze(f'keccak.layer{layer}.position{i}.challenge')
        absorb(f'keccak.layer{layer}.evaluations', 3)
        squeeze(f'keccak.layer{layer}.beta')
    for name, count in [('output_slot', 6), ('input_low', 4), ('input_slot', 6)]:
        for i in range(count):
            polynomial(f'keccak.{name}{i}', 2)
            squeeze(f'keccak.{name}{i}.challenge')
        if name == 'output_slot':
            absorb('keccak.output_word', 1)
    absorb('keccak.slices', 64)
    squeeze('ring_switch', 6)
    squeeze('stack.batch')
    polynomial('whir.initial', 2, typed='same compressed quadratic (c0,c2)', typed_count=2)
    n = metadata['stack_log']
    for level, (fold, rate, queries) in enumerate(zip(metadata['folds'], metadata['rates'], metadata['queries'])):
        n -= fold
        last = level + 1 == len(metadata['folds'])
        for i in range(fold):
            squeeze(f'whir.level{level}.fold{i}.challenge')
            polynomial(f'whir.level{level}.after_fold{i}', 2,
                       typed='same residual lookahead; retained by causal projection' if i + 1 == fold else 'same compressed quadratic (c0,c2)', typed_count=2)
        if last:
            absorb(f'whir.level{level}.residual', 2 ** n)
        else:
            absorb(f'whir.level{level}.root', 2)
            squeeze(f'whir.level{level}.ood_point', n)
            absorb(f'whir.level{level}.ood_value', 1)
            polynomial(f'whir.level{level}.ood_intro', 2, typed='same separate OOD intro before grinding', typed_count=2)
        absorb(f'whir.level{level}.nonce', 1, tag=4)
        squeeze(f'whir.level{level}.grinding', typed='same discarded squeeze; not a challenge rank')
        depth = n + rate
        samples = squeeze(f'whir.level{level}.queries', (queries + 192 // depth - 1) // (192 // depth))
        squeeze(f'whir.level{level}.lambda')
        opening = take(f'whir.level{level}.merkle', 'merkle', 1,
                       'same restored initial leaf with checked live-row width' if level == 0 else 'same shape', 0)[0]
        bits = [sum(limb << (64 * j) for j, limb in enumerate(event['value'])) for event in samples]
        decoded = [(value >> (i * depth)) % 2 ** depth for value in bits for i in range(192 // depth)][:queries]
        assert decoded == opening['queries'], level
        opening['typed_query_window_decoder_agrees'] = True
        assert opening['height'] == depth and len(opening['queries']) == queries
        assert opening['leaf_words'] == (1 if level == 0 else 3) * 2 ** fold
        assert opening['row_words'] == ((metadata['placed'] + 2 ** n - 1) // 2 ** n if level == 0 else opening['leaf_words'])
        polynomial(f'whir.level{level}.query_intro', 2, typed='same query intro after lambda; combined pair projected without absorption', typed_count=2)
        if last:
            for i in range(n):
                squeeze(f'whir.closing{i}.challenge')
                if i + 1 < n:
                    polynomial(f'whir.closing{i + 1}', 2, typed='same compressed quadratic (c0,c2)', typed_count=2)
    assert cursor == len(records), (cursor, len(records))
    counts = Counter(event['op'] for event in records)
    assert counts['absorb'] == 1886, counts
    return rows, dict(counts)
