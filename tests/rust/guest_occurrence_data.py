"""Numeric transport for untrusted compiler occurrence descriptors."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.


def optional(value):
    """Retain absent values independently from a present zero."""
    return [0 if value is None else value + 1]


def binding(value):
    """Encode exact compiler integer metadata and physical location fields."""
    loc = value['value']
    prefix = optional(value['integer'])
    if loc['kind'] == 'scalar':
        return prefix + [0, loc['offset']]
    if loc['kind'] == 'stack':
        return prefix + [1, loc['offset'], loc['size']]
    if loc['kind'] == 'constant':
        return prefix + [2] + loc['limbs']
    assert loc['kind'] == 'address'
    run = [0] if loc['run'] is None else [1] + loc['run']
    return prefix + [3] + optional(loc['base']) + [loc['exponent']] + run


def bindings(values):
    """Retain tuple order and every descriptor."""
    return [len(values)] + [n for value in values for n in binding(value)]


def text(values):
    """Use one canonical numeric token separator without a trailing delimiter."""
    return ' '.join(map(str, values))


def header(namespace):
    """Generated transports share a small decoder dependency."""
    return ['/-', 'Copyright (c) 2026 zkSecurity.',
            'Released under Apache 2.0 license as described in the file LICENSE.', '-/', 'module', '',
            'public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.OccurrenceData', '',
            '/-! Untrusted numeric compiler certificates retain every exported source occurrence. -/', '',
            'set_option maxRecDepth 16384', '@[expose] public section',
            f'namespace LeanVmSecurity.Recursion.Translation.Dsl.{namespace}', '']
