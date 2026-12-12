"""Independent Sapling statement clauses over explicitly supplied model operations.

This describes the relations, not the concrete cryptographic functions or a
verification result.  In particular a path operation may accept noncanonical
intermediate representations and output transmission bytes are not decoded.
"""

def _representative(n):
    return type(n) is int and 0 <= n < 1 << 252

def _value(n):
    return type(n) is int and 0 <= n < 1 << 64

def spend_clauses(public, witness, ops):
    w = witness
    if not (_value(w['value']) and all(_representative(w[k]) for k in ('rcm', 'rcv', 'alpha', 'nsk'))
            and len(w['path']) == 32
            and type(w['position']) is int and 0 <= w['position'] < 1 << 32):
        raise ValueError('Spend witness outside declared integer domains')
    return {
        'note': w['cm'] == ops.note(w['gd'], w['pkd'], w['value'], w['rcm']),
        'path': w['value'] == 0 or ops.path(ops.extract(w['cm']), w['position'], w['path'], public['anchor']),
        'value': public['cv'] == ops.value_commit(w['value'], w['rcv']),
        'gd_non_small': ops.non_small(w['gd']),
        'ak_non_small': ops.non_small(w['ak']),
        'nullifier': public['nullifier'] == ops.nullifier(ops.nk(w['nsk']), ops.mix(w['cm'], w['position'])),
        'authority': public['rk'] == ops.randomize(w['ak'], w['alpha']),
        'address': w['pkd'] == ops.transmission(w['gd'], ops.ivk(w['ak'], ops.nk(w['nsk']))),
    }

def output_clauses(public, witness, ops):
    w = witness
    if not (_value(w['value']) and all(_representative(w[k]) for k in ('rcm', 'rcv', 'esk'))
            and type(w['pkd_bytes']) is bytes and len(w['pkd_bytes']) == 32):
        raise ValueError('Output witness outside declared domains')
    return {
        'note': public['cmu'] == ops.extract(ops.output_note(w['gd'], w['pkd_bytes'], w['value'], w['rcm'])),
        'value': public['cv'] == ops.value_commit(w['value'], w['rcv']),
        'gd_non_small': ops.non_small(w['gd']),
        'ephemeral': public['epk'] == ops.ephemeral(w['gd'], w['esk']),
    }
