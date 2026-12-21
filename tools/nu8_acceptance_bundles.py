"""Original-occurrence V5/V6 native authorization argument reconstruction."""
import orchard_action_reference as action
import sapling_reference as sapling
import zip244_reference as zip244
import zip229_reference as zip229
from nu8_acceptance_projection import BRANCH


def _previous(tx, lib, spent):
    if type(spent) is not list:
        raise ValueError('spent')
    ordinary = lib.classification(tx) == 'ordinary'
    inputs = tx.inputs if ordinary else ()
    if len(spent) != len(inputs):
        raise ValueError('spent count')
    result = []
    for item, coin in zip(inputs, spent, strict=True):
        if coin['kind'] != 'legacy':
            raise ValueError('spent kind')
        if (coin['hash'] != item.outpoint[:32].hex() or
                coin['index'] != str(int.from_bytes(item.outpoint[32:], 'little'))):
            raise ValueError('spent outpoint')
        result.append({'value': int(coin['value']), 'scriptPubKey': coin['script']})
    return result


def legacy_plan(tx, version, pool, spent):
    """Return the complete ordered authorization plan for one present old pool.

    ``tx`` is the exact transaction occurrence, and ``spent`` is its ordered
    resolved typed-coin list. Native primitive outcomes remain external premises.
    """
    if type(tx) is not bytes or type(version) is not int or version not in (5, 6):
        raise ValueError('transaction version')
    if pool not in ('sapling', 'orchard', 'ironwood') or (version == 5 and pool == 'ironwood'):
        raise ValueError('pool')
    lib = zip244 if version == 5 else zip229
    parsed = lib.parse(tx)
    if parsed.stop != len(tx):
        raise ValueError('transaction extent')
    if int.from_bytes(parsed.branch, 'little') != BRANCH:
        raise ValueError('branchId')
    previous = _previous(parsed, lib, spent)
    message = lib.signature_tree(parsed, {'target': 'shielded', 'inputIndex': None,
                                          'hashType': None, 'previousOutputs': previous})['digest']
    calls = []

    def proof(role, index, instances, data):
        calls.append({'role': role, 'index': index, 'args': {'kind': 'proof', 'instances': instances, 'proof': data.hex()}, 'accepted': True})

    def signature(role, index, key, value):
        calls.append({'role': role, 'index': index, 'args': {'kind': 'signature', 'key': key, **value}, 'accepted': True})

    def auth(raw):
        return {'message': message, 'signature': raw.hex()}

    if pool == 'sapling':
        if not parsed.sapling_spends and not parsed.sapling_outputs:
            raise ValueError('absent sapling')
        balance = int.from_bytes(parsed.sapling_value_balance, 'little', signed=True)
        anchor = parsed.sapling_anchor
        spends, outputs = [], []
        for i, row in enumerate(parsed.sapling_spends):
            a = auth(row.spend_auth_sig)
            spends.append({'cv': row.cv.hex(), 'nf': row.nullifier.hex(), 'rk': row.rk.hex(), 'proof': row.proof.hex(), 'auth': a})
            proof('spendProof', i, [sapling.spend_inputs(row.cv, row.rk, anchor, row.nullifier)], row.proof)
            signature('spendSignature', i, row.rk.hex(), a)
        for i, row in enumerate(parsed.sapling_outputs):
            outputs.append({'cv': row.cv.hex(), 'cmu': row.cmu.hex(), 'epk': row.ephemeral_key.hex(), 'proof': row.proof.hex()})
            proof('outputProof', i, [sapling.output_inputs(row.cv, row.cmu, row.ephemeral_key)], row.proof)
        binding = auth(parsed.sapling_binding_sig)
        key = sapling.binding_key([sapling.point(x.cv) for x in parsed.sapling_spends],
                                  [sapling.point(x.cv) for x in parsed.sapling_outputs], balance)
        bundle = {'balance': balance, 'anchor': anchor.hex() if anchor is not None else None,
                  'spends': spends, 'outputs': outputs, 'binding': binding}
        revision = 'Sapling'
    else:
        if version == 5:
            actions, flags, balance_raw, anchor, data, binding_raw = (parsed.orchard_actions, parsed.orchard_flags,
                parsed.orchard_value_balance, parsed.orchard_anchor, parsed.orchard_proof, parsed.orchard_binding_sig)
        else:
            component = getattr(parsed, pool)
            actions, flags, balance_raw, anchor, data, binding_raw = (component.actions, component.flags,
                component.value_balance, component.anchor, component.proof, component.binding_sig)
        if not actions:
            raise ValueError('absent ' + pool)
        flags = flags[0]
        if not flags & 3 or flags & ~(3 if pool == 'orchard' else 7):
            raise ValueError('flags')
        balance = int.from_bytes(balance_raw, 'little', signed=True)
        av = action._base(anchor, 'anchor')
        instances, commitments, rows = [], [], []
        for row in actions:
            cv = action._point(row.cv, 'cv', identity=True)
            rk = action._point(row.rk, 'rk')
            action._point(row.ephemeral_key, 'epk')
            commitments.append(cv)
            fields = (av, *(cv or (0, 0)), action._base(row.nullifier, 'nf'), *rk,
                      action._base(row.cmx, 'cmx'), flags & 1, (flags >> 1) & 1, 1 - ((flags >> 2) & 1))
            instances.append([action._field_hex(x) for x in fields])
            rows.append({'cv': row.cv.hex(), 'nf': row.nullifier.hex(), 'rk': row.rk.hex(),
                         'cmx': row.cmx.hex(), 'epk': row.ephemeral_key.hex(), 'auth': auth(row.spend_auth_sig)})
        proof('aggregateProof', None, instances, data)
        for i, row in enumerate(rows):
            signature('actionSignature', i, row['rk'], row['auth'])
        binding = auth(binding_raw)
        key = action.binding_key(commitments, balance)
        bundle = {'balance': balance, 'anchor': anchor.hex(), 'flags': flags,
                  'actions': rows, 'proof': data.hex(), 'binding': binding}
        revision = 'PostNu6_3'
    signature('binding', None, key, binding)
    return {'pool': pool, 'revision': revision, 'bundle': bundle, 'calls': calls}
