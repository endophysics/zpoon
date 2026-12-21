"""Experimental V7 shielded primitive conformance, not transaction validation.

The archived, deterministic nonproduction fixtures supply real proofs and
signatures. The existing independently authored V7 byte parser and digest and
curve projections reconstruct verifier inputs from the original envelope and
ordered spent coins; expectations do not use the modern candidate. The native
adapter accepts these projections rather than parsing the envelope itself. The
echoed source_context records the original bytes and ordered coins as canonical
JSON strings, but is not consumed by the verifier. Thus this tests the primitive
boundary, not native transaction-to-digest derivation, chain state, consensus
acceptance, or public-chain provenance. Both sides share
SDK cryptographic primitives with the original fixture producer. Proof instance
projections describe values constructed at the API boundary, not observations
inside the proving-system implementation. Revision PostNu6_3 is the Orchard
circuit revision used for both Orchard and Ironwood; pool-specific flags remain
separate. No proof generation or fixture success flags are used.
"""
from copy import deepcopy
import json

import v7_authorization_cases as source
import v7_authorization_reference as reference


# Selection is by verification site, not by the total number of failures.
# The aggregate verifier has one receipt and two distinct instance rows.
SAPLING = (('spendProof', 0), ('spendSignature', 0), ('spendProof', 1),
           ('spendSignature', 1), ('outputProof', 0), ('outputProof', 1), ('binding', None))
PROTOCOL = (('aggregateProof', None), ('actionSignature', 0), ('actionSignature', 1), ('binding', None))
ROLES = {'sapling': SAPLING, 'orchard': PROTOCOL, 'ironwood': PROTOCOL}


def _cells(pool):
    for role, index in ROLES[pool]:
        if role == 'aggregateProof':
            for site in (0, 1):
                yield f'{pool}-aggregate-{site}', role, index, site
        elif role == 'binding':
            yield pool + '-binding', role, index, None
        elif role.endswith('Signature'):
            yield pool + ('-changed-message' if index == 0 else '-later-message'), role, index, index
        else:
            yield f'{pool}-{role}-{index}', role, index, index


def _negative(request, expected, role, index, site):
    changed, negative = deepcopy(request), deepcopy(expected)
    bundle = changed['bundle']
    call, = (c for c in negative['calls'] if (c['role'], c['index']) == (role, index))
    args = call['args']
    # Preserve the exact proof and signature encodings. Each replacement field is
    # already canonical in the other site; no key, balance or context changes.
    if role == 'spendProof':
        items = bundle['spends']
        items[site]['nf'] = items[1-site]['nf']
        n = int.from_bytes(bytes.fromhex(items[site]['nf']), 'little')
        args['instances'][0][5:] = [x.to_bytes(32, 'little').hex() for x in (n & ((1 << 254) - 1), n >> 254)]
    elif role == 'outputProof':
        items = bundle['outputs']
        args['instances'][0][4] = items[site]['cmu'] = items[1-site]['cmu']
    elif role == 'aggregateProof':
        items = bundle['actions']
        args['instances'][site][6] = items[site]['cmx'] = items[1-site]['cmx']
    else:
        if role == 'binding':
            sig = bundle['binding']
        else:
            sig = bundle['spends' if role == 'spendSignature' else 'actions'][site]['auth']
        msg = sig['message']
        args['message'] = sig['message'] = ('00' if msg[:2] != '00' else '01') + msg[2:]
    call['accepted'] = False
    negative['bundle'] = deepcopy(bundle)
    return changed, negative


def validate(rows):
    """Require the exact site failure surrounded by unchanged successful checks."""
    selected = [(r, result) for r, result in rows if r['op'] == 'shielded']
    names = [r['id'] for r, _ in selected]
    required = []
    for pool in ROLES:
        required += [pool + '-positive', *(name for name, *_ in _cells(pool))]
        if pool == 'ironwood':
            required.append('unselected-revision')
        required.append(pool + '-continuation')
    if names != ['shielded/' + name for name in required]:
        raise ValueError('missing, replaced or reordered shielded role witness')
    table = {r['id'][9:]: (r['input'], result) for r, result in selected}
    for pool, sites in ROLES.items():
        request, healthy = table[pool + '-positive']
        if (healthy.get('status') != 'ok' or request['pool'] != pool
                or request['revision'] != ('Sapling' if pool == 'sapling' else 'PostNu6_3')
                or any(healthy.get(k) != v for k, v in request.items())
                or tuple((c['role'], c['index']) for c in healthy['calls']) != sites
                or not all(c['accepted'] is True for c in healthy['calls'])
                or table[pool + '-continuation'] != (request, healthy)):
            raise ValueError(f'{pool}: missing healthy positive or recovery')
        for name, role, index, site in _cells(pool):
            sent, got = table[name]
            if got.get('status') != 'ok' or sent == request:
                raise ValueError(f'{name}: did not reach a changed verification input')
            failures = [(c['role'], c['index']) for c in got['calls'] if c['accepted'] is False]
            if failures != [(role, index)] or (sent, got) != _negative(request, healthy, role, index, site):
                raise ValueError(f'{name}: isolated failing role or consumed argument changed')


def cases(root):
    archive = {}
    with (root / 'fixtures/v7-shielded-state/factory.jsonl').open() as stream:
        for line in stream:
            row = json.loads(line)
            request = row['request']
            archive[(request['fixture'], tuple(request['messages']))] = row['result']

    def fixture(name, messages):
        return deepcopy(archive[(name, tuple(messages))])

    for pool, typ in (('sapling', 2), ('orchard', 3), ('ironwood', 4)):
        transaction, ordinal = source._make(fixture, {typ: pool})
        plan, = reference.inventory(transaction, ordinal)
        bundle = plan['bundle']
        original = transaction['transactions'][ordinal]['source']
        context = {**original, 'epoch': transaction['epoch'],
                   'spent_coins': [json.dumps(e['coin'], sort_keys=True, separators=(',', ':'))
                                   for e in transaction['entries']]}
        request = {'pool': pool, 'revision': plan['revision'], 'bundle': bundle,
                   'source_context': context}
        calls = plan['calls']
        expected = {'status': 'ok', **request, 'derived': calls[-1]['args']['key'],
                    'calls': calls}
        yield pool + '-positive', request, expected
        for name, role, index, site in _cells(pool):
            yield name, *_negative(request, expected, role, index, site)
        if pool == 'ironwood':
            unsupported = dict(request, revision='unselected')
            yield 'unselected-revision', unsupported, {'status': 'unsupported', 'stage': 'revision'}
        yield pool + '-continuation', deepcopy(request), deepcopy(expected)
