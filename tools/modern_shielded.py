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


def cases(root):
    archive = {}
    with (root / 'fixtures/v7-shielded-state/factory.jsonl').open() as stream:
        for line in stream:
            row = json.loads(line)
            request = row['request']
            archive[(request['fixture'], tuple(request['messages']))] = row['result']

    def fixture(name, messages):
        return deepcopy(archive[(name, tuple(messages))])

    healthy = []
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
        healthy.append((pool, request, expected))
        yield pool + '-positive', deepcopy(request), deepcopy(expected)

        # Keep the original proof and signature bytes, but change the digest
        # actually sent to the first spend/action verifier. This is a controlled
        # primitive-boundary negative, not a purported valid transaction digest.
        changed = deepcopy(request)
        negative = deepcopy(expected)
        sig = (changed['bundle']['spends'][0] if pool == 'sapling'
               else changed['bundle']['actions'][0])['auth']
        sig['message'] = ('00' if sig['message'][:2] != '00' else '01') + sig['message'][2:]
        negative['bundle'] = deepcopy(changed['bundle'])
        call = next(c for c in negative['calls'] if c['role'] in ('spendSignature', 'actionSignature'))
        call['args']['message'] = sig['message']
        call['accepted'] = False
        yield pool + '-changed-message', changed, negative

    pool, request, expected = healthy[-1]
    unsupported = deepcopy(request)
    unsupported['revision'] = 'unselected'
    yield 'unselected-revision', unsupported, {'status': 'unsupported', 'stage': 'revision'}
    yield pool + '-continuation', deepcopy(request), deepcopy(expected)
