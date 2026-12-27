"""Independent, stage-specific counterexamples to wrong GroupHash interpretations."""
from hashlib import blake2s

import vectors as v


def changed(fault, row, stage, good, bad):
    v.require(good != bad, fault + ': not a separating input')
    return dict(fault=fault, id=row, stage=stage, legitimate=good, changed=bad)


def observations(data):
    requests = {q['id']: q for q in v.cases(data)}
    literal = v.selected_rows(data)
    witness = requests['binary-zero']
    d, m = bytes.fromhex(witness['domain']), bytes.fromhex(witness['message'])
    observed = v.expect(witness, data, literal, 'lean')['attempts'][0]
    tag = m + b'\0'
    for fault in ('decoded-beacon', 'suffix-beacon', 'personalization-in-message', 'blake2b-256'):
        bad = v.hash_stage(d, tag, fault)
        yield changed(fault, witness['id'], 'digest', observed['digest'], bad['digest'])
    # BLAKE2s parameters select the output width before compression; a
    # 31-byte profile with a padded result is not the 32-byte profile.
    short = blake2s(v.URS+tag, digest_size=31, person=d).digest() + b'\0'
    yield changed('wrong-output-profile', witness['id'], 'digest', observed['digest'], short.hex())
    for fault in ('omit-cofactor', 'subgroup-before-clear'):
        bad = v.hash_stage(d, tag, fault)
        yield changed(fault, witness['id'], 'point', observed['result'], bad['result'])
    identity = v.digest_stage(bytes.fromhex(requests['probe-order-two']['digest']))
    yield changed('skip-identity-refusal', 'probe-order-two', 'component-clear', identity['result'], identity['cleared'])
    binary = requests['binary-first']
    d, m = v.BINARY
    pristine = v.expect(binary, data, literal, 'lean')
    picked = pristine['counter']
    later = next(i for i in range(picked+1, 256) if v.hash_stage(d, m + bytes([i]))['result'] is not None)
    yield changed('not-first-success', binary['id'], 'selected-counter', picked, later)
    for fault, tag in [('counter-prefix', bytes([picked]) + m),
                       ('counter-LE32', m + picked.to_bytes(4, 'little')),
                       ('counter-BE32', m + picked.to_bytes(4, 'big'))]:
        bad = v.hash_stage(d, tag)
        yield changed(fault, binary['id'], 'digest', pristine['attempts'][-1]['digest'], bad['digest'])
    for fault, index, tag in [('index-not-offset', 1, (1).to_bytes(4,'little')),
                               ('BE32-index', 257, (256).to_bytes(4,'big')),
                               ('wide-index-truncated', 257, b'\0'*4)]:
        name = 'segment-1' if index == 1 else 'wide-segment'
        correct = v.expect(requests[name], data, literal, 'lean')['result']
        bad = v.expect(v.call(fault, 'find', v.PH, tag), data, literal, 'lean')['result']
        yield changed(fault, name, 'segment-point', correct, bad)
    model = requests['model-last-byte']
    yield changed('omit-counter-255', model['id'], 'search-model', min(model['hits']),
                  min((x for x in model['hits'] if x < 255), default=None))
    for field in ('wrongSpendRole', 'wrongBindingRole', 'omittedOutput', 'wrongSign', 'wrongValueBase'):
        # These controls must also be present as actual false returns on the
        # executed local authorization lane, not just inferred from a hash.
        original = v.expect(requests['original-h429-v6'], data, literal, 'lean')
        yield changed(field, 'original-h429-v6', 'signature-equation', True, original[field])