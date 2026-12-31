"""Post-integrity counterfactuals for the reader, never production failures."""
from functools import reduce
from operator import getitem

from nu8_acceptance_projection import MISSING, _patch

from nu8_acceptance_stages import B, C, D, L2, SPENDS, TRANSPARENT, operation_check


def controls(root, blocks, read, known, transcript):
    rejected = {}
    old = 'h603-bad-old-binding'
    parents = {B: 'h600', TRANSPARENT: 'h600', C: B, D: C, old: C, SPENDS: C,
               'h603-bad-orchard': C, L2: 'live-h601'}

    def probe(label, name, reason, change, *, records=transcript):
        data = read(name)
        a, = data['attempts']
        parent = known[parents[name]]
        def consume(selected):
            operation_check(name, a, blocks[name], data['session'], a['generation'], data['status'] == 'ok',
                            root=root, profile=parent['historical']['profile']['profileSha256'],
                            parent=parent, transcript=selected)
        consume(transcript)
        if change is not None:
            a = change(a)
        try:
            consume(records)
        except ValueError as exc:
            if str(exc) != reason:
                raise AssertionError(f'{label}: expected {reason}, got {exc}') from exc
            rejected[label] = reason
            return
        raise AssertionError('surviving operation change: ' + label)

    def at(a, path):
        return reduce(getitem, path, a)

    def replace(path, value):
        return lambda a: _patch(a, path, value)

    def copy_field(path, source):
        return lambda a: _patch(a, path, at(a, source))

    def response(pool=0):
        return ('shielded', pool, 'response')

    def args(index, pool=0):
        return (*response(pool), 'calls', index, 'args')

    def reecho(path, change):
        target = ('shielded', 0, 'request')
        def change_request(a):
            request = _patch(at(a, target), path, change)
            a = _patch(a, target, request)
            return _patch(a, (*response(), 'request'), request)
        return change_request

    pq = ('transparent', 'pq', 0)
    ecdsa = ('transparent', 'legacy', 0, 'events', -1)
    recovery = ('recovery', 0, 'response')

    def action(i=0):
        return (*recovery, 'ironwoodRecovery', i)

    output = (*recovery, 'recoveredOutputs', 0)

    def round_change(field, value):
        def change_round(a):
            row = ('action', 0)
            a = _patch(a, (*row, 'request', field), value)
            return _patch(a, (*row, 'replies', 0, 'request', field), value)
        return change_round

    def flip(text):
        return f'{int(text[:2], 16) ^ 1:02x}' + text[2:]

    # The 16 review survivors. Retain the successful or failing block's original
    # status, source, prerequisites and verdicts, including its genuine false site.
    for name in (D, old):
        probe('R01 Sapling key ' + name, name, name + ' sapling response', replace((*args(1), 'key'), '00' * 32))
    probe('R01 balance and echo', old, old + ' sapling request', reecho(('bundle', 'balance'), lambda n: n + 1))
    probe('R01 Ironwood instance', L2, L2 + ' ironwood response', replace((*args(0), 'instances'), [['00' * 32]]))
    for field in ('signature', 'key'):
        probe('R01 PQ ' + field, L2, L2 + ' PQ trace', replace((*pq, 'events', 0, field), '00'))
    probe('R01 PQ body', L2, L2 + ' PQ trace', replace((*pq, 'body'), '00'))
    for name in (B, TRANSPARENT):
        probe('R01 ECDSA key ' + name, name, name + ' legacy trace', replace((*ecdsa, 'key'), '00'))
    probe('R02 ock input', L2, 'ock input', replace((*action(), 'calls', 0, 'input'), '00'))
    probe('R02 ock output', C, 'ock result', replace((*action(), 'calls', 0, 'output'), '00' * 32))
    probe('R02 recipient', C, 'recovered output mismatch', replace((*output, 'recipient'), '00' * 43))
    probe('R02 version', L2, 'recovered output mismatch', replace((*output, 'plaintextVersion'), 0))
    for family in ('action', 'sapling'):
        probe('R03 ' + family + ' result', C, 'trace primitive',
              replace((family, 0, 'replies', 0, 'result'), '00' * 32))
    probe('R03 message and echo', C, 'trace request', round_change('message', '00'))

    probe('foreign Sapling key before false binding', old, old + ' sapling response',
          copy_field((*args(1), 'key'), (*args(-1), 'key')))
    probe('foreign Orchard signature', D, D + ' orchard response',
          copy_field((*args(1, 1), 'signature'), (*args(2, 1), 'signature')))
    probe('other output proof at same site', D, D + ' sapling response',
          copy_field((*args(2), 'proof'), (*args(3), 'proof')))
    probe('foreign derived key', L2, L2 + ' ironwood response', copy_field((*response(), 'derived'), (*args(1), 'key')))
    probe('Boolean in integer index', D, D + ' sapling response', replace((*response(), 'calls', 1, 'index'), False))
    probe('V7 foreign scope and echo', SPENDS, SPENDS + ' sapling request',
          reecho(('scope', 'proofs'), lambda proofs: proofs[::-1]))
    negative = 'h603-bad-orchard'
    probe('V7 valid prerequisite before false site', negative, negative + ' sapling response',
          copy_field((*args(1), 'signature'), (*args(-1), 'signature')))
    for field in ('signature', 'key'):
        probe('same-width PQ ' + field, L2, L2 + ' PQ trace', replace((*pq, 'events', 0, field), flip))
    probe('PQ site', L2, L2 + ' PQ trace', replace((*pq, 'events', 0, 'pc'), 40))
    probe('PQ spent coin', L2, L2 + ' resolution row 1', replace(('resolution', 'rows', 1, 'spent', 0, 'commitment'), flip))
    probe('ECDSA site', B, B + ' legacy trace', replace((*ecdsa, 'pc'), lambda n: n + 1))
    probe('same-width ECDSA key', TRANSPARENT, TRANSPARENT + ' legacy trace', replace((*ecdsa, 'key'), flip))
    probe('changed SDK plaintext', C, 'note plaintext', replace((*action(), 'sdkPlaintext'), flip))
    probe('foreign recovery action', L2, 'trace source binding', copy_field(action(), action(1)))
    probe('missing zero output', L2, L2 + ' recovery inventory', replace((*recovery, 'recoveredOutputs', 0), MISSING))
    probe('wrong level', C, 'trace request', round_change('level', 1))
    probe('wrong phase', L2, 'trace request', round_change('phase', 'parent'))
    probe('same-count duplicate', C, 'trace request', copy_field(('action', 1), ('action', 0)))
    probe('foreign echo', C, 'trace echo', replace(('action', 0, 'replies', 0, 'request', 'round'), 1))
    # The eager shared empty root is not needed by the changed-tree projection.
    # Its missing answer must nevertheless stop runtime replay, not use a reply.
    request = read(C)['attempts'][0]['action'][31]['request']
    reduced = [r for r in transcript if not (r['primitive'] == 'sinsemilla' and r['level'] == 31 and
                                             r['left'] == request['left'] and r['right'] == request['right'])]
    if len(reduced) + 1 != len(transcript):
        raise AssertionError('missing empty-root control target')
    probe('missing independent input', C, 'missing primitive input', None, records=reduced)
    return rejected
