"""Post-integrity counterfactuals for the reader, never production failures."""
from copy import deepcopy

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
            change(a)
        try:
            consume(records)
        except ValueError as exc:
            if str(exc) != reason:
                raise AssertionError(f'{label}: expected {reason}, got {exc}') from exc
            rejected[label] = reason
            return
        raise AssertionError('surviving operation change: ' + label)

    def response(a, pool=0):
        return a['shielded'][pool]['response']

    def args(a, index, pool=0):
        return response(a, pool)['calls'][index]['args']

    def reecho(a, change):
        job = a['shielded'][0]
        change(job['request'])
        job['response']['request'] = deepcopy(job['request'])

    def pq(a):
        return a['transparent']['pq'][0]

    def ecdsa(a):
        return a['transparent']['legacy'][0]['events'][-1]

    def recovery(a):
        return a['recovery'][0]['response']

    def action(a, i=0):
        return recovery(a)['ironwoodRecovery'][i]

    def output(a):
        return recovery(a)['recoveredOutputs'][0]

    def round_change(a, **fields):
        row = a['action'][0]
        row['request'].update(fields)
        row['replies'][0]['request'].update(fields)

    def flip(text):
        return f'{int(text[:2], 16) ^ 1:02x}' + text[2:]

    # The 16 review survivors. Retain the successful or failing block's original
    # status, source, prerequisites and verdicts, including its genuine false site.
    for name in (D, old):
        probe('R01 Sapling key ' + name, name, name + ' sapling response',
              lambda a: args(a, 1).update(key='00' * 32))
    probe('R01 balance and echo', old, old + ' sapling request',
          lambda a: reecho(a, lambda r: r['bundle'].update(balance=r['bundle']['balance'] + 1)))
    probe('R01 Ironwood instance', L2, L2 + ' ironwood response',
          lambda a: args(a, 0).update(instances=[['00' * 32]]))
    for field in ('signature', 'key'):
        probe('R01 PQ ' + field, L2, L2 + ' PQ trace', lambda a: pq(a)['events'][0].update({field: '00'}))
    probe('R01 PQ body', L2, L2 + ' PQ trace', lambda a: pq(a).update(body='00'))
    for name in (B, TRANSPARENT):
        probe('R01 ECDSA key ' + name, name, name + ' legacy trace', lambda a: ecdsa(a).update(key='00'))
    probe('R02 ock input', L2, 'ock input', lambda a: action(a)['calls'][0].update(input='00'))
    probe('R02 ock output', C, 'ock result', lambda a: action(a)['calls'][0].update(output='00' * 32))
    probe('R02 recipient', C, 'recovered output mismatch', lambda a: output(a).update(recipient='00' * 43))
    probe('R02 version', L2, 'recovered output mismatch', lambda a: output(a).update(plaintextVersion=0))
    for family in ('action', 'sapling'):
        probe('R03 ' + family + ' result', C, 'trace primitive',
              lambda a: a[family][0]['replies'][0].update(result='00' * 32))
    probe('R03 message and echo', C, 'trace request', lambda a: round_change(a, message='00'))

    probe('foreign Sapling key before false binding', old, old + ' sapling response',
          lambda a: args(a, 1).update(key=args(a, -1)['key']))
    probe('foreign Orchard signature', D, D + ' orchard response',
          lambda a: args(a, 1, 1).update(signature=args(a, 2, 1)['signature']))
    probe('other output proof at same site', D, D + ' sapling response',
          lambda a: args(a, 2).update(proof=args(a, 3)['proof']))
    probe('foreign derived key', L2, L2 + ' ironwood response',
          lambda a: response(a).update(derived=args(a, 1)['key']))
    probe('Boolean in integer index', D, D + ' sapling response',
          lambda a: response(a)['calls'][1].update(index=False))
    probe('V7 foreign scope and echo', SPENDS, SPENDS + ' sapling request',
          lambda a: reecho(a, lambda r: r['scope']['proofs'].reverse()))
    negative = 'h603-bad-orchard'
    probe('V7 valid prerequisite before false site', negative, negative + ' sapling response',
          lambda a: args(a, 1).update(signature=args(a, -1)['signature']))
    for field in ('signature', 'key'):
        probe('same-width PQ ' + field, L2, L2 + ' PQ trace',
              lambda a: pq(a)['events'][0].update({field: flip(pq(a)['events'][0][field])}))
    probe('PQ site', L2, L2 + ' PQ trace', lambda a: pq(a)['events'][0].update(pc=40))
    probe('PQ spent coin', L2, L2 + ' resolution occurrence',
          lambda a: a['resolution']['rows'][1]['spent'][0].update(commitment=flip(pq(a)['commitment'])))
    probe('ECDSA site', B, B + ' legacy trace', lambda a: ecdsa(a).update(pc=ecdsa(a)['pc'] + 1))
    probe('same-width ECDSA key', TRANSPARENT, TRANSPARENT + ' legacy trace',
          lambda a: ecdsa(a).update(key=flip(ecdsa(a)['key'])))
    probe('changed SDK plaintext', C, 'note plaintext', lambda a: action(a).update(sdkPlaintext=flip(action(a)['sdkPlaintext'])))
    probe('foreign recovery action', L2, 'trace source binding', lambda a: action(a).update(action(a, 1)))
    probe('missing zero output', L2, L2 + ' recovery inventory', lambda a: recovery(a)['recoveredOutputs'].pop(0))
    probe('wrong level', C, 'trace request', lambda a: round_change(a, level=1))
    probe('wrong phase', L2, 'trace request', lambda a: round_change(a, phase='parent'))
    probe('same-count duplicate', C, 'trace request', lambda a: a['action'].__setitem__(1, a['action'][0]))
    probe('foreign echo', C, 'trace echo', lambda a: a['action'][0]['replies'][0]['request'].update(round=1))
    # The eager shared empty root is not needed by the changed-tree projection.
    # Its missing answer must nevertheless stop runtime replay, not use a reply.
    request = read(C)['attempts'][0]['action'][31]['request']
    reduced = [r for r in transcript if not (r['primitive'] == 'sinsemilla' and r['level'] == 31 and
                                             r['left'] == request['left'] and r['right'] == request['right'])]
    if len(reduced) + 1 != len(transcript):
        raise AssertionError('missing empty-root control target')
    probe('missing independent input', C, 'missing primitive input', None, records=reduced)
    return rejected
