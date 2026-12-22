"""Reconstruct the selected campaign's transparent Script operation traces.

The reference interpreters check ECDSA, hashes and the selected Bonsai program.
Agreement is not a proof of either implementation or the native provider.
Old-format Script is bounded to the corpus's empty-unlock / OP_TRUE lock.
The caller independently binds spent coins and signing digests to the source.
"""
import v7_legacy_reference as legacy
import v7_pq_reference as pq
import nu8_acceptance_projection as projection
from nu8_acceptance_exact import exact


def _digest(row, kind, index, label):
    sites = [s for s in row['signing']['signatures']
             if s['kind'] == kind and s['index'] == index]
    exact(len(sites), 1, label)
    return sites[0]['digest']


def check_scripts(name, case, a, occurrences, frames, rows, *, deployment=False):
    legacy_label = name + ' legacy trace'
    pq_label = name + ' PQ trace'
    old_label = name + ' old script trace'
    legacy_records, pq_records, old_records = [], [], []
    legacy_stopped = False
    for ordinal, (occ, frame, row) in enumerate(zip(occurrences, frames, rows, strict=True)):
        version, _, coinbase, _, _, tr = frame
        if coinbase or tr is None:
            continue
        if version != 7:
            inputs = tr['transparent']['inputs']
            exact(len(inputs), len(row['spent']), old_label)
            for index, (source, coin) in enumerate(zip(inputs, row['spent'], strict=True)):
                exact(coin['kind'], 'legacy', old_label)
                exact(source['scriptSig']['wireHex'], '', old_label)
                exact(coin['script'], '51', old_label)
                old_records.append({'transaction': ordinal, 'input': index, 'events': []})
            continue
        legacy_coins = [c for c in row['spent'] if c['kind'] == 'legacy']
        pq_coins = [c for c in row['spent'] if c['kind'] == 'pq']
        exact(len(tr['inputs']), len(legacy_coins), legacy_label)
        exact(len(tr['pqInputs']), len(pq_coins), pq_label)
        for index, (source, coin) in enumerate(zip(tr['inputs'], legacy_coins, strict=True)):
            if legacy_stopped:
                break
            script = source['auth']['scriptSig'][2]
            locktime = 0 if tr['lockTime'] is None else int(tr['lockTime'][0])
            message = _digest(row, 'legacy', index, legacy_label)
            ctx = {'unlock': script, 'lock': coin['script'], 'lockTime': locktime,
                   'sequence': int(source['sequence'][0]), 'inputIndex': index,
                   'outputCount': len(tr['outputs']), 'message': message}
            result = legacy.execute(ctx)
            legacy_records.append({'occurrence': ordinal, 'index': index, 'unlock': script,
                                   'lock': coin['script'], 'lockTime': locktime,
                                   'sequence': ctx['sequence'], 'message': message,
                                   'events': result['events'], 'outcome': result['status']})
            legacy_stopped = result['status'] != 'ok'
        for index, (source, coin) in enumerate(zip(tr['pqInputs'], pq_coins, strict=True)):
            if legacy_stopped:
                break
            auth = source['auth']
            script = bytes.fromhex(auth['scriptSig'][2])
            try:
                args, body = pq.parse(script, bytes.fromhex(coin['commitment']))
            except (legacy.Failure, ValueError):
                raise ValueError(pq_label) from None
            start, stop = map(int, auth['scriptSig'][:2])
            offset = int(occ['span'][0])
            message = _digest(row, 'pq', index, pq_label)
            locktime, sequence = int(tr['lockTime'][0]), int(source['sequence'][0])
            outcome, events, failure = pq.execute(args, body, len(script), locktime, sequence,
                                                  bytes.fromhex(message))
            budget = min(len(script) // 7812, 20)
            static = sum(op in (0xba, 0xbb, 0xbc) for _, _, op, _ in legacy.instructions(body))
            dynamic = sum(e['operation'] == 'verify' for e in events)
            expected = 'rejected' if name == 'h602-bad-pq-signature' else 'ok'
            exact([outcome, static, dynamic], [expected, 1, 1], pq_label)
            pq_records.append({'occurrence': ordinal, 'index': index, 'script': script.hex(),
                               'body': body.hex(), 'start': offset + start, 'stop': offset + stop,
                               'lockTime': locktime, 'sequence': sequence, 'message': message,
                               'commitment': coin['commitment'], 'outcome': outcome, 'failure': failure,
                               'budget': budget, 'static': static, 'sigops': min(static, budget),
                               'dynamic': dynamic, 'events': events})
    if deployment:
        exact([r['outcome'] for r in legacy_records], ['ok'] * len(legacy_records), legacy_label)
        exact(pq_records, [], pq_label)
    else:
        b, c = projection.PRIMARY[1:3]
        l1, l2 = projection.LIVE[1:3]
        expected_legacy = ([[1, 'falseTop']] if name == 'h601-bad-legacy-auth' else
                           [[1, 'ok'], [3, 'ok']] if case == b else
                           [[1, 'ok']] if case in (l1, 'live-competing-h600') else [])
        exact([[r['occurrence'], r['outcome']] for r in legacy_records],
              expected_legacy, legacy_label)
        exact([[r['occurrence'], r['index']] for r in pq_records],
              [[1, 0]] if case in (c, l2) else [], pq_label)
        exact([[r['transaction'], r['input']] for r in old_records],
              [[2, 0]] if case == b else [], old_label)
    exact(a['old'], old_records, old_label)
    if type(a['transparent']) is not dict or set(a['transparent']) != {'legacy', 'pq'}:
        raise ValueError(name + ' transparent fields')
    exact(a['transparent']['legacy'], legacy_records, legacy_label)
    exact(a['transparent']['pq'], pq_records, pq_label)
