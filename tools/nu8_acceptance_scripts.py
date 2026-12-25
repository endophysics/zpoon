"""Reconstruct the selected campaign's transparent Script operation traces.

The reference interpreters check ECDSA, hashes and the selected Bonsai program.
Agreement is not a proof of either implementation or the native provider.
The original corpus uses OP_TRUE; measured V5/V6 multisig uses the independently
derived original-input sighash and the same legacy VM reference.
The caller independently binds spent coins and signing digests to the source.
"""
import script_sigops_reference as sigops
import v7_legacy_reference as legacy
import v7_pq_reference as pq
import nu8_acceptance_projection as projection
from nu8_acceptance_exact import exact


def _digest(row, kind, index, label):
    sites = [s for s in row['signing']['signatures']
             if s['kind'] == kind and s['index'] == index]
    exact(len(sites), 1, label)
    return sites[0]['digest']


def check_scripts(name, case, a, occurrences, frames, rows, *, deployment=False, broad=False, pq_false=None):
    legacy_label = name + ' legacy trace'
    pq_label = name + ' PQ trace'
    old_label = name + ' old script trace'
    from nu8_resource_old import jobs
    old = jobs(occurrences, frames, rows)
    old_records = [{k: r[k] for k in ('transaction', 'input', 'events')} for r in old]
    legacy_records, pq_records = [], []
    legacy_stopped = False
    for ordinal, (occ, frame, row) in enumerate(zip(occurrences, frames, rows, strict=True)):
        version, _, coinbase, _, _, tr = frame
        if coinbase or tr is None:
            continue
        if version != 7:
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
            reject = ((ordinal, index) == pq_false if broad else
                      name in ('h602-bad-pq-signature', 'pq20-late-invalid'))
            expected = 'rejected' if reject else 'ok'
            trials = 20 if name in ('pq20', 'pq20-late-invalid') else 1
            exact([outcome, static, dynamic], [expected, trials, trials], pq_label)
            if trials == 20:
                exact([e['accepted'] for e in events], [True] * 19 + [expected == 'ok'], pq_label + ' late site')
            pq_records.append({'occurrence': ordinal, 'index': index, 'script': script.hex(),
                               'body': body.hex(), 'start': offset + start, 'stop': offset + stop,
                               'lockTime': locktime, 'sequence': sequence, 'message': message,
                               'commitment': coin['commitment'], 'outcome': outcome, 'failure': failure,
                               'budget': budget, 'static': static, 'sigops': min(static, budget),
                               'dynamic': dynamic, 'events': events})
    if broad:
        exact([r['outcome'] for r in legacy_records], ['ok'] * len(legacy_records), legacy_label)
        exact([r['outcome'] for r in old], ['ok'] * len(old), old_label)
        exact([(r['occurrence'], r['index']) for r in pq_records if r['outcome'] != 'ok'],
              [pq_false] if pq_false is not None else [], pq_label + ' false site')
    elif deployment:
        exact([r['outcome'] for r in legacy_records], ['ok'] * len(legacy_records), legacy_label)
        exact(pq_records, [], pq_label)
    elif name in ('h601-old-good', 'h601-old-bad', 'pq20', 'pq20-late-invalid'):
        heavy = name.startswith('pq')
        exact([(r['occurrence'], r['outcome']) for r in legacy_records], [(1, 'ok')], legacy_label)
        exact([(r['occurrence'], r['index']) for r in pq_records], [(2, 0)] if heavy else [], pq_label)
        bad = name == 'h601-old-bad'
        exact([[r['transaction'], r['version'], r['input'], r['outcome'],
                [e['result'] for e in r['events'] if e['kind'] == 'verify']] for r in old],
              [] if heavy else [[2, 5, 0, 'ok', []], [3, 6, 0, 'ok', [False, True]],
                                [4, 5, 0, 'falseTop' if bad else 'ok', [False, not bad]]], old_label)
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
        exact([[r['unlock'], r['lock'], r['events']] for r in old],
              [['', '51', []]] if case == b else [], old_label)
    exact(a['old'], old_records, old_label)
    if type(a['transparent']) is not dict or set(a['transparent']) != {'legacy', 'pq'}:
        raise ValueError(name + ' transparent fields')
    exact(a['transparent']['legacy'], legacy_records, legacy_label)
    exact(a['transparent']['pq'], pq_records, pq_label)
    return old


def charges(frames, rows, pq):
    """Static charges from originals; dynamic charges from already checked PQ traces."""
    static = p2sh = 0
    for frame, row in zip(frames, rows, strict=True):
        version, _, _, _, outputs, detail = frame
        if version == 7:
            unlocks = [] if detail is None else [x['auth']['scriptSig'][2] for x in detail['inputs']]
        else:
            unlocks = [x['scriptSig']['wireHex'] for x in detail['transparent']['inputs']]
        static += sum(sigops.count(bytes.fromhex(script), False) for script in unlocks)
        static += sum(sigops.count(bytes.fromhex(c['script']), False) for c in outputs if c['kind'] == 'legacy')
        if not row['coinbase']:
            for unlock, coin in zip(unlocks, (c for c in row['spent'] if c['kind'] == 'legacy'), strict=True):
                redeem = sigops.redeem(bytes.fromhex(unlock), bytes.fromhex(coin['script']))
                if redeem is not None:
                    p2sh += redeem['count']
    checks = sum(site['sigops'] for site in pq)
    return {'total': static + p2sh + checks, 'pq': checks, 'p2sh': p2sh,
            'dynamic': sum(site['dynamic'] for site in pq),
            'covered': sum(site['stop'] - site['start'] for site in pq)}
