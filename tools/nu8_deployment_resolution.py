"""Source-bound operation records for the bounded transparent deployment family.

This checks observations, not the native provider's cryptographic correctness.
The parent is the independently checked predecessor supplied by the caller.
"""
import fees_reference as fees
import nu8_acceptance_projection as p
import nu8_acceptance_scripts as scripts
import typed_coin_reference as coins
import v7_digest_reference as signing
from nu8_acceptance_exact import exact


def check(attempt, *, session, generation, profile, digest, previous, raw, parsed, frames, entries, plan):
    try:
        _check(attempt, session=session, generation=generation, profile=profile, digest=digest,
               previous=previous, raw=raw, parsed=parsed, frames=frames, entries=entries, plan=plan)
    except (KeyError, TypeError, IndexError) as exc:
        raise ValueError('malformed deployment operation record') from exc


def _check(attempt, *, session, generation, profile, digest, previous, raw, parsed, frames, entries, plan):
    state = previous['historical']['snapshot'][0]['state']
    height = state['height'] + 1
    context = {'profile': digest, 'parentId': raw[4:36].hex(), 'parent': str(height - 1),
               'height': str(height), 'activation': str(profile['consensus']['activations']['nu8']),
               'maxSubsidy': str(profile['consensus']['subsidy']['maxSubsidy']),
               'revision': 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'}
    initial = [state['transparentValueBalance'], state['sproutValueBalance'],
               state['saplingValueBalance'], state['orchardValueBalance'],
               state['ironwoodValueBalance'], state['deferredValueBalance'], previous['fdldf']]
    parent_coins = [p._coin(c) for c in previous['entries']]
    parent_entries = [{'key': {'hash': c['hash'], 'index': c['index']}, 'coin': c} for c in parent_coins]
    resolution = attempt['resolution']
    exact(resolution['id'], f'{session}:{generation}', 'resolution owner')
    exact(resolution['parent'], {'context': context, 'balances': list(map(str, initial)),
                                 'reserve': str(state['nsmValueBalance']), 'entries': parent_entries},
          'resolution parent')
    occurrences = parsed['occurrences']
    exact(len(resolution['rows']), len(occurrences), 'resolution rows')
    exact(len(frames), len(occurrences), 'resolution frames')
    q = {'id': f'{session}:{generation}', 'epoch': str(p.BRANCH), 'job': str(generation), 'budget': '2000000'}
    current = {(c['hash'], int(c['index'])): c for c in parent_coins}
    physical = initial[:5]
    script_frames, expected_rows = [], []
    for ordinal, (occ, resolved) in enumerate(zip(occurrences, frames, strict=True)):
        cb, spent, outputs, balances, fee, removal = resolved
        tx = {'ordinal': str(ordinal), 'selection': None, 'source': p._source(bytes.fromhex(occ['rawHex']))}
        frame = coins._frame(q, tx)
        script_frames.append(frame)
        version, txid, is_cb, _, _, _ = frame
        exact(is_cb, cb, 'resolution occurrence')
        created = []
        for coin in spent:
            exact(current.pop((coin['hash'], int(coin['index'])), None), coin, 'resolution spend')
        for index, output in enumerate(outputs):
            coin = {'hash': txid, 'index': str(index), **output, 'created': str(height),
                    'coinbase': cb, 'version': str(version), 'creator': str(ordinal)}
            if coins._eligible(coin):
                current[(txid, index)] = coin
                created.append(coin)
        sig = None
        deltas = economics = None
        if version == 7:
            req = coins._digest_request(q, tx, 'all', spent)
            req.update(source=raw.hex(), start=int(occ['span'][0]), limit=int(occ['span'][1]))
            sig = signing.expected(req)
            exact(sig['status'], 'ok', 'resolution signing source')
            source = {'bytes': raw.hex(), 'start': str(occ['span'][0]), 'limit': str(occ['span'][1])}
            observed = fees.observe({'mode': 'declared', 'source': source})
            deltas = observed['deltas']
            if cb:
                value = fees.declared(source)
                fields = fees.coinbase(value['effects'][1])
                span = value['maps'][1]['records'][list(value['effects']).index(1)]['payloadSpan']
                economics = {'height': str(fields['height']), 'subsidy': str(fields['subsidy']),
                             'deposits': [[str(k), str(v)] for k, v in fields['deposits']], 'span': span}
                exact([fields['height'], fields['subsidy'], fields['deposits']],
                      [height, plan['subsidy'], plan['deposits']], 'resolution coinbase deposits')
        flows = [[sum(int(c['value']) for c in spent), sum(int(c['value']) for c in outputs)], [0, 0]]
        flows += [[max(b, 0), max(-b, 0)] for b in balances]
        physical = [b - a + z for b, (a, z) in zip(physical, flows, strict=True)]
        row = {'ordinal': str(ordinal), 'version': str(version), 'coinbase': cb, 'txid': txid,
               'spent': spent, 'created': created, 'signing': sig, 'fee': str(fee),
               'voluntary': str(removal), 'deltas': deltas, 'economics': economics,
               'flows': [[str(a), str(b)] for a, b in flows],
               'grossIn': str(sum(a for a, _ in flows)), 'grossOut': str(sum(b for _, b in flows)),
               'after': list(map(str, physical))}
        expected_rows.append(row)
        for field in row:
            exact(resolution['rows'][ordinal][field], row[field], 'resolution row ' + field)
        exact(set(resolution['rows'][ordinal]), set(row), 'resolution row fields')
    expected_inventory = sorted(current.values(), key=lambda c: (int.from_bytes(bytes.fromhex(c['hash']), 'little'), int(c['index'])))
    exact(resolution['inventory'], expected_inventory, 'resolution inventory')
    exact({(c['hash'], c['index']): p._entry(c) for c in current.values()},
          {(p._coin(c)['hash'], str(c['index'])): c for c in entries}, 'resolution child inventory')
    deposits = dict(plan['deposits'])
    final = physical + [initial[5] + deposits.get(0, 0), initial[6] + deposits.get(1, 0)]
    gross = sum(f[4] for f in frames)
    voluntary = sum(f[5] for f in frames)
    exact([gross, voluntary], [0, 0], 'resolution bounded fees')
    summary = {'id': f'{session}:{generation}', 'scope': 'conditional-coins',
               'grossFees': gross, 'voluntary': voluntary, 'coinbaseVoluntary': frames[0][5],
               'mandatory': 0, 'miner': 0, 'scheduled': plan['scheduled'], 'additional': plan['additional'],
               'subsidy': plan['subsidy'], 'deposits': sum(deposits.values()),
               'afterPayout': plan['reserve'], 'afterFees': plan['reserve'], 'childReserve': plan['reserve'],
               'physicalDelta': sum(physical) - sum(initial[:5]), 'issuedDelta': sum(final) - sum(initial),
               'reserveDelta': plan['reserve'] - state['nsmValueBalance']}
    for key, value in summary.items():
        exact(resolution[key], value if key in ('id', 'scope') else str(value), 'resolution summary ' + key)
    exact(resolution['balances'], list(map(str, final)), 'resolution summary balances')
    exact(set(resolution), set(summary) | {'parent', 'rows', 'inventory', 'balances'}, 'resolution fields')
    exact([attempt['deferred'], attempt['fdldf']], [deposits.get(0, 0), deposits.get(1, 0)], 'resolution deposits')
    scripts.check_scripts('deployment', None, attempt, occurrences, script_frames, expected_rows, deployment=True)
    exact(attempt['charges'], {'total': 0, 'pq': 0, 'p2sh': 0, 'dynamic': 0, 'covered': 0}, 'deployment charges')
    exact(attempt['shielded'], [], 'deployment shielded')
    exact(attempt['recovery'], [], 'deployment recovery')
