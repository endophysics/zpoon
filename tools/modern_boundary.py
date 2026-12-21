"""Join sealed configured-runner snapshots to sealed component observations.

This checks externally supplied admission evidence; it does not run the validator.
The SDK drives typed effects, frontier, amounts and MMR. Projection, paging,
rollback and carry rules below are local. Only the canonical suffix has a full
component projection. The competing block is a rollback witness, not a fourth cut.
"""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import argparse
import json

from modern_conformance import ROOT, encoded, frames, readback, require_equal
from modern_review import decision
from observations import canonical_hash, sha256 as file_hash

POOLS = ('transparent', 'sprout', 'sapling', 'orchard', 'deferred', 'ironwood', 'nsm')


def pages(state, name):
    return [p for p in state['snapshot'] if p.get('component') == name]


def prior_cut(parent):
    h = parent['historical']
    s = h['snapshot'][0]['state']
    return dict(tip=s['tip'], coins=parent['entries'], ironwood=h['modern']['pools']['ironwood'],
                balances=[s[k + 'ValueBalance'] for k in POOLS] + [parent['fdldf']],
                anchors=[k for k, _ in h['maps']['ironwoodAnchors']],
                nullifiers=[k for k, _ in h['maps']['ironwoodNullifiers']])


def legacy_map(coins):
    for c in coins:
        payload = c['payload']
        if payload['kind'] == 'legacy':
            yield [[c['hash'], c['index']], dict(hash=c['hash'], index=c['index'], coinbase=c['coinbase'],
                   originHeight=c['created'], originVersion=c['version'], scriptPubKey=payload['scriptPubKey'],
                   value=payload['value'])]


def project(root, parent, height, requests, answers):
    pin = decision(root)
    expected = deepcopy(parent)
    historical = expected['historical']
    begin, *_, end = historical['snapshot']
    s = begin['state']
    settings = historical['profile']['consensus']
    cfg = pin['deployment']['configured']
    require_equal([pin['id'], cfg['nu8Override'], 640, cfg['sha256'], height - 1, cfg['nu7'], cfg['nu8Override'],
                   {'initialNsmValueBalance': cfg['initialNsmValueBalance'], 'nsmReissuanceHeight': cfg['nsmReissuanceHeight']}],
                  [parent['decision'], parent['nu8Activation'], parent['stop'], s['profileSha256'], s['height'],
                   settings['activations']['nu7'], settings['activations']['nu8'], settings['nu7']], 'deployment')
    block = (root / f'fixtures/modern/h{height}.raw').read_bytes()
    stamp = sha256(block).hexdigest()
    name = f'cut/mixed-{height}'
    require_equal(dict(prior_cut(parent), block=block.hex(), height=height), requests[name], 'actual prior cut')
    require_equal(block[4:36][::-1].hex(), s['tip'], 'candidate parent')
    require_equal([s['nsmValueBalance']] * 2, [historical['nsmRaw'], begin['storedNsmValueBalance']], 'reserve')
    require_equal(list(legacy_map(parent['entries'])), historical['maps']['utxos'], 'parent legacy inventory')
    cut = answers[name]
    tip = cut['tip']
    history = answers['history/unlinked-then-mixed-continuation']
    steps = [step for step in history['steps'] if step['stage'] == 'appended']
    prior = history['parent'] if height == 600 else steps[height-601]['history']
    require_equal(prior, dict(s['history'], peaks=pages(historical, 'historyPeaks')[0]['entries']), 'prior cache')
    step = steps[height-600]
    require_equal(tip, step['tip'], 'same history block')
    if height == 600:
        tx = answers['transaction/configured-activation-coinbase']['observation']
        economic = answers['economics/configured-activation-coinbase']
        require_equal(bytes.fromhex(tx['txid'])[::-1].hex(), cut['rows'][0]['hash'], 'coinbase identity')
        require_equal([economic['subsidy'].to_bytes(8, 'little').hex() + '0151'], tx['outputs'], 'coinbase output')
        require_equal(economic['transaction']['bytes'], tx['serialized'], 'same source')
        changes = economic['transaction']['coinbase_checks']['effects']['change']
        require_equal([p + d for p, d in zip(requests[name]['balances'], changes, strict=True)],
                      cut['balances'], 'same activation amounts')
    for pool, amount in zip(POOLS, cut['balances'][:7], strict=True):
        s[pool + 'ValueBalance'] = amount
    expected.update(entries=cut['coins'], fdldf=cut['balances'][7])
    historical['nsmRaw'] = begin['storedNsmValueBalance'] = s['nsmValueBalance']
    # The historical view has no NU8 constructor. The explicit cut selects the epoch.
    s.update(tip=tip, height=height, era='unsupported')
    modern = historical['modern']
    modern.update(tip=tip, height=height)
    modern['pools']['ironwood'] = cut['ironwood']
    for pool in ('orchard', 'ironwood'):
        p = modern['pools'][pool]
        require_equal(s[pool + 'ValueBalance'], p['valueBalance'], pool)
        for field in ('root', 'frontier', 'leafCount'):
            s[pool + field[0].upper() + field[1:]] = p[field]
    for field in ('anchors', 'nullifiers'):
        key = 'ironwood' + field.capitalize()
        entries = [dict(key=v, value=v) for v in cut[field]]
        historical['maps'][key] = [[v, v] for v in cut[field]]
        end['counts'][key] = modern['counts'][key] = len(entries)
        historical_page, = pages(historical, key)
        modern_page, = [p for p in modern['pages'] if p['component'] == key]
        historical_page['entries'] = modern_page['entries'] = entries
    bits = int.from_bytes(block[104:108], 'little')
    target = (bits & 0x7fffff) << (8 * ((bits >> 24) - 3))
    work = (1 << 256) // (target + 1)
    s['chainWork'] = str(int(s['chainWork']) + work)
    historical['headerWork'] = historical['headerWork'][1:] + [work]
    headers, = pages(historical, 'headers')
    headers['entries'] = headers['entries'][1:] + [dict(hash=tip, time=int.from_bytes(block[100:104], 'little'), nBits=bits)]
    cache = dict(step['history'])
    peaks = cache.pop('peaks')
    s['history'] = cache
    peak_page, = pages(historical, 'historyPeaks')
    peak_page['entries'] = peaks
    end['counts']['historyPeaks'] = len(peaks)
    historical['maps']['utxos'] = list(legacy_map(cut['coins']))
    historical['maps']['prefix'].append([height, dict(blockHash=tip, height=height, rawSha256=stamp)])
    for name in ('utxos', 'prefix'):
        pairs = historical['maps'][name]
        end['counts'][name] = len(pairs)
        for page in pages(historical, name):
            at = 256 * page['ordinal']
            page['entries'] = [v for _, v in pairs[at:at+256]]
    return expected


ERROR = 'Zcash.Experimental.NU8.ShieldedState.Inventory.Error.'
IRONWOOD = ' (Zcash.Experimental.NU8.ShieldedState.Pool.ironwood)'
ROUTE = (
    ('h600', 600, ''), ('h601', 601, ''), ('h602', 602, ''),
    ('h600-competing', 600, ''), ('origin', 600, ''),
    ('h601-bad-legacy-auth', 601, 'legacyScript'), ('h601-foreign-anchor', 601, ERROR + 'anchor' + IRONWOOD),
    ('healthy601', 601, ''), ('h602-wrong-subsidy', 602, 'funding'), ('h602-wrong-deposit', 602, 'funding'),
    ('h602-reused-input', 602, 'missing'), ('h602-reused-nullifier', 602, ERROR + 'duplicate' + IRONWOOD),
    ('healthy602', 602, ''),
)


def check_route(root, directory, requests, answers):
    files = json.loads((root / 'fixtures/modern/accepted.json').read_bytes())
    require_equal(files, {name: file_hash(directory / name) for name in files}, 'original runner receipts')
    before = json.loads((directory / 'h599.json').read_bytes())
    require_equal(['initialized', 599, 0, 'historical'], [before[k] for k in ('status', 'height', 'generation', 'phase')], 'origin')
    states = {599: before['observed']}
    for height in range(600, 603):
        states[height] = project(root, states[height-1], height, requests, answers)
    sequence = []
    session = before['session']
    for generation, (name, height, reason) in enumerate(ROUTE):
        request = json.loads((directory / f'{name}.request.json').read_bytes())
        after = json.loads((directory / f'{name}.json').read_bytes())
        attempt, = after['attempts']
        block, = request['blocks']
        raw = bytes.fromhex(block['sourceHex'])
        stamp = sha256(raw).hexdigest()
        detach = {'h600-competing': [2, 1, 0], 'origin': [3]}.get(name, [])
        status = 'rejected' if reason else 'ok'
        parent = states[height-1]['historical']['modern']['tip']
        installed = height - bool(reason)
        require_equal(['switch', detach, generation, generation, generation + 1, session, session, height,
                       parent, parent, status, status, reason, installed, 'modern'],
                      [request['op'], request['detach'], request['generation'], attempt['generation'], after['generation'],
                       request['session'], after['session'], attempt['height'], attempt['parent'], raw[4:36][::-1].hex(),
                       attempt['status'], after['status'], after['reason'], after['height'], after['phase']], name)
        if reason:
            require_equal(reason, attempt['reason'], 'failed stage')
        if not reason or 'scope' in attempt:
            scope = attempt['scope']
            require_equal([decision(root)['zips']['revision'], session, generation, stamp],
                          [attempt['revision'], scope['session'], scope['generation'], scope['fingerprint']], 'actual scope')
        observed = after['observed']
        if name == 'h600-competing':
            require_equal([stamp, attempt['scope']['block']], [observed['historical']['maps']['prefix'][-1][1]['rawSha256'],
                          observed['historical']['modern']['tip']], 'competing rollback witness')
        else:
            if not reason:
                require_equal(requests[f'cut/mixed-{height}']['block'], block['sourceHex'], 'same bytes')
            require_equal(states[installed], observed, name + ' complete installed state')
        sequence.append(dict(name=name, outcome=status, reason=reason, height=installed, source=stamp,
                             observation=canonical_hash(observed), typedEntries=len(observed['entries'])))
    return dict(inputs=files, parent=canonical_hash(states[599]), sequence=sequence)


def join(root, directory, run, seal, output):
    readback(root, run, seal)
    requests = {r['id']: r['input'] for r in frames(run / 'requests.jsonl')}
    answers = {r['id']: r['result'] for r in frames(run / 'responses.jsonl')}
    report = check_route(root, directory, requests, answers)
    report.update(scope='supplied configured H599–602 admission observations, not node admission or replay', receipt=seal)
    with output.open('xb') as f:
        f.write(encoded(report))
    print(report['scope'], canonical_hash(report))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--route', type=Path, required=True)
    parser.add_argument('--run', type=Path, required=True)
    parser.add_argument('--receipt-sha256', required=True)
    parser.add_argument('--output', type=Path, required=True)
    opts = parser.parse_args()
    join(ROOT, opts.route, opts.run, opts.receipt_sha256, opts.output)
