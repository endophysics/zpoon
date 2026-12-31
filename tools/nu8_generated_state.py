"""Independent readback for the finite broader generated acceptance domain.

Only installed, previously checked states can be parents. Primitive tree answers
come from the detached transcript; shielded receipt checks bind every call to its
source, not to an independently implemented proof verifier. The selector may
reuse the same attempt check for private work without claiming it was published.
"""
from hashlib import sha256
import json
from pathlib import Path

from nu8_acceptance_exact import exact
import nu8_acceptance_projection as p
import nu8_acceptance_scripts as scripts
import nu8_acceptance_stages as stages
import nu8_acceptance_trees as runtime
from nu8_funded_prefix_mine import compact, decode, retarget
from nu8_header_provider import verify as equihash
from nu8_reports import canonical_sha

NOTES = {f'h603-{shape}{bad}' for shape in ('notes', 'small') for bad in ('', '-bad')}
CHAIN = {'h603-chain', 'h603-chain-bad', 'h603-chain-limit', 'h603-chain-excess'}
VERSIONS = {**{name: [6, 7] for name in NOTES}, **{name: [6, 7, 5, 6, 5, 7] for name in CHAIN},
            **{name: [7] for name in ('a500-fresh', 'a501-wrong-deposit', 'a501-fresh', 'a600-original')},
            **{name: [7, 7, 5, 6] for name in ('a502-late-deposit', 'a502-fresh')},
            **{name: [7, 7] for name in ('a642-wrong-bits', 'a642-wrong-subsidy', 'a642-fresh')},
            'a643-fresh': [6, 5], **{name: stages.VERSIONS[name] for name in p.PRIMARY[:3]}}
FUNDING = {'a501-wrong-deposit', 'a502-late-deposit', 'a642-wrong-subsidy'}
REFUSALS = {**dict.fromkeys(FUNDING, ('rejected', 'funding')),
            'a642-wrong-bits': ('rejected', 'header context'),
            'h603-chain-bad': ('rejected', 'pqScript'), 'h603-chain-excess': ('rejected', 'sigops'),
            **{name: ('rejected', 'shielded authorization') for name in NOTES if name.endswith('-bad')}}
NOTE_JOBS = [(1, 'sapling', stages.SAP), (1, 'orchard', stages.ACT), (1, 'ironwood', stages.ACT)]


def _origin(inputs, lane):
    prefix = lane['prefix']
    name = {'Prefix-complete': 'h599.json', 'LivePrefix': 'h599.json', 'Deployment/a500': 'parent.json',
            'Deployment/a642': 'parent.json', 'Deployment/fork': 'parent.json'}[prefix]
    return json.loads((Path(inputs) / prefix / name).read_bytes())['state']


def check_boot(inputs, lane, observed):
    """Associate the complete installed boot state with the selected replay receipt."""
    prefix = lane['prefix']
    if prefix.startswith('Deployment/'):
        raw = (Path(inputs) / prefix / 'profile.json').read_bytes()
        exact(sha256(raw).hexdigest(), lane['profile'], 'boot deployment profile bytes')
        profile = json.loads(raw)
        origin = _origin(inputs, lane)
        exact(origin['profile'], {'profileId': profile['profileId'], 'profileSha256': lane['profile'],
                                 'zebraCompatible': profile['network']['zebraCompatible'],
                                 'consensus': profile['consensus']}, 'historical deployment profile')
        exact(set(observed), {'historical', 'entries', 'fdldf', 'nu8Activation', 'decision', 'stop'},
              'deployment boot fields')
        exact(observed['historical'], origin, 'deployment replay predecessor')
        exact([observed['fdldf'], observed['nu8Activation'], observed['decision'], observed['stop']],
              [0, lane['activation'], p.DECISION, profile['consensus'].get('nu8Stop')], 'boot deployment binding')
        exact(p._table(observed['entries']), p._table([p._typed_legacy(c) for _, c in origin['maps']['utxos']]),
              'boot typed inventory')
    else:
        p.check_initial(inputs, observed, 'live-h599' if prefix == 'LivePrefix' else 'h599')
    before = observed['historical']
    exact([before['snapshot'][0]['state']['height'], before['profile']['profileSha256'],
           before['profile']['consensus']['activations']['nu8']],
          [lane['activation'] - 1, lane['profile'], lane['activation']], 'activation predecessor')


def _source(step):
    raw = bytes.fromhex(step['frame']['sourceHex'])
    fingerprint = sha256(raw).hexdigest()
    exact([raw.hex(), fingerprint, raw[4:36][::-1].hex()],
          [step['frame']['sourceHex'], step['rawSha256'], step['parent']], step['case'] + ' frozen original')
    return raw, fingerprint


def _header(raw, historical, time, height, reason):
    """Validate the mined original even if preparation stops before Equihash."""
    consensus = historical['profile']['consensus']
    params = consensus['pow']
    n, k = params['equihashN'], params['equihashK']
    header = raw[:1487]
    digest = sha256(sha256(header).digest()).digest()
    stamp, bits = int.from_bytes(header[100:104], 'little'), int.from_bytes(header[104:108], 'little')
    limit = int(params['powLimit'], 16)
    target = decode(bits)
    stages.need(0 < target <= limit and bits == compact(target) and int.from_bytes(digest, 'little') <= target
                and (n, k) == (200, 9) and equihash(header, n, k), 'invalid original proof of work')
    window = p._page_contents(historical['snapshot'])['headers']
    sample = sorted(row['time'] for row in window[-11:])
    median = sample[len(sample) // 2]
    e = consensus['exceptions']
    stages.need(int.from_bytes(header[:4], 'little') >= 4 and median < stamp and (
        e['mtpFutureFirstHeight'] is None or height < e['mtpFutureFirstHeight'] or
        stamp <= median + e['mtpFutureSeconds']), 'original median header context')
    stages.need(stamp <= time + e['localFutureSeconds'], 'unexpected local-future original')
    start = params['minDifficultyAfterParentHeight']
    easy = start is not None and height - 1 >= start and stamp > window[-1]['time'] + 450
    if params['noRetargeting'] or easy:
        expected = compact(limit)
    else:
        exact([height >= consensus['activations']['nu7'], params['maxAdjustUp'], params['maxAdjustDown']],
              [True, 16, 32], 'retarget reference domain')
        stages.need(len(window) >= 113, 'incomplete difficulty context')
        expected = retarget([(row['time'], row['nBits']) for row in window], limit)
    exact(bits != expected, reason == 'header context', 'original compact difficulty separator')
    return digest[::-1].hex(), header, n, k


def _construct_history(inputs, lane, lineage, step, parsed, projected, before, transcript):
    """Fold the original modern ancestry from the actual deployment cut."""
    origin = _origin(inputs, lane)['snapshot'][0]['state']
    activation = lane['activation']
    exact([origin['height'], origin['profileSha256']], [activation - 1, lane['profile']], 'MMR origin')
    exact(len(lineage), step['height'] - activation, 'installed MMR lineage length')
    epoch = p.HistoryEpoch(3, p.BRANCH)
    frontier = p.HistoryFrontier(epoch)
    pools = p._pool_trees(origin)
    tip = origin['tip']
    with p.trees.Trees(transcript=transcript) as oracle:
        for h, item in enumerate((*lineage, step), activation):
            raw, _ = _source(item)
            if item is step:
                exact([tip, pools], [before['tip'], p._pool_trees(before)], 'reconstructed history predecessor')
                if lineage:
                    exact({k: v for k, v in frontier.cache().items() if k != 'peaks'}, before['history'],
                          'reconstructed MMR parent')
                effects, counts = projected[2:]
            else:
                effects, counts = p._note_effects(p._parsed(raw))
            exact([item['height'], item['parent']], [h, tip], 'installed original history link')
            header = bytes.fromhex(parsed['headerRawHex']) if item is step else raw[:1487]
            wire = sha256(sha256(header).digest()).digest()
            tip = wire[::-1].hex()
            for pool, event in effects.items():
                if event['leaves']:
                    pools[pool] = oracle.append(pool, pools[pool], event['leaves'])
            roots = tuple(bytes.fromhex(pools[pool]['root']) for pool in p.POOLS)
            source = p.HistorySource(wire, header[100:108], tuple(counts), (0, 0))
            frontier = frontier.append(source.leaf(h, roots, epoch))
    return frontier.cache(), pools


def _funding_separator(name, occurrence, grid, scheduled, additional, locks, consensus):
    cb, _, outputs, balances, _, removal = grid[0]
    gross = sum(row[4] for row in grid)
    declared = p.fees.declared(p._source(bytes.fromhex(occurrence['rawHex'])))
    fields = p.fees.coinbase(declared['effects'][1])
    height = int(name[1:4])
    subsidy = scheduled + additional
    stages.need(additional > 0, name + ' missing reserve-dependent reissuance')
    exact([fields['height'], cb, declared['feeDelta'], gross, removal, balances],
          [height, True, 0, 0, 0, [0, 0, 0]], name + ' funding prerequisites')
    if name == 'a642-wrong-subsidy':
        exact(list(locks), [0, 0], name + ' no active shares')
        expected_claim, deposits = scheduled, []
    elif name == 'a501-wrong-deposit':
        stages.need(min(locks) > 1, name + ' missing nonzero funding discriminator')
        expected_claim, deposits = subsidy, [(0, locks[0] + 1), (1, locks[1] - 1)]
    else:
        exact(list(locks), [0, 0], name + ' streams expired')
        expected_claim = subsidy
        deposits = sorted((0 if s['id'] == 3 else 1, subsidy * s['numerator'] // s['denominator'])
                          for s in consensus['subsidy']['fundingStreams']
                          if s['id'] in (2, 3) and s['endHeight'] == height)
        stages.need(len(deposits) == 2 and all(value > 0 for _, value in deposits), name + ' exclusive stream end')
    exact([fields['subsidy'], fields['deposits']], [expected_claim, deposits], name + ' funding separator')
    exact(sum(int(c['value']) for c in outputs), fields['subsidy'] - sum(v for _, v in fields['deposits']),
          name + ' otherwise balanced reward')


def _dependencies(name, rows, lineage, old, transparent, q, donor):
    legacy, pq = transparent['legacy'], transparent['pq']
    if name in CHAIN:
        b, c = lineage[-2:]
        exact([b['height'], c['height']], [601, 602], name + ' mixed origin heights')
        earlier = {(601, 3): _ancestor_txid(b, 3, q), (602, 1): _ancestor_txid(c, 1, q)}
        local = [row['txid'] for row in rows]
        expected = [[], [(601, 3, 0, 'legacy')], [(603, 1, 0, 'legacy'), (603, 1, 1, 'legacy')],
                    [(603, 2, 0, 'legacy'), (602, 1, 0, 'legacy')],
                    [(603, 2, 1, 'legacy'), (603, 3, 1, 'legacy')],
                    [(603, 3, 0, 'legacy'), (603, 4, 0, 'legacy'), (603, 1, 2, 'pq'), (603, 1, 3, 'pq')]]
        for row, spends in zip(rows, expected, strict=True):
            exact([[c['hash'], c['created'], c['creator'], c['index'], c['kind']] for c in row['spent']],
                  [[local[o] if h == 603 else earlier[h, o], str(h), str(o) if h == 603 else None, str(i), kind]
                   for h, o, i, kind in spends], name + ' dependency at ' + row['ordinal'])
        exact([(r['occurrence'], r['index']) for r in pq], [(5, 0), (5, 1)], name + ' PQ input sites')
        exact([(r['occurrence'], r['index']) for r in legacy if r['events'] and
               any(e['kind'] == 'verify' for e in r['events'])], [(5, 0)], name + ' V7 ECDSA sites')
        exact([(r['transaction'], r['input']) for r in old if any(e['kind'] == 'verify' for e in r['events'])],
              [(2, 0), (3, 0)], name + ' V5/V6 ECDSA sites')
        stages.need(pq[0]['message'] != pq[1]['message'], name + ' distinct PQ messages')
        if name == 'h603-chain-bad':
            # Both exact VM traces already re-executed with their original per-site messages.
            exact(pq[0]['script'], pq[1]['script'], name + ' wrong-message transplant')
    elif name in ('a502-fresh', 'a642-fresh', 'a643-fresh'):
        exact([len(r['spent']) for r in rows], [0] + [1] * (len(rows) - 1), name + ' transfer occurrences')
        for i, row in enumerate(rows[1:], 1):
            exact([row['fee'], row['voluntary']], ['0', '0'], name + ' no-fee transfer')
            coin, = row['spent']
            if i == 1 and name != 'a643-fresh':
                exact(coin, donor, name + ' original configured donor')
            elif name == 'a643-fresh':
                ancestor = _ancestor_txid(lineage[-1], 1, q)
                exact([coin['hash'], coin['index'], coin['created'], coin['creator'], coin['script']],
                      [ancestor, '0', '642', None, '51'], name + ' previous-block successor')
            else:
                exact([coin['hash'], coin['index'], coin['creator'], coin['script']],
                      [rows[i - 1]['txid'], '0', str(i - 1), '51'], name + ' same-block successor')


def _ancestor_txid(step, ordinal, q):
    raw, _ = _source(step)
    occ = p._parsed(raw)['occurrences'][ordinal]
    return stages.coins._frame(q, stages.original_tx(occ, ordinal))[1]


def _note_contract(name, rows, resolved, shielded):
    ordinary = rows[1]
    exact([ordinary['spent'], ordinary['fee'], ordinary['voluntary'], len(resolved[1][2])],
          [[], '11', '0', 1 if name.startswith('h603-small') else 2], name + ' shielded payment')
    exact([c['script'] for c in resolved[1][2]], ['51'] * len(resolved[1][2]), name + ' withdrawal destination')
    bundles = [job['request']['bundle'] for job in shielded]
    sapling, orchard, ironwood = bundles
    exact([sapling['balance'], orchard['flags'], ironwood['flags'], ironwood['balance']],
          [50000, 3, 7, -3], name + ' pool withdrawal and deposit shape')
    stages.need(1 <= 723380 - orchard['balance'] <= 5000, name + ' Orchard internal change and withdrawal')
    messages = [c['args']['message'] for job in shielded for c in job['response']['calls']
                if c['args']['kind'] == 'signature']
    exact(len(set(messages)), len(messages), name + ' distinct shielded per-site messages')


def _check_attempt(inputs, lane, step, parent, attempt, transcript, lineage, session, generation):
    name = step['case']
    raw, fingerprint = _source(step)
    original = step['frame']
    height, profile, activation = step['height'], lane['profile'], lane['activation']
    exact(height, int(name[1:4]), name + ' prescribed height')
    historical = parent['historical']
    before = historical['snapshot'][0]['state']
    consensus = historical['profile']['consensus']
    exact([before['tip'], before['height'], before['profileSha256'], parent['nu8Activation'],
           consensus['activations']['nu8'], parent['stop'], parent['decision']],
          [step['parent'], height - 1, profile, activation, activation, consensus.get('nu8Stop'), p.DECISION],
          name + ' checked predecessor and deployment')
    status, reason = step['expect']['status'], step['expect']['reason']
    expected = REFUSALS.get(name, ('ok', ''))
    if name in NOTES and (status, reason) == ('rejected', 'shielded authorization'):
        expected = status, reason  # Also the frozen well-associated provider fault on the good original.
    exact([status, reason], list(expected), name + ' frozen result')
    success = status == 'ok'
    phase = {'funding': 1, 'header context': 2, 'pqScript': 3, 'sigops': 3,
             'shielded authorization': 4, '': 7}[reason]
    reached = stages.MILESTONES[:phase]
    fields = stages.BASE | ({'charges'} if success else {'reason'})
    if phase < 3:
        fields.add('earlySource')
    if phase >= 3:
        fields.update({'equihash', *stages.PLANNED})
    if phase >= 4:
        fields.update(('shielded', 'recovery'))
    if phase == 7:
        fields.add('history')
    exact(set(attempt), fields, name + ' exact reached-work fields')
    exact([attempt['status'], attempt.get('reason', ''), attempt['stages'], attempt['generation'], attempt['parent'],
           attempt['height'], attempt['receivedAt'], attempt['profile']],
          [status, reason, reached, generation, step['parent'], height, original['receivedAt'], profile],
          name + ' reached-work envelope')
    cut = {'profile': profile, 'parentId': raw[4:36].hex(), 'parent': str(height - 1), 'height': str(height),
           'activation': str(activation), 'maxSubsidy': str(consensus['subsidy']['maxSubsidy']),
           'revision': 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'}
    parsed = p.block.expected({'id': 'broad-state', 'job': generation, 'sourceHex': original['sourceHex'],
                               'start': 0, 'limit': len(raw), 'countBudget': 100, 'budget': 2000000,
                               'context': {'history': before['history']['root'], 'epoch': p.BRANCH,
                                           'mode': 'historyAuthorization', 'cut': cut}})
    exact([parsed['status'], parsed.get('contextCheck'), parsed.get('duplicateTxids'), parsed.get('legacyTailMutated')],
          ['ok', 'ok', False, False], name + ' original header commitments')
    parsed['headerRawHex'] = parsed['header']['rawHex']
    occurrences = parsed['occurrences']
    versions = VERSIONS[name]
    exact([o['format'] for o in occurrences], [f'v{v}' for v in versions], name + ' formats and multiplicity')
    tip, header, n, k = _header(raw, historical, original['receivedAt'], height, reason)
    exact(parsed['headerRawHex'], header.hex(), name + ' parsed header span')
    if phase != 7:
        exact([attempt['sapling'], attempt['action']], [[], []], name + ' premature tree work')
    counts = {kind: {'success': 0, 'rejection': 0} for kind in ('old', 'legacy', 'pq', *p.POOLS)}
    summary = {'stages': reached, 'formats': versions, 'equihash': int(phase >= 3), 'counts': counts,
               'shieldedRoles': [], 'dependencies': [], 'treeCalls': dict.fromkeys(('sapling', 'action'), 0)}
    if phase < 3:
        exact(attempt['earlySource'], fingerprint, name + ' early original')
    else:
        exact(attempt['equihash'], {'request': {'job': generation, 'n': n, 'k': k, 'raw': header.hex()}, 'valid': True},
              name + ' Equihash exchange')
        exact(attempt['scope'], {'block': tip, 'fingerprint': fingerprint, 'generation': generation, 'session': session},
              name + ' attempt source scope')
        exact(attempt['revision'], 'a2273ec795575a5d2e509fedec37b771c610b598', name + ' selected economics')
    projected = p._project_transactions(parent['entries'], parsed, height, p._anchor_sets(historical))
    _, resolved, effects, _ = projected
    # Decoded work includes disabled Actions and inactive dummy outputs. It
    # must not be mistaken for verified work or for an installed state delta.
    summary['transparent'] = [
        {'format': version, 'inputs': [coin['kind'] for coin in spent],
         'outputs': [coin['kind'] for coin in created]}
        for version, (_, spent, created, *_) in zip(versions, resolved, strict=True)]
    summary['bundles'] = {
        pool: ({'spends': len(event['nullifiers']), 'outputs': len(event['leaves'])}
               if pool == 'sapling' else {'actions': len(event['leaves'])})
        for pool, event in effects.items()}
    for pool, event in effects.items():
        if event['nullifiers']:
            p._next_nullifiers(historical['maps'][pool + 'Nullifiers'], event['nullifiers'], pool)
    scheduled, additional, locks = p.subsidy_terms(consensus, height, before['nsmValueBalance'])
    summary['funding'] = {'scheduled': scheduled, 'additional': additional, 'deferred': locks[0], 'fdldf': locks[1]}
    if reason == 'funding':
        _funding_separator(name, occurrences[0], resolved, scheduled, additional, locks, consensus)
    if phase < 3:
        if reason == 'header context':
            p.check_coinbase(consensus, height, occurrences[0], resolved[0], scheduled + additional, locks,
                             sum(r[4] for r in resolved))
        return summary, None
    exact([attempt['deferred'], attempt['fdldf']], list(locks), name + ' deposits')
    q = {'id': f'{session}:{generation}', 'epoch': str(p.BRANCH), 'job': str(generation), 'budget': '2000000'}
    rows = stages.check_resolution(name, attempt['resolution'], parent, cut, occurrences, resolved, raw, q, locks)
    frames = [stages.coins._frame(q, stages.original_tx(o, i)) for i, o in enumerate(occurrences)]
    old = scripts.check_scripts(name, name, attempt, occurrences, frames, rows, broad=True,
                                pq_false=(5, 1) if name == 'h603-chain-bad' else None)
    transparent = attempt['transparent']
    _dependencies(name, rows, lineage, old, transparent, q, lane.get('donor'))
    charge = scripts.charges(frames, rows, transparent['pq'])
    if name in CHAIN:
        total = {'h603-chain-limit': 20000, 'h603-chain-excess': 20001}.get(name, 5)
        exact(charge, {'total': total, 'pq': 2, 'p2sh': 0, 'dynamic': 2, 'covered': 15716}, name + ' planned charges')
    summary['computedCharges'] = charge
    summary['chargeReached'] = reason != 'pqScript'
    summary['dependencies'] = [[{k: c[k] for k in ('hash', 'index', 'kind', 'created', 'creator', 'version', 'value')}
                                for c in row['spent']] for row in rows]
    counts['old']['success'] = len(old)
    summary['oldVerificationSites'] = [[r['transaction'], r['input'], e['result']]
                                       for r in old for e in r['events'] if e['kind'] == 'verify']
    for kind in ('legacy', 'pq'):
        for site in transparent[kind]:
            for event in site['events']:
                if kind == 'legacy' and event['kind'] == 'verify':
                    counts[kind]['success' if event['result'] else 'rejection'] += 1
                elif kind == 'pq' and event['operation'] == 'verify':
                    counts[kind]['success' if event['accepted'] else 'rejection'] += 1
    if phase < 4:
        return summary, None
    stages.check_jobs(name, name, attempt, raw, occurrences, q, rows, cut,
                      jobs=NOTE_JOBS if name in NOTES else stages.JOBS.get(name, []),
                      false_site=(1, 'orchard', 'binding', None) if not success else None)
    stages.check_recovery(name, name, attempt, raw, occurrences)
    if name in NOTES:
        _note_contract(name, rows, resolved, attempt['shielded'])
    for job in attempt['shielded']:
        req = job['request']
        scope = req['scope']
        for call in job['response']['calls']:
            pool = req['pool']
            accepted = call['accepted']
            counts[pool]['success' if accepted else 'rejection'] += 1
            summary['shieldedRoles'].append([int(scope['ordinal']), pool, call['role'], call['index'], accepted])
    summary['recovery'] = len(attempt['recovery'])
    if phase != 7:
        return summary, None
    stages.need(charge['total'] <= 20000, name + ' consensus charge limit')
    exact(attempt['charges'], charge, name + ' reached charges')
    history, child_trees = _construct_history(inputs, lane, lineage, step, parsed, projected, before, transcript)
    exact(attempt['history'], {'leaves': height - activation + 1, 'branch': p.BRANCH,
                              'nodes': history['nodeCount'], 'root': history['root']}, name + ' private MMR')
    runtime.check(attempt, before, effects, tip, fingerprint, transcript)
    summary['treeCalls'] = {kind: len(attempt[kind]) for kind in ('sapling', 'action')}
    summary['history'] = attempt['history']
    return summary, (raw, parsed, projected, history, child_trees)


def check_attempt(inputs, lane, step, parent, attempt, transcript, lineage, *, session, generation):
    """Check a selector attempt independently of whether it is ever installed."""
    return _check_attempt(inputs, lane, step, parent, attempt, transcript, lineage, session, generation)[0]


def check_step(inputs, lane, step, previous, now, transcript, lineage):
    """Check one acceptance attempt and the resulting complete observation."""
    try:
        attempt, = now['attempts']
        parent = previous['observed']
        reached, constructed = _check_attempt(inputs, lane, step, parent, attempt, transcript, lineage,
                                              previous['session'], previous['generation'])
        if constructed is not None:
            raw, parsed, projected, history, child_trees = constructed
            p.check_child(Path(inputs), parent, now['observed'], step['case'], raw, step['height'], history,
                          activation=lane['activation'], stop=parent['stop'], parsed=parsed,
                          projected=projected, child_trees=child_trees)
        else:
            exact(now['observed'], parent, step['case'] + ' unchanged after private work')
        before, after = (image['historical']['snapshot'][0]['state'] for image in (parent, now['observed']))
        reached['installedDeltas'] = {key: after[key] - value for key, value in before.items()
                                      if key.endswith(('ValueBalance', 'LeafCount')) and after[key] != value}
        if now['observed']['fdldf'] != parent['fdldf']:
            reached['installedDeltas']['fdldf'] = now['observed']['fdldf'] - parent['fdldf']
        return {'case': step['case'], 'status': attempt['status'], 'reason': attempt.get('reason', ''),
                'height': step['height'], 'rawSha256': step['rawSha256'],
                'stateSha256': canonical_sha(now['observed'], lf=False), **reached}
    except (KeyError, TypeError, IndexError) as exc:
        raise ValueError(step['case'] + ' malformed acceptance observation') from exc
