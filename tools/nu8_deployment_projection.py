"""Independent complete-state projection for transparent deployment campaigns.

The initial replay is an externally supplied historical observation, not an
independent proof of ancestry. Every modern child is derived from that checked
parent and the original source bytes. Shielded-changing blocks are unsupported.
"""
from copy import deepcopy
from hashlib import sha256
import json

import nu8_acceptance_projection as p
import nu8_deployment_reference as reference
import nu8_deployment_resolution as resolution
import nu8_deployment_trees as trees
import nu8_header_provider as headers
from nu8_acceptance_exact import exact
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource

OBS = {'historical', 'entries', 'fdldf', 'decision', 'nu8Activation', 'stop'}
HIST = {'headerWork', 'maps', 'modern', 'nsmRaw', 'profile', 'saplingActive', 'snapshot'}
MAPS = {'utxos', 'prefix', 'sproutAnchors', 'sproutNullifiers', 'saplingAnchors',
        'saplingNullifiers', 'orchardAnchors', 'orchardNullifiers', 'ironwoodAnchors', 'ironwoodNullifiers'}
STATE = {'chainWork', 'deferredValueBalance', 'era', 'height', 'history', 'inactiveComponents',
         'nsmValueBalance', 'profileId', 'profileSha256', 'tip', 'transparentValueBalance'} | {
             pool + field for pool in ('sprout', 'sapling', 'orchard', 'ironwood')
             for field in ('Frontier', 'LeafCount', 'Root', 'ValueBalance')}


def _entries(entries):
    p._table(entries)
    exact(entries, sorted(entries, key=lambda x: (x['hash'], x['index'])), 'typed inventory order')


def _map(rows):
    # JSON serialization retains the distinction between booleans and integers.
    return {k: json.dumps(v, sort_keys=True, separators=(',', ':')) for k, v in p._mapping(rows).items()}


def _consistent(o, profile, digest):
    exact(set(o), OBS, 'observation schema')
    h = o['historical']
    exact(set(h), HIST, 'historical schema')
    exact(set(h['maps']), MAPS, 'historical map schema')
    s = h['snapshot'][0]['state']
    exact(set(s), STATE, 'state schema')
    exact(h['profile'], {'profileId': profile['profileId'], 'profileSha256': digest,
                         'zebraCompatible': profile['network']['zebraCompatible'],
                         'consensus': profile['consensus']}, 'deployment profile')
    exact([s['profileId'], s['profileSha256'], o['decision'], o['nu8Activation'], o['stop']],
          [profile['profileId'], digest, p.DECISION, profile['consensus']['activations']['nu8'],
           profile['consensus'].get('nu8Stop')], 'immutable deployment context')
    exact(h['snapshot'][0], {'schemaVersion': 2, 'outcome': 'snapshot_begin', 'state': s,
                             'storedNsmValueBalance': s['nsmValueBalance']}, 'snapshot begin')
    exact(h['nsmRaw'], s['nsmValueBalance'], 'redundant reserve')
    _entries(o['entries'])
    exact(_map(h['maps']['utxos']), _map(p._legacy_map(o['entries'])), 'legacy inventory')
    peaks = p._page_contents(h['snapshot']).get('historyPeaks', [])
    history = dict(s['history'], peaks=peaks)
    p._snapshot_consistency(h, history)
    pages = p._page_contents(h['snapshot'])
    for component, rows in h['maps'].items():
        p._mapping(rows)
        exact([k for k, _ in rows], sorted(k for k, _ in rows), 'map ordering ' + component)
        if component in ('utxos', 'prefix', 'sproutAnchors'):
            expected = [v for _, v in rows]
        elif component.startswith(('orchard', 'ironwood')):
            expected = [{'key': k, 'value': v} for k, v in rows]
        else:
            expected = [k for k, _ in rows]
        exact(pages.get(component, []), expected, 'snapshot ordering ' + component)
    order = ('headers', 'utxos', 'sproutAnchors', 'sproutNullifiers', 'saplingAnchors',
             'saplingNullifiers', 'historyPeaks', 'prefix', 'orchardAnchors', 'orchardNullifiers',
             'ironwoodAnchors', 'ironwoodNullifiers')
    components = [row['component'] for row in h['snapshot'][1:-1]]
    exact(components, sorted(components, key=order.index), 'snapshot component ordering')
    modern = h['modern']
    modern_pages = p._page_contents([None, *modern['pages'], None])
    modern_order = ('orchardAnchors', 'orchardNullifiers', 'ironwoodAnchors', 'ironwoodNullifiers')
    components = [row['component'] for row in modern['pages']]
    exact(components, sorted(components, key=modern_order.index), 'modern component ordering')
    for component in modern_order:
        exact(modern_pages.get(component, []),
              [{'key': k, 'value': v} for k, v in h['maps'][component]],
              'modern page ordering ' + component)
    return s


class Projection:
    def __init__(self, profile, digest, initial):
        self.profile, self.digest = profile, digest
        _consistent(initial, profile, digest)
        self.frontier = HistoryFrontier(HistoryEpoch(3, p.BRANCH))

    def accept(self, previous, after, raw, *, attempt, session, generation):
        old = previous['historical']
        before = _consistent(previous, self.profile, self.digest)
        new = after['historical']
        height = before['height'] + 1
        parsed = p._parsed(raw)
        occurrences = parsed['occurrences']
        formats = [x['format'] for x in occurrences]
        if formats not in (['v5'], ['v6'], ['v7'], ['v7', 'v5'], ['v5', 'v7']):
            raise ValueError('unsupported deployment transaction family')
        entries, frames, effects, counts = p._project_transactions(previous['entries'], parsed, height)
        if any(event['leaves'] or event['nullifiers'] for event in effects.values()):
            raise ValueError('shielded-changing deployment block is unsupported')
        consensus = self.profile['consensus']
        for stream in consensus['subsidy']['fundingStreams']:
            if stream['startHeight'] <= height < stream['endHeight']:
                expected_kind = {2: 'transparent', 3: 'deferred'}.get(stream['id'])
                if expected_kind is None or {r['kind'] for r in stream['recipients']} != {expected_kind}:
                    raise ValueError('unsupported active funding recipients')
        plan = reference.rewards(consensus, height, before['nsmValueBalance'])
        # Exact generated coinbase bytes bind the economic fields and output script.
        import nu8_suffix as suffix
        import v7_transparent_cases as transparent
        outputs = [transparent.legacy(plan['claim'], b'\x51')]
        version = int(formats[0][1:])
        tx = (suffix.v7_coinbase(p.BRANCH, height, plan['subsidy'], plan['deposits'], outputs)
              if version == 7 else suffix.old_coinbase(version, p.BRANCH, height, outputs))
        exact(bytes.fromhex(occurrences[0]['rawHex']), tx, 'coinbase source and economics')
        if len(frames) == 2:
            cb, spent, out, balances, fee, removal = frames[1]
            if (cb or len(spent) != 1 or len(out) != 1 or fee != 0 or removal != 0
                    or any(balances) or spent[0]['kind'] != 'legacy'
                    or out[0]['kind'] != 'legacy' or out[0]['script'] != '51'
                    or int(spent[0]['value']) != int(out[0]['value'])):
                raise ValueError('mixed spend must be one zero-fee transparent transfer to OP_TRUE')
            if formats == ['v7', 'v5']:
                if spent[0]['script'] != '51':
                    raise ValueError('V5 mixed spend requires an OP_TRUE donor')
            else:
                coin = spent[0]
                if (p._display(coin['hash']) != 'a8dce05be96a65be909bafdaaab7f59a248bf0b1d8694273830b970fcbef9fe0'
                        or int(coin['index']) != 0
                        or coin['created'] != '426' or coin['coinbase'] or int(coin['value']) != 6939444
                        or coin['script'] != '76a9140ada1792c85edf8f4ec5a867105457f8db03712188ac'):
                    raise ValueError('wrong signed historical donor')
                value = int(coin['value'])
                def build(script):
                    point = bytes.fromhex(coin['hash']) + int(coin['index']).to_bytes(4, 'little') + b'\xff' * 4
                    return suffix.v7_transaction(p.BRANCH, legacy_inputs=[(point, value)],
                        legacy_outputs=[transparent.legacy(value, b'\x51')], unlocks=[script], fee=0)
                secret, public = suffix.historical_test_key()
                signed = suffix.sign_legacy_input(build, [coin], p.BRANCH, 1, secret, public)['transaction']
                exact(bytes.fromhex(occurrences[1]['rawHex']), signed, 'signed donor authorization at ordinal 1')
        header = bytes.fromhex(parsed['headerRawHex'])
        exact(header[4:36][::-1].hex(), before['tip'], 'source parent')
        tip = sha256(sha256(header).digest()).digest()[::-1].hex()
        bits = int.from_bytes(header[104:108], 'little')
        shift = 8 * ((bits >> 24) - 3)
        target = (bits & 0x7fffff) << shift if shift >= 0 else (bits & 0x7fffff) >> -shift
        if bits & 0x800000 or not 0 < target < 1 << 256:
            raise ValueError('invalid history target')
        work = (1 << 256) // (target + 1)
        roots = tuple(bytes.fromhex(p._display(before[pool + 'Root'])) for pool in p.POOLS)
        leaf = HistorySource(bytes.fromhex(tip)[::-1], header[100:108], tuple(counts), (0, 0)).leaf(
            height, roots, self.frontier.epoch)
        frontier = self.frontier.append(leaf)
        history = frontier.cache()
        meta = deepcopy(before)
        deposits = dict(plan['deposits'])
        meta.update(height=height, tip=tip, era='unsupported', chainWork=str(int(before['chainWork']) + work),
                    nsmValueBalance=plan['reserve'],
                    deferredValueBalance=before['deferredValueBalance'] + deposits.get(0, 0),
                    history={k: v for k, v in history.items() if k != 'peaks'})
        for _, spent, out, balances, _, _ in frames:
            meta['transparentValueBalance'] += sum(int(c['value']) for c in out) - sum(int(c['value']) for c in spent)
            for pool, balance in zip(p.POOLS, balances):
                meta[pool + 'ValueBalance'] -= balance
        _consistent(after, self.profile, self.digest)
        exact(new['snapshot'][0], {'schemaVersion': 2, 'outcome': 'snapshot_begin', 'state': meta,
                                   'storedNsmValueBalance': plan['reserve']}, 'complete installed state')
        exact(after['fdldf'], previous['fdldf'] + deposits.get(1, 0), 'future lockbox')
        exact(after['entries'], sorted(entries, key=lambda x: (x['hash'], x['index'])), 'typed inventory')
        exact(new['saplingActive'], old['saplingActive'], 'sapling activation')
        exact(new['headerWork'], (old['headerWork'] + [work])[-len(old['headerWork']):], 'header work')
        window = p._snapshot_consistency(new, history)
        old_headers = p._page_contents(old['snapshot']).get('headers', [])
        exact(window, (old_headers + [{'hash': tip, 'time': int.from_bytes(header[100:104], 'little'),
                                       'nBits': bits}])[-len(old_headers):], 'header window')
        expected = deepcopy(old['maps'])
        expected['utxos'] = p._legacy_map(entries)
        expected['prefix'].append([height, {'height': height, 'blockHash': tip, 'rawSha256': sha256(raw).hexdigest()}])
        for pool in p.POOLS:
            key = pool + 'Anchors'
            rows = p._mapping(expected[key])
            rows[json.dumps(meta[pool + 'Root'])] = meta[pool + 'Root']
            expected[key] = [[json.loads(k), v] for k, v in rows.items()]
        rows = p._mapping(expected['sproutAnchors'])
        rows[json.dumps(meta['sproutRoot'])] = {'root': meta['sproutRoot'], 'frontier': meta['sproutFrontier'],
                                                 'leafCount': meta['sproutLeafCount']}
        expected['sproutAnchors'] = [[json.loads(k), v] for k, v in rows.items()]
        for key in MAPS:
            exact(_map(new['maps'][key]), _map(expected[key]), 'map ' + key)
        # Observing the right child does not establish that the recorded work
        # belonged to this source, parent and generation.
        fingerprint = sha256(raw).hexdigest()
        exact(attempt['scope'], dict(block=tip, fingerprint=fingerprint, session=session,
                                     generation=generation), 'foreign successful response')
        exact(attempt['revision'], 'a2273ec795575a5d2e509fedec37b771c610b598', 'deployment ZIP revision')
        pow_params = consensus['pow']
        n, k = pow_params['equihashN'], pow_params['equihashK']
        exact(attempt['equihash'], dict(request=dict(job=generation, n=n, k=k, raw=header.hex()),
                                        valid=True), 'deployment Equihash record')
        if (n, k) != (200, 9) or len(header) != 1487 or not headers.verify(header, n, k):
            raise ValueError('deployment Equihash solution')
        resolution.check(attempt, session=session, generation=generation, profile=self.profile,
                         digest=self.digest, previous=previous, raw=raw, parsed=parsed,
                         frames=frames, entries=entries, plan=plan)
        exact(attempt['history'], dict(branch=p.BRANCH, leaves=history['leafCount'],
                                       nodes=history['nodeCount'], root=history['root']),
              'deployment history record')
        trees.check(attempt, before=before, effects=effects, candidate=tip, fingerprint=fingerprint)
        self.frontier = frontier
