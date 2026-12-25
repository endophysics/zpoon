"""Independent, source-bound checks for the configured NU8 campaign.

The parent is a previously checked observation, not an arbitrary trusted snapshot.
The historical baseline is the checked H599 replay.  Source readers and the
shielded primitive transcript are reference implementations, not acceptance
certificates or a comparison with a modern production node.
"""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path

import fees_reference as fees
import nu8_deployment_reference as economics
import typed_coin_reference as coins
import v7_block_reference as block
import v7_shielded_reference as shielded
import v7_state_tree_reference as trees
import v5_cases
import v6_reference
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource

DECISION = 'decision:nu8-conformance-2026-12-21'
BRANCH = 0x42e13092
FUNDED_PROFILE = Path(__file__).resolve().parents[1] / 'fixtures/nu8-economics/configured-regtest-nu8-funded.json'
LIVE_PROFILE = FUNDED_PROFILE.parents[1] / 'nu8-acceptance/configured-regtest-nu8-history.json'
POOLS = ('sapling', 'orchard', 'ironwood')
PRIMARY = ('h600', 'h601', 'h602', 'h603')
LIVE = tuple('live-' + n for n in PRIMARY)
BRANCHES = (PRIMARY + ('h604-continuation',), PRIMARY[:3] + ('h603-v7',), ('h600-competing',), ('funded-h600',),
            LIVE, ('live-competing-h600', 'live-competing-h601'),
            ('h600-coinbase-removal',), ('h600-sigops-limit',))


def lineage(name):
    for branch in BRANCHES:
        if name in branch:
            return branch[:branch.index(name) + 1]
    raise ValueError('unsupported campaign block: ' + name)


def prefix(name):
    return 'LivePrefix' if name.startswith('live-') else 'Prefix-complete'


def _eq(label, actual, expected):
    if type(actual) is not type(expected):
        raise ValueError(f'{label}: observed type differs from independent projection')
    if isinstance(expected, dict):
        if actual.keys() != expected.keys():
            raise ValueError(f'{label}: observed keys differ from independent projection')
        for key in expected:
            _eq(label, actual[key], expected[key])
    elif isinstance(expected, (list, tuple)):
        if len(actual) != len(expected):
            raise ValueError(f'{label}: observed length differs from independent projection')
        for a, b in zip(actual, expected):
            _eq(label, a, b)
    elif actual != expected:
        raise ValueError(f'{label}: observed value differs from independent projection')


def _display(raw):
    return bytes.fromhex(raw)[::-1].hex()


def _typed_legacy(c):
    return {'hash': c['hash'], 'index': c['index'],
            'payload': {'kind': 'legacy', 'value': c['value'], 'scriptPubKey': c['scriptPubKey']},
            'created': c['originHeight'], 'coinbase': c['coinbase'],
            'version': c['originVersion'], 'creator': None}


def _table(entries):
    table = {}
    for c in entries:
        k = (c['hash'], c['index'])
        if k in table:
            raise ValueError('duplicate typed outpoint')
        table[k] = c
    return table


def check_initial(root: Path, observed: dict, origin='h599'):
    """Check every H599 coordinate against the genuine historical observation."""
    root = Path(root)
    expected = json.loads((root / prefix(origin) / 'h599.json').read_text())['state']
    if origin == 'live-h599':
        raw = LIVE_PROFILE.read_bytes()
        profile = json.loads(raw)
        _eq('funded genesis identity', expected['profile']['profileSha256'], sha256(raw).hexdigest())
        _eq('funded genesis deployment', expected['profile']['consensus'], profile['consensus'])
        _eq('funded genesis activation', expected['profile']['consensus']['activations']['nu8'], 600)
    else:
        expected['profile']['consensus']['activations']['nu8'] = 600
    if origin == 'funded-h599':
        raw = FUNDED_PROFILE.read_bytes()
        profile = json.loads(raw)
        digest = sha256(raw).hexdigest()
        expected['profile'].update(profileId=profile['profileId'], profileSha256=digest,
                                   zebraCompatible=profile['network']['zebraCompatible'], consensus=profile['consensus'])
        expected['snapshot'][0]['state'].update(profileId=profile['profileId'], profileSha256=digest)
        expected['modern']['profileSha256'] = digest
    _eq('initial fields', set(observed), {'historical', 'entries', 'fdldf', 'decision', 'nu8Activation', 'stop'})
    _eq('historical H599 with activation overlay', observed['historical'], expected)
    _eq('initial typed inventory', _table(observed['entries']),
        _table([_typed_legacy(c) for _, c in expected['maps']['utxos']]))
    _eq('initial FDLDF', observed['fdldf'], 0)
    _eq('decision', observed['decision'], DECISION)
    _eq('activation', observed['nu8Activation'], 600)
    _eq('stop', observed['stop'], expected['profile']['consensus'].get('nu8Stop'))


def _source(raw):
    return {'bytes': raw.hex(), 'start': '0', 'limit': str(len(raw))}


def _parsed(raw):
    result = block.expected({'id': 'independent-projection', 'job': 1, 'sourceHex': raw.hex(),
                             'start': 0, 'limit': len(raw), 'countBudget': 100,
                             'budget': 2000000, 'framingOnly': True})
    if result.get('status') != 'ok':
        raise ValueError('cannot frame original block')
    return result


def _coin(c):
    p = c['payload']
    result = {'hash': _display(c['hash']), 'index': str(c['index']), 'kind': p['kind'],
              'value': str(p['value']), 'created': str(c['created']), 'coinbase': c['coinbase'],
              'version': str(c['version']), 'creator': None}
    if p['kind'] == 'legacy':
        result['script'] = p['scriptPubKey']
    elif p['kind'] == 'pq':
        result.update(format=str(p['format']), scheme=str(p['scheme']), commitment=_display(p['commitment']))
    else:
        raise ValueError('unknown coin kind')
    return result


def _entry(c):
    payload = {'kind': c['kind'], 'value': int(c['value'])}
    if c['kind'] == 'legacy':
        payload['scriptPubKey'] = c['script']
    else:
        payload.update(format=int(c['format']), scheme=int(c['scheme']), commitment=_display(c['commitment']))
    return {'hash': _display(c['hash']), 'index': int(c['index']), 'payload': payload,
            'created': int(c['created']), 'coinbase': c['coinbase'],
            'version': int(c['version']), 'creator': None}


def _legacy_events(detail, version):
    """Extract actual old-format note effects in original transaction order."""
    result = {pool: {'leaves': [], 'nullifiers': [], 'anchor': None}
              for pool in ('sapling', 'orchard', 'ironwood')}
    sap = detail['sapling']
    result['sapling']['leaves'] = [x['cmu']['wireHex'] for x in sap['outputs']]
    result['sapling']['nullifiers'] = [x['nullifier']['wireHex'] for x in sap['spends']]
    if sap['spends']:
        result['sapling']['anchor'] = sap['sharedAnchor']['wireHex']
    for pool in (('orchard', 'ironwood') if version == 6 else ('orchard',)):
        bundle = detail[pool]
        if bundle['actions']:
            result[pool]['anchor'] = bundle['anchor']['wireHex']
            result[pool]['nullifiers'] = [x['nullifier']['wireHex'] for x in bundle['actions']]
            result[pool]['leaves'] = [x['cmx']['wireHex'] for x in bundle['actions']]
    return result


def _modern_event(p):
    if p['status'] not in ('absent', 'projected'):
        raise ValueError('opaque shielded bundle')
    sapling = int(p['type']) == 2
    inputs = p.get('spends' if sapling else 'actions', [])
    outputs = p.get('outputs' if sapling else 'actions', [])
    return {'anchor': p['anchor'][2] if inputs else None,
            'nullifiers': [item[1][1][2] for item in inputs],
            'leaves': [item[1][1 if sapling else 3][2] for item in outputs]}


def _modern_pools(source):
    budget = dict.fromkeys(('perMap', 'entries', 'payload', 'totalPayload', 'items'), '2000000')
    decoded = shielded.observe({**source, 'budget': budget})
    if 'error' in decoded:
        raise ValueError('shielded source parse')
    return decoded['pools']


def _note_effects(parsed):
    """Project ordered effects and per-pool transaction counts without resolving coins."""
    counts = [0] * len(POOLS)
    effects = {pool: {'leaves': [], 'nullifiers': []} for pool in POOLS}
    for occurrence in parsed['occurrences']:
        tx = bytes.fromhex(occurrence['rawHex'])
        version = occurrence['format']
        if version == 'v7':
            items = (_modern_event(pool) for pool in _modern_pools(_source(tx)))
        elif version in ('v5', 'v6'):
            parser = v5_cases.parse_v5 if version == 'v5' else v6_reference.parse_v6
            items = _legacy_events(parser(tx, 0, len(tx)), int(version[1])).values()
        else:
            raise ValueError('unsupported history transaction format')
        for i, (pool, event) in enumerate(zip(POOLS, items, strict=True)):
            counts[i] += bool(event['leaves'] or event['nullifiers'])
            for k, stream in effects[pool].items():
                stream.extend(event[k])
    return effects, counts


def _pool_trees(state):
    return {p: {'root': _display(state[p + 'Root']), 'frontier': state[p + 'Frontier'],
                'count': state[p + 'LeafCount']} for p in POOLS}


def _anchor_sets(historical):
    return {p: {k for k, _ in historical['maps'][p + 'Anchors']} for p in POOLS}


def _next_nullifiers(rows, wires, pool):
    seen = _mapping(rows)
    for wire in wires:
        key = _display(wire)
        encoded = json.dumps(key)
        if encoded in seen:
            raise ValueError('duplicate ' + pool + ' nullifier')
        seen[encoded] = key
    return seen


def _project_transactions(parent, parsed, height, anchor_sets=None):
    converted = [_coin(c) for c in parent]
    inventory = {(c['hash'], int(c['index'])): c for c in converted}
    if len(inventory) != len(parent):
        raise ValueError('duplicate parent coin')
    frames = []
    effects = {pool: {'nullifiers': [], 'leaves': []} for pool in ('sapling', 'orchard', 'ironwood')}
    counts = [0, 0, 0]
    q = {'id': 'projection', 'epoch': str(BRANCH), 'job': '1', 'budget': '2000000'}
    for ordinal, occ in enumerate(parsed['occurrences']):
        raw = bytes.fromhex(occ['rawHex'])
        tx = {'source': _source(raw), 'ordinal': str(ordinal), 'selection': None}
        version, txid, cb, inputs, outputs, detail = coins._frame(q, tx)
        if cb != (ordinal == 0):
            raise ValueError('coinbase occurrence')
        spent = []
        for digest, index, kind in inputs:
            c = inventory.pop((digest, index), None)
            if c is None or c['kind'] != kind:
                raise ValueError('missing or wrong-kind spent coin')
            if c['coinbase'] and int(c['created']) + 100 > height:
                raise ValueError('immature coinbase')
            spent.append(c)
        for index, out in enumerate(outputs):
            c = {'hash': txid, 'index': str(index), **out, 'created': str(height),
                 'coinbase': cb, 'version': str(version), 'creator': str(ordinal)}
            if coins._eligible(c):
                key = (txid, index)
                if key in inventory:
                    raise ValueError('overwritten outpoint')
                inventory[key] = c
        if version == 7:
            declared = fees.declared(tx['source'])
            pools = _modern_pools(tx['source'])
            balances = [int(p.get('balance', '0')) for p in pools]
            extracted = {pool: _modern_event(p) for pool, p in zip(POOLS, pools, strict=True)}
            fee, removal = declared['fee'], declared['removal']
            _eq('declared transparent delta', declared['deltas'].get(0, 0),
                sum(int(c['value']) for c in spent) - sum(int(c['value']) for c in outputs))
            for pool_type, balance in enumerate(balances, 2):
                _eq('declared pool delta', declared['deltas'].get(pool_type, 0), balance)
            if not cb:
                _eq('transaction fee and removal',
                    sum(int(c['value']) for c in spent) - sum(int(c['value']) for c in outputs) + sum(balances),
                    fee + removal)
        else:
            balances = [0 if detail[k]['valueBalance'] is None else int(detail[k]['valueBalance']['value'])
                        for k in ('sapling', 'orchard')]
            balances.append(0 if version == 5 or detail['ironwood']['valueBalance'] is None
                            else int(detail['ironwood']['valueBalance']['value']))
            extracted = _legacy_events(detail, version)
            fee = 0 if cb else sum(int(c['value']) for c in spent) - sum(int(c['value']) for c in outputs) + sum(balances)
            removal = 0
        for i, pool in enumerate(POOLS):
            event = extracted[pool]
            if event['anchor'] is not None and anchor_sets is not None and _display(event['anchor']) not in anchor_sets[pool]:
                raise ValueError('unknown ' + pool + ' parent anchor')
            if event['leaves'] or event['nullifiers']:
                counts[i] += 1
            effects[pool]['leaves'].extend(event['leaves'])
            effects[pool]['nullifiers'].extend(event['nullifiers'])
        frames.append((cb, spent, outputs, balances, fee, removal))
    return [_entry(c) for c in inventory.values()], frames, effects, counts


def _tree(root, name, raw, before, leaves, nullifiers=None, pool='ironwood', *, generated=False):
    if not leaves:
        return dict(before)
    if pool == 'ironwood':
        name = 'live-h602' if name.startswith('live-') else 'h602'
    witness = root / 'ShieldedFixtures' / f'{name}-{pool}.json'
    evidence = json.loads(witness.read_text())
    if generated:
        # Generated blocks may change unrelated transparent bytes, never the
        # authenticated shielded transition. Bind both parent and effects.
        matches = [row for row in evidence['blocks']
                   if row['parent'] == before and row['commitmentsWire'] == leaves
                   and (nullifiers is None or row['nullifiersWire'] == nullifiers)]
    else:
        matches = [row for row in evidence['blocks'] if row['sha256'] == sha256(raw).hexdigest()]
    if len(matches) != 1:
        raise ValueError(f'{name}: missing source-bound tree evidence')
    row = matches[0]
    _eq('tree parent', row['parent'], before)
    _eq('original commitment stream', row['commitmentsWire'], leaves)
    if nullifiers is not None:
        _eq('original nullifier stream', row['nullifiersWire'], nullifiers)
    with trees.Trees(transcript=evidence['compressionCalls']) as provider:
        child = provider.append(pool, before, leaves)
    _eq('independent tree reconstruction', child, row['child'])
    native = row['nativeWholeTree']
    _eq('native whole-tree comparison',
        (native['count'], native['frontier'], native['root']),
        (child['count'], child['frontier'], _display(child['root'])))
    return child


def _history(root, name, *, challenge=None, lineage_frames=None):
    """Rebuild the NU8 epoch MMR from original blocks, never a candidate MMR."""
    names = lineage(name) if lineage_frames is None else [item['case'] for item in lineage_frames]
    initial = json.loads((root / prefix(name) / 'h599.json').read_text())['state']['snapshot'][0]['state']
    pools = _pool_trees(initial)
    epoch = HistoryEpoch(3, BRANCH)
    frontier = HistoryFrontier(epoch)
    previous = initial['tip']
    for number, item in enumerate(names, 600):
        frame = None if lineage_frames is None else lineage_frames[number - 600]
        raw = ((root / 'MixedFixtures' / (item + '.raw')).read_bytes() if frame is None
               else bytes.fromhex(frame['frame']['sourceHex']))
        parsed = _parsed(raw)
        header = bytes.fromhex(parsed['headerRawHex'])
        _eq('history parent', header[4:36][::-1].hex(), previous)
        previous = sha256(sha256(header).digest()).digest()[::-1].hex()
        effects, counts = _note_effects(parsed)
        prior_ironwood = pools['ironwood']['root']
        generated = frame is not None and frame['role'] == 'generated'
        for pool, event in effects.items():
            pools[pool] = _tree(root, item, raw, pools[pool], event['leaves'],
                                event['nullifiers'] if generated else None, pool=pool, generated=generated)
        roots = tuple(bytes.fromhex(pools[p]['root']) for p in pools)
        if item == name and challenge is not None:
            if challenge == 'root':
                roots = (*roots[:2], bytes.fromhex(prior_ironwood))
            elif challenge == 'reset':
                frontier = HistoryFrontier(epoch)
            else:
                raise ValueError('unknown MMR control')
        source = HistorySource(bytes.fromhex(previous)[::-1], header[100:108], tuple(counts), (0, 0))
        frontier = frontier.append(source.leaf(number, roots, epoch))
    return frontier.cache()


def _mapping(rows):
    result = {}
    for key, value in rows:
        key = json.dumps(key, sort_keys=True, separators=(',', ':'))
        if key in result:
            raise ValueError('duplicate historical map key')
        result[key] = value
    return result


def _legacy_map(entries):
    rows = []
    for c in entries:
        p = c['payload']
        if p['kind'] == 'legacy':
            u = {'hash': c['hash'], 'index': c['index'], 'value': p['value'],
                 'scriptPubKey': p['scriptPubKey'], 'originHeight': c['created'],
                 'coinbase': c['coinbase'], 'originVersion': c['version']}
            rows.append(([c['hash'], c['index']], u))
    return rows


def _page_contents(snapshot):
    components = {}
    for row in snapshot[1:-1]:
        if set(row) != {'schemaVersion', 'outcome', 'component', 'ordinal', 'entries'}:
            raise ValueError('snapshot page fields')
        _eq('snapshot page envelope', (row['schemaVersion'], row['outcome']), (2, 'snapshot_page'))
        pages = components.setdefault(row['component'], [])
        _eq('snapshot page ordinal', row['ordinal'], len(pages))
        if not 0 < len(row['entries']) <= 256 or pages and len(pages[-1]) != 256:
            raise ValueError('invalid snapshot page size')
        pages.append(row['entries'])
    return {k: [x for page in pages for x in page] for k, pages in components.items()}


def _bag(rows):
    return sorted(json.dumps(x, sort_keys=True, separators=(',', ':')) for x in rows)


def _snapshot_consistency(historical, history):
    snapshot = historical['snapshot']
    pages = _page_contents(snapshot)
    maps = historical['maps']
    for component, rows in maps.items():
        if component == 'utxos':
            expected = [v for _, v in rows]
        elif component == 'prefix':
            expected = [v for _, v in rows]
        elif component == 'sproutAnchors':
            expected = [v for _, v in rows]
        elif component.startswith(('orchard', 'ironwood')):
            expected = [{'key': k, 'value': v} for k, v in rows]
        else:
            expected = [k for k, _ in rows]
        _eq('snapshot ' + component, _bag(pages.pop(component, [])), _bag(expected))
    _eq('snapshot history peaks', pages.pop('historyPeaks', []), history['peaks'])
    headers = pages.pop('headers', [])
    if pages:
        raise ValueError('unexpected snapshot component')
    counts = {k: len(v) for k, v in maps.items()}
    counts.update(headers=len(headers), historyPeaks=len(history['peaks']))
    _eq('snapshot end', snapshot[-1], {'schemaVersion': 2, 'outcome': 'snapshot_end', 'counts': counts})
    modern = historical['modern']
    _eq('modern keys', set(modern), {'schemaVersion', 'height', 'tip', 'profileSha256', 'pools', 'counts', 'pages'})
    _eq('modern envelope', (modern['schemaVersion'], modern['height'], modern['tip'], modern['profileSha256']),
        (2, snapshot[0]['state']['height'], snapshot[0]['state']['tip'], snapshot[0]['state']['profileSha256']))
    _eq('modern counts', modern['counts'], {k: len(maps[k]) for k in
        ('orchardAnchors', 'orchardNullifiers', 'ironwoodAnchors', 'ironwoodNullifiers')})
    modern_pages = _page_contents([None, *modern['pages'], None])
    for component in modern['counts']:
        _eq('modern ' + component, _bag(modern_pages.pop(component, [])),
            _bag([{'key': k, 'value': v} for k, v in maps[component]]))
    _eq('modern extra pages', modern_pages, {})
    for pool in ('orchard', 'ironwood'):
        s = snapshot[0]['state']
        _eq('modern ' + pool, modern['pools'][pool],
            {'active': True, 'root': s[pool + 'Root'], 'frontier': s[pool + 'Frontier'],
             'leafCount': s[pool + 'LeafCount'], 'valueBalance': s[pool + 'ValueBalance']})
    _eq('modern pool names', set(modern['pools']), {'orchard', 'ironwood'})
    return headers


def legacy_claim(consensus, height, minted, deferred, fdldf, subsidy, miner):
    """ZIP 1018 pre-V7 claim: both implicit deposits count toward output value."""
    schedule = consensus['activations']
    maximum = consensus['subsidy']['maxMoney']
    if not schedule['nu6'] <= height or height == schedule['nu6_1']:
        raise ValueError('outside exact-claim, non-disbursement interval')
    if not (0 <= deferred <= maximum and 0 <= fdldf <= maximum and deferred + fdldf <= subsidy):
        raise ValueError('legacy funding range')
    terms = (minted, minted + fdldf, minted + fdldf + deferred)
    if any(not -maximum <= term <= maximum for term in terms) or not 0 <= subsidy + miner <= maximum:
        raise ValueError('legacy claim range')
    _eq('legacy implicit claim', terms[-1], subsidy + miner)


def subsidy_terms(consensus, height, reserve):
    """Selected modern subsidy and the independently interpreted funding shares."""
    scheduled, additional = economics.issuance(consensus, height, reserve)
    if height < consensus['activations']['nu8']:
        raise ValueError('outside modern subsidy domain')
    deferred = fdldf = 0
    for stream in consensus['subsidy']['fundingStreams']:
        if not stream['startHeight'] <= height < stream['endHeight']:
            continue
        kinds = {recipient['kind'] for recipient in stream['recipients']}
        share = (scheduled + additional) * stream['numerator'] // stream['denominator']
        if kinds == {'deferred'}:
            deferred += share
        elif stream['id'] == 2 and kinds == {'transparent'}:
            fdldf += share
        else:
            raise ValueError('unsupported direct funding stream')
    return scheduled, additional, (deferred, fdldf)


def check_coinbase(consensus, height, occurrence, cb, subsidy, locks, gross):
    minted = sum(int(c['value']) for c in cb[2]) - sum(cb[3])
    miner = gross - 6 * gross // 10
    if occurrence['format'] == 'v7':
        coinbase = fees.declared(_source(bytes.fromhex(occurrence['rawHex'])))
        fields = fees.coinbase(coinbase['effects'][1])
        deposits = [(kind, value) for kind, value in enumerate(locks) if value]
        _eq('coinbase economic fields', (fields['height'], fields['subsidy'], fields['deposits'], coinbase['feeDelta']),
            (height, subsidy, deposits, gross))
        _eq('coinbase payout', minted + cb[5], subsidy - sum(locks) + miner)
    else:
        legacy_claim(consensus, height, minted, *locks, subsidy, miner)


def check(root: Path, previous: dict, after: dict, name: str):
    """Check one original block against its previously checked parent observation.

    Each lineage is rooted at its own checked H599, including alternate tips.
    """
    root = Path(root)
    height = 599 + len(lineage(name))
    raw = (root / 'MixedFixtures' / (name + '.raw')).read_bytes()
    check_child(root, previous, after, name, raw, height, _history(root, name))


class InventoryMismatch(ValueError):
    """Only the reported typed inventory differs from the checked child projection."""
    def __init__(self, reason, projected):
        super().__init__(reason)
        self.projected = projected


def check_child(root, previous, after, name, raw, height, history, *, generated=False, activation=600, stop=None,
                parsed=None, projected=None, child_trees=None):
    """Check all coordinates, reusing original-derived projections when supplied."""
    for key, value in (('decision', DECISION), ('nu8Activation', activation), ('stop', stop)):
        _eq('before ' + key, previous[key], value)
        _eq('after ' + key, after[key], value)
    _eq('observation fields', set(after), {'historical', 'entries', 'fdldf', 'decision', 'nu8Activation', 'stop'})
    old, new = previous['historical'], after['historical']
    _eq('historical fields', set(new), set(old))
    before = old['snapshot'][0]['state']
    _eq('height sequence', before['height'], height - 1)
    if parsed is None:
        parsed = _parsed(raw)
    header = bytes.fromhex(parsed['headerRawHex'])
    _eq('parent hash', header[4:36][::-1].hex(), before['tip'])
    digest = sha256(sha256(header).digest()).digest()[::-1].hex()
    bits = int.from_bytes(header[104:108], 'little')
    mantissa, exponent = bits & 0x7fffff, bits >> 24
    shift = 8 * (exponent - 3)
    target = mantissa << shift if shift >= 0 else mantissa >> -shift
    if bits & 0x800000 or not 0 < target < (1 << 256):
        raise ValueError('invalid compact target')
    work = (1 << 256) // (target + 1)
    if projected is None:
        projected = _project_transactions(previous['entries'], parsed, height, _anchor_sets(old))
    entries, frames, effects, _ = projected
    reserve = before['nsmValueBalance']
    gross = sum(frame[4] for frame in frames)
    voluntary = sum(frame[5] for frame in frames)
    consensus = old['profile']['consensus']
    scheduled, additional, (deferred, fdldf) = subsidy_terms(consensus, height, reserve)
    next_reserve = reserve - additional + 6 * gross // 10 + voluntary
    _eq('FDLDF', after['fdldf'], previous['fdldf'] + fdldf)
    meta = deepcopy(before)
    meta.update(height=height, tip=digest, era='unsupported',
                chainWork=str(int(before['chainWork']) + work), nsmValueBalance=next_reserve,
                deferredValueBalance=before['deferredValueBalance'] + deferred)
    for _, spent, outputs, balances, _, _ in frames:
        meta['transparentValueBalance'] += sum(int(c['value']) for c in outputs) - sum(int(c['value']) for c in spent)
        for pool, balance in zip(('sapling', 'orchard', 'ironwood'), balances):
            meta[pool + 'ValueBalance'] -= balance
    if frames[0][0] is not True:
        raise ValueError('missing coinbase')
    check_coinbase(consensus, height, parsed['occurrences'][0], frames[0], scheduled + additional,
                   (deferred, fdldf), gross)
    parents = _pool_trees(before) if child_trees is None else None
    for pool, event in effects.items():
        child = (_tree(root, name, raw, parents[pool], event['leaves'], event['nullifiers'], pool, generated=generated)
                 if child_trees is None else child_trees[pool])
        meta[pool + 'Root'] = _display(child['root'])
        meta[pool + 'Frontier'] = child['frontier']
        meta[pool + 'LeafCount'] = child['count']
    meta['history'] = {k: v for k, v in history.items() if k != 'peaks'}
    _eq('snapshot begin', new['snapshot'][0],
        {'schemaVersion': 2, 'outcome': 'snapshot_begin', 'state': meta, 'storedNsmValueBalance': next_reserve})
    _eq('raw reserve', new['nsmRaw'], next_reserve)
    _eq('sapling activation', new['saplingActive'], old['saplingActive'])
    _eq('profile', new['profile'], old['profile'])
    _eq('header work', new['headerWork'], (old['headerWork'] + [work])[-len(old['headerWork']):])
    old_headers = _page_contents(old['snapshot']).get('headers', [])
    new_headers = _snapshot_consistency(new, history)
    _eq('chronological headers', new_headers, (old_headers + [{
        'hash': digest, 'time': int.from_bytes(header[100:104], 'little'), 'nBits': bits}])[-len(old_headers):])
    expected_maps = deepcopy(old['maps'])
    expected_maps['utxos'] = _legacy_map(entries)
    expected_maps['prefix'].append([height, {'height': height, 'blockHash': digest, 'rawSha256': sha256(raw).hexdigest()}])
    for pool in ('sapling', 'orchard', 'ironwood'):
        key = pool + 'Anchors'
        anchors = _mapping(expected_maps[key])
        root_hash = meta[pool + 'Root']
        anchors[json.dumps(root_hash)] = root_hash
        expected_maps[key] = [[json.loads(k), v] for k, v in anchors.items()]
    sn = expected_maps['sproutAnchors']
    sprout = {'root': meta['sproutRoot'], 'frontier': meta['sproutFrontier'], 'leafCount': meta['sproutLeafCount']}
    anchors = _mapping(sn)
    anchors[json.dumps(meta['sproutRoot'])] = sprout
    expected_maps['sproutAnchors'] = [[json.loads(k), v] for k, v in anchors.items()]
    for pool, event in effects.items():
        component = pool + 'Nullifiers'
        seen = _next_nullifiers(expected_maps[component], event['nullifiers'], pool)
        expected_maps[component] = [[json.loads(k), v] for k, v in seen.items()]
    _eq('map names', set(new['maps']), set(expected_maps))
    for component in expected_maps:
        _eq('map ' + component, _mapping(new['maps'][component]), _mapping(expected_maps[component]))
    # Keep this relation last. Even an incorrect publication must justify
    # every other coordinate, including the independent legacy UTXO map.
    actual, expected = _table(after['entries']), _table(entries)
    try:
        _eq('typed inventory', actual, expected)
    except ValueError as exc:
        raise InventoryMismatch(str(exc), entries) from exc


def controls(root: Path, previous: dict, after: dict, name: str):
    """Run focused observation omissions/mutations after a real positive check.

    These test the comparison boundary, not the validator's rejection stages.
    """
    check(root, previous, after, name)
    def omit_coin(x):
        x['entries'].pop()
    def change_work(x):
        x['historical']['headerWork'][-1] += 1
    def change_balance(x):
        x['historical']['snapshot'][0]['state']['transparentValueBalance'] += 1
    def change_reserve(x):
        x['historical']['nsmRaw'] += 1
    def change_lockbox(x):
        x['fdldf'] += 1
    def change_deferred(x):
        x['historical']['snapshot'][0]['state']['deferredValueBalance'] += 1
    def omit_map_entry(x, component):
        original = _mapping(previous['historical']['maps'][component])
        entries = x['historical']['maps'][component]
        for index, (key, _) in enumerate(entries):
            if json.dumps(key, sort_keys=True, separators=(',', ':')) not in original:
                entries.pop(index)
                return
        entries.pop()
    def omit_nullifier(x):
        omit_map_entry(x, 'ironwoodNullifiers')
    def omit_anchor(x):
        omit_map_entry(x, 'ironwoodAnchors')
    def omit_sapling_nullifier(x):
        omit_map_entry(x, 'saplingNullifiers')
    def omit_orchard_nullifier(x):
        omit_map_entry(x, 'orchardNullifiers')
    def omit_sapling_anchor(x):
        omit_map_entry(x, 'saplingAnchors')
    def omit_orchard_anchor(x):
        omit_map_entry(x, 'orchardAnchors')
    def change_sapling_root(x):
        x['historical']['snapshot'][0]['state']['saplingRoot'] = '00' * 32
    def change_orchard_root(x):
        x['historical']['snapshot'][0]['state']['orchardRoot'] = '00' * 32
    def change_sapling_balance(x):
        x['historical']['snapshot'][0]['state']['saplingValueBalance'] += 1
    def change_orchard_balance(x):
        x['historical']['snapshot'][0]['state']['orchardValueBalance'] += 1
    def omit_prefix(x):
        x['historical']['maps']['prefix'].pop()
    def change_frontier(x):
        x['historical']['snapshot'][0]['state']['ironwoodFrontier'] = ''
    def change_history(x):
        x['historical']['snapshot'][0]['state']['history']['root'] = '00' * 32
    def omit_modern_page(x):
        x['historical']['modern']['pages'].pop()
    changes = {'coin-omission': omit_coin, 'header-work': change_work,
               'transparent-balance': change_balance, 'reserve': change_reserve,
               'fdldf': change_lockbox, 'deferred': change_deferred, 'nullifier-omission': omit_nullifier,
               'anchor-omission': omit_anchor, 'prefix-omission': omit_prefix,
               'sapling-nullifier-omission': omit_sapling_nullifier,
               'orchard-nullifier-omission': omit_orchard_nullifier,
               'sapling-anchor-omission': omit_sapling_anchor,
               'orchard-anchor-omission': omit_orchard_anchor,
               'sapling-root': change_sapling_root, 'orchard-root': change_orchard_root,
               'sapling-balance': change_sapling_balance, 'orchard-balance': change_orchard_balance,
               'frontier': change_frontier, 'mmr-root': change_history,
               'modern-page-omission': omit_modern_page}
    for label, mutate in changes.items():
        altered = deepcopy(after)
        mutate(altered)
        try:
            check(root, previous, altered, name)
        except ValueError:
            continue
        raise AssertionError('projection mutation survived: ' + label)
    return list(changes)
