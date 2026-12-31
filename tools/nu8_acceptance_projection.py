"""Independent, source-bound checks for the configured NU8 campaign.

The parent is a previously checked observation, not an arbitrary trusted snapshot.
The historical baseline is the checked H599 replay.  Source readers and the
shielded primitive transcript are reference implementations, not acceptance
certificates or a comparison with a modern production node.
"""
from contextlib import closing, contextmanager
from copy import deepcopy
from hashlib import sha256
from itertools import chain, islice, zip_longest
import json
from pathlib import Path
import sqlite3
from tempfile import TemporaryFile

import fees_reference as fees
import nu8_deployment_reference as economics
import typed_coin_reference as coins
import v7_block_reference as block
import v7_shielded_reference as shielded
import v7_state_tree_reference as trees
import v5_cases
import v6_reference
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource
from nu8_reports import ReportFile, SpoolArray, array, identical, iter_wire, logical_file

DECISION = 'decision:nu8-conformance-2026-12-21'
BRANCH = 0x42e13092
FUNDED_PROFILE = Path(__file__).resolve().parents[1] / 'fixtures/nu8-economics/configured-regtest-nu8-funded.json'
LIVE_PROFILE = FUNDED_PROFILE.parents[1] / 'nu8-acceptance/configured-regtest-nu8-history.json'
POOLS = ('sapling', 'orchard', 'ironwood')
MODERN_MAPS = tuple(p + suffix for p in ('orchard', 'ironwood') for suffix in ('Anchors', 'Nullifiers'))
HEADER_WINDOW = 113
MISSING = object()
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
    if not identical(actual, expected):
        raise ValueError(f'{label}: observed value differs from independent projection')


def _rows_eq(label, actual, expected):
    for a, b in zip_longest(actual, expected, fillvalue=MISSING):
        _eq(label, a, b)


def _encoded(row):
    return b''.join(iter_wire(row, lf=False))


@contextmanager
def _database():
    # SQLite's unnamed temporary database is discarded on close. Disk space
    # must cover the active inventory/index, not just the input report spool.
    with closing(sqlite3.connect('')) as db:
        db.execute('PRAGMA temp_store = FILE')
        db.execute('PRAGMA cache_size = -2048')
        db.execute('PRAGMA journal_mode = OFF')
        yield db


def _check_map(label, actual, expected, *, updates=(), fresh=False):
    """Compare unordered maps with exact keys and values, including multiplicity."""
    with _database() as db:
        db.execute('CREATE TABLE expected (key BLOB PRIMARY KEY, value BLOB) WITHOUT ROWID')
        insert = 'INSERT OR IGNORE INTO expected VALUES (?, ?)'
        for key, value in expected:
            if not db.execute(insert, (_encoded(key), _encoded(value))).rowcount:
                raise ValueError(f'{label}: duplicate expected map key')
        put = insert if fresh else 'INSERT OR REPLACE INTO expected VALUES (?, ?)'
        for key, value in updates:
            if not db.execute(put, (_encoded(key), _encoded(value))).rowcount:
                raise ValueError(f'{label}: duplicate added map key')
        for key, value in actual:
            if not db.execute('DELETE FROM expected WHERE key = ? AND value = ?',
                              (_encoded(key), _encoded(value))).rowcount:
                raise ValueError(f'{label}: unexpected, changed or repeated map entry')
        if db.execute('SELECT 1 FROM expected LIMIT 1').fetchone():
            raise ValueError(f'{label}: omitted map entry')


def _typed_rows(entries):
    return (([c['hash'], c['index']], c) for c in entries)


def _check_inventory(label, actual, expected):
    _check_map(label, _typed_rows(actual), _typed_rows(expected))


class _ArrayEdit(SpoolArray):
    """One replacement or omission layered over an immutable observation window."""
    def __init__(self, rows, index, value):
        self.rows, self.index, self.value = rows, index, value

    def __len__(self):
        return len(self.rows) - (self.value is MISSING)

    def __iter__(self):
        for index, row in enumerate(self.rows):
            if index != self.index:
                yield row
            elif self.value is not MISSING:
                yield self.value

    def __getitem__(self, index):
        if isinstance(index, slice):
            start, stop, step = index.indices(len(self))
            return list(islice(self, start, stop, step)) if step > 0 else [self[i] for i in range(start, stop, step)]
        index = index + len(self) if index < 0 else index
        if not 0 <= index < len(self):
            raise IndexError(index)
        if self.value is MISSING:
            return self.rows[index + (index >= self.index)]
        return self.value if index == self.index else self.rows[index]


def _patch(value, path, replacement):
    if not path:
        return replacement(value) if callable(replacement) else replacement
    key, *rest = path
    if isinstance(value, dict):
        if not rest and replacement is MISSING:
            return {k: v for k, v in value.items() if k != key}
        return dict(value, **{key: _patch(value[key], rest, replacement) if rest or callable(replacement)
                              else replacement})
    if key < 0:
        key += len(value)
    changed = _patch(value[key], rest, replacement) if rest or callable(replacement) else replacement
    return _ArrayEdit(value, key, changed)


def _display(raw):
    return bytes.fromhex(raw)[::-1].hex()


def _typed_legacy(c):
    return {'hash': c['hash'], 'index': c['index'],
            'payload': {'kind': 'legacy', 'value': c['value'], 'scriptPubKey': c['scriptPubKey']},
            'created': c['originHeight'], 'coinbase': c['coinbase'],
            'version': c['originVersion'], 'creator': None}


def _table(entries):
    """Materialized comparison for legacy fixtures; reports use _check_inventory."""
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
    expected = logical_file(root / prefix(origin) / 'h599.json')['state']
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
        begin = expected['snapshot'][0]
        begin['state'] = dict(begin['state'], profileId=profile['profileId'], profileSha256=digest)
        expected['snapshot'] = _ArrayEdit(expected['snapshot'], 0, begin)
        expected['modern']['profileSha256'] = digest
    _eq('initial fields', set(observed), {'historical', 'entries', 'fdldf', 'decision', 'nu8Activation', 'stop'})
    _check_historical('historical H599 with activation overlay', observed['historical'], expected)
    _check_inventory('initial typed inventory', observed['entries'],
                     (_typed_legacy(c) for _, c in expected['maps']['utxos']))
    _eq('initial FDLDF', observed['fdldf'], 0)
    _eq('decision', observed['decision'], DECISION)
    _eq('activation', observed['nu8Activation'], 600)
    _eq('stop', observed['stop'], expected['profile']['consensus'].get('nu8Stop'))


def _check_historical(label, observed, expected):
    _eq(label, {k: v for k, v in observed.items() if k != 'snapshot'},
         {k: v for k, v in expected.items() if k != 'snapshot'})
    _rows_eq(label + ' snapshot', observed['snapshot'], expected['snapshot'])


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


def _anchor_keys(rows):
    return (k for k, _ in rows)


def _anchor_sets(historical):
    return {p: _anchor_keys(historical['maps'][p + 'Anchors']) for p in POOLS}


class _CoinIndex:
    def __init__(self, db):
        self.db = db
        db.execute('CREATE TABLE coins (key BLOB UNIQUE NOT NULL, value BLOB NOT NULL)')

    @staticmethod
    def _key(digest, index):
        return bytes.fromhex(digest)[::-1] + int(index).to_bytes(4, 'big')

    def add(self, coin, reason='overwritten outpoint'):
        key = self._key(coin['hash'], coin['index'])
        if not self.db.execute('INSERT OR IGNORE INTO coins (key, value) VALUES (?, ?)',
                               (key, _encoded(coin))).rowcount:
            raise ValueError(reason)

    def spend(self, digest, index):
        key = self._key(digest, index)
        found = self.db.execute('SELECT value FROM coins WHERE key = ?', (key,)).fetchone()
        if found is None:
            return None
        self.db.execute('DELETE FROM coins WHERE key = ?', (key,))
        return json.loads(found[0])

    def values(self, *, sorted_keys=False):
        order = 'key' if sorted_keys else 'rowid'
        return (json.loads(row[0]) for row in self.db.execute(f'SELECT value FROM coins ORDER BY {order}'))


@contextmanager
def _coin_index():
    with _database() as db:
        yield _CoinIndex(db)


def _spool_entries(coins):
    # Write directly in insertion order, without a second parse to find array
    # offsets. ReportFile owns this exact extent for retained callers.
    tmp = TemporaryFile()
    try:
        last = count = 0
        for coin in coins:
            if count:
                tmp.write(b',')
            last = tmp.tell()
            for piece in iter_wire(_entry(coin), lf=False):
                tmp.write(piece)
            count += 1
        tmp.flush()
        return SpoolArray(ReportFile(tmp), 0, last, count)
    except BaseException:
        tmp.close()
        raise


def _project_transactions(parent, parsed, height, anchor_sets=None, *, include_inventory=True):
    with _coin_index() as inventory:
        for coin in parent:
            inventory.add(_coin(coin), 'duplicate parent coin')
        return _resolve_transactions(inventory, parsed, height, anchor_sets, include_inventory)


def _resolve_transactions(inventory, parsed, height, anchor_sets, include_inventory):
    frames = []
    effects = {pool: {'nullifiers': [], 'leaves': []} for pool in ('sapling', 'orchard', 'ironwood')}
    counts = [0, 0, 0]
    needed_anchors = {pool: set() for pool in POOLS}
    q = {'id': 'projection', 'epoch': str(BRANCH), 'job': '1', 'budget': '2000000'}
    for ordinal, occ in enumerate(parsed['occurrences']):
        raw = bytes.fromhex(occ['rawHex'])
        tx = {'source': _source(raw), 'ordinal': str(ordinal), 'selection': None}
        version, txid, cb, inputs, outputs, detail = coins._frame(q, tx)
        if cb != (ordinal == 0):
            raise ValueError('coinbase occurrence')
        spent = []
        for digest, index, kind in inputs:
            c = inventory.spend(digest, index)
            if c is None or c['kind'] != kind:
                raise ValueError('missing or wrong-kind spent coin')
            if c['coinbase'] and int(c['created']) + 100 > height:
                raise ValueError('immature coinbase')
            spent.append(c)
        for index, out in enumerate(outputs):
            c = {'hash': txid, 'index': str(index), **out, 'created': str(height),
                 'coinbase': cb, 'version': str(version), 'creator': str(ordinal)}
            if coins._eligible(c):
                inventory.add(c)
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
            if event['anchor'] is not None and anchor_sets is not None:
                needed_anchors[pool].add(_display(event['anchor']))
            if event['leaves'] or event['nullifiers']:
                counts[i] += 1
            effects[pool]['leaves'].extend(event['leaves'])
            effects[pool]['nullifiers'].extend(event['nullifiers'])
        frames.append((cb, spent, outputs, balances, fee, removal))
    if anchor_sets is not None:
        for pool, needed in needed_anchors.items():
            if needed:
                for key in anchor_sets[pool]:
                    needed.discard(key)
                    if not needed:
                        break
                if needed:
                    raise ValueError('unknown ' + pool + ' parent anchor')
    entries = _spool_entries(inventory.values()) if include_inventory else None
    return entries, frames, effects, counts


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
    initial = logical_file(root / prefix(name) / 'h599.json')['state']['snapshot'][0]['state']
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
    """Materialized comparison for legacy fixtures; reports use _check_map."""
    result = {}
    for key, value in rows:
        key = json.dumps(key, sort_keys=True, separators=(',', ':'))
        if key in result:
            raise ValueError('duplicate historical map key')
        result[key] = value
    return result


def _legacy_map(entries):
    for c in entries:
        p = c['payload']
        if p['kind'] == 'legacy':
            u = {'hash': c['hash'], 'index': c['index'], 'value': p['value'],
                 'scriptPubKey': p['scriptPubKey'], 'originHeight': c['created'],
                 'coinbase': c['coinbase'], 'originVersion': c['version']}
            yield [c['hash'], c['index']], u


def _pages(rows, allowed):
    sizes = {}
    for row in rows:
        if set(row) != {'schemaVersion', 'outcome', 'component', 'ordinal', 'entries'}:
            raise ValueError('snapshot page fields')
        _eq('snapshot page envelope', (row['schemaVersion'], row['outcome']), (2, 'snapshot_page'))
        component, entries = row['component'], row['entries']
        if not isinstance(component, str) or component not in allowed:
            raise ValueError('unexpected snapshot component')
        previous = sizes.get(component, 0)
        _eq('snapshot page ordinal', row['ordinal'], previous // 256)
        if not array(entries) or not 0 < len(entries) <= 256 or previous % 256:
            raise ValueError('invalid snapshot page size')
        sizes[component] = previous + len(entries)
        yield component, entries


def _snapshot_pages(snapshot):
    components = set(MODERN_MAPS) | {'headers', 'historyPeaks', 'utxos', 'prefix',
                                   'sproutAnchors', 'sproutNullifiers', 'saplingAnchors', 'saplingNullifiers'}
    return _pages(islice(snapshot, 1, len(snapshot) - 1), components)


def _extend_window(windows, component, entries, limit):
    rows = windows.setdefault(component, [])
    if len(rows) + len(entries) > limit:
        raise ValueError('snapshot ' + component + ': invalid window size')
    rows.extend(entries)


def _page_contents(snapshot):
    """Read only the bounded ordered coordinates used by historical callers."""
    windows = {}
    peak_limit = (snapshot[0]['state']['height'] + 1).bit_length()
    for component, entries in _snapshot_pages(snapshot):
        if component == 'headers':
            _extend_window(windows, component, entries, HEADER_WINDOW)
        elif component == 'historyPeaks':
            _extend_window(windows, component, entries, peak_limit)
    return windows


def _snapshot_entries(component, rows):
    if component in ('utxos', 'prefix', 'sproutAnchors'):
        return (v for _, v in rows)
    if component in MODERN_MAPS:
        return ({'key': k, 'value': v} for k, v in rows)
    return (k for k, _ in rows)


def _match_page(label, actual, expected):
    for row in actual:
        _eq(label, row, next(expected, MISSING))


def _match_end(label, components):
    for name, rows in components.items():
        if next(rows, MISSING) is not MISSING:
            raise ValueError(f'{label} {name}: omitted entry')


def _snapshot_consistency(historical, history=None):
    snapshot = historical['snapshot']
    state = snapshot[0]['state']
    maps = historical['maps']
    inactive = state['inactiveComponents']
    if inactive not in ([], ['ironwood'], ['orchard', 'ironwood']):
        raise ValueError('invalid inactive snapshot components')
    dormant_maps = {pool + suffix for pool in inactive for suffix in ('Anchors', 'Nullifiers')}
    # The historical snapshot omits dormant pools, while its dedicated modern
    # probe includes them and their initial anchors.
    snapshot_maps = set(maps) - dormant_maps
    # A cursor per component checks the paged and unpaged wire order.
    expected = {k: _snapshot_entries(k, maps[k]) for k in snapshot_maps}
    windows = {}
    for component, entries in _snapshot_pages(snapshot):
        if component == 'headers':
            _extend_window(windows, component, entries, HEADER_WINDOW)
        elif component == 'historyPeaks':
            _extend_window(windows, component, entries, (state['height'] + 1).bit_length())
        elif component in expected:
            _match_page('snapshot ' + component, entries, expected[component])
        else:
            raise ValueError('unexpected snapshot component')
    _match_end('snapshot', expected)
    peaks = windows.get('historyPeaks', [])
    if history is not None:
        _eq('snapshot history peaks', peaks, history['peaks'])
    headers = windows.get('headers', [])
    counts = {k: len(maps[k]) for k in snapshot_maps}
    counts.update(headers=len(headers), historyPeaks=len(peaks))
    _eq('snapshot end', snapshot[-1], {'schemaVersion': 2, 'outcome': 'snapshot_end', 'counts': counts})
    modern = historical['modern']
    _eq('modern keys', set(modern), {'schemaVersion', 'height', 'tip', 'profileSha256', 'pools', 'counts', 'pages'})
    _eq('modern envelope', (modern['schemaVersion'], modern['height'], modern['tip'], modern['profileSha256']),
        (2, state['height'], state['tip'], state['profileSha256']))
    _eq('modern counts', modern['counts'], {k: len(maps[k]) for k in MODERN_MAPS})
    expected = {k: _snapshot_entries(k, maps[k]) for k in MODERN_MAPS}
    for component, entries in _pages(modern['pages'], expected):
        _match_page('modern ' + component, entries, expected[component])
    _match_end('modern', expected)
    for pool in ('orchard', 'ironwood'):
        published = modern['pools'][pool]
        _eq('modern ' + pool + ' fields', set(published), {'active', 'root', 'frontier', 'leafCount', 'valueBalance'})
        _eq('modern ' + pool + ' activation', published['active'], pool not in inactive)
        if pool not in inactive:
            _eq('modern ' + pool,
                (published['root'], published['frontier'], published['leafCount'], published['valueBalance']),
                (state[pool + 'Root'], state[pool + 'Frontier'], state[pool + 'LeafCount'], state[pool + 'ValueBalance']))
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
    parent_work = old['headerWork']
    if not 0 < len(parent_work) <= HEADER_WINDOW:
        raise ValueError('invalid parent header work window')
    _rows_eq('header work', new['headerWork'], chain(islice(parent_work, len(parent_work) == HEADER_WINDOW, None),
                                                  (work,)))
    old_headers = _page_contents(old['snapshot']).get('headers', [])
    new_headers = _snapshot_consistency(new, history)
    _eq('chronological headers', new_headers, (old_headers + [{
        'hash': digest, 'time': int.from_bytes(header[100:104], 'little'), 'nBits': bits}])[-HEADER_WINDOW:])
    old_maps, new_maps = old['maps'], new['maps']
    _eq('map names', set(new_maps), set(old_maps))
    _check_map('map utxos', new_maps['utxos'], _legacy_map(entries))
    tail = [height, {'height': height, 'blockHash': digest, 'rawSha256': sha256(raw).hexdigest()}]
    _rows_eq('map prefix', new_maps['prefix'], chain(old_maps['prefix'], (tail,)))
    sprout = {'root': meta['sproutRoot'], 'frontier': meta['sproutFrontier'], 'leafCount': meta['sproutLeafCount']}
    _check_map('map sproutAnchors', new_maps['sproutAnchors'], old_maps['sproutAnchors'],
               updates=((sprout['root'], sprout),))
    _eq('map sproutNullifiers', new_maps['sproutNullifiers'], old_maps['sproutNullifiers'])
    for pool, event in effects.items():
        _check_pool_maps(pool, old_maps, new_maps, meta[pool + 'Root'], event['nullifiers'])
    # Keep this relation last. Even an incorrect publication must justify
    # every other coordinate, including the independent legacy UTXO map.
    try:
        _check_inventory('typed inventory', after['entries'], entries)
    except ValueError as exc:
        raise InventoryMismatch(str(exc), entries) from exc


def _check_pool_maps(pool, old, new, root, nullifiers, *, label='map '):
    anchors, nulls = pool + 'Anchors', pool + 'Nullifiers'
    _check_map(label + anchors, new[anchors], old[anchors], updates=((root, root),))
    keys = map(_display, nullifiers)
    _check_map(label + nulls, new[nulls], old[nulls], updates=((k, k) for k in keys), fresh=True)


def controls(root: Path, previous: dict, after: dict, name: str):
    """Run observation controls over the same original-derived child projection."""
    root = Path(root)
    height = 599 + len(lineage(name))
    raw = (root / 'MixedFixtures' / (name + '.raw')).read_bytes()
    parsed = _parsed(raw)
    history = _history(root, name)
    projected = _project_transactions(previous['entries'], parsed, height, _anchor_sets(previous['historical']))

    def compare(observed):
        check_child(root, previous, observed, name, raw, height, history, parsed=parsed, projected=projected)

    compare(after)
    old = after['historical']
    meta = old['snapshot'][0]['state']
    historical = ('historical',)
    snapshot = (*historical, 'snapshot', 0, 'state')
    changes = {
        'header-work': ((*historical, 'headerWork', -1), old['headerWork'][-1] + 1),
        'reserve': ((*historical, 'nsmRaw'), old['nsmRaw'] + 1),
        'fdldf': (('fdldf',), after['fdldf'] + 1),
        'mmr-root': ((*snapshot, 'history', 'root'), '00' * 32),
    }
    if after['entries']:
        changes['coin-omission'] = (('entries', -1), MISSING)
    for label, key in [('transparent-balance', 'transparentValueBalance'), ('deferred', 'deferredValueBalance'),
                       ('sapling-balance', 'saplingValueBalance'), ('orchard-balance', 'orchardValueBalance')]:
        changes[label] = ((*snapshot, key), meta[key] + 1)
    for label, key in [('sapling-root', 'saplingRoot'), ('orchard-root', 'orchardRoot'),
                       ('frontier', 'ironwoodFrontier')]:
        value = meta[key]
        changes[label] = ((*snapshot, key), ('01' if value.startswith('00') else '00') + value[2:])
    for label, component in [('nullifier', 'ironwoodNullifiers'), ('anchor', 'ironwoodAnchors'), ('prefix', 'prefix'),
                             ('sapling-nullifier', 'saplingNullifiers'), ('orchard-nullifier', 'orchardNullifiers'),
                             ('sapling-anchor', 'saplingAnchors'), ('orchard-anchor', 'orchardAnchors')]:
        if old['maps'][component]:
            changes[label + '-omission'] = ((*historical, 'maps', component, -1), MISSING)
    if old['modern']['pages']:
        changes['modern-page-omission'] = ((*historical, 'modern', 'pages', -1), MISSING)
    for label, (path, replacement) in changes.items():
        try:
            compare(_patch(after, path, replacement))
        except ValueError:
            continue
        raise AssertionError('projection mutation survived: ' + label)
    return list(changes)
