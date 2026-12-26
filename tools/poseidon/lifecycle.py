"""Join retained lifecycle observations to the exact original finite route."""

import json
import shutil

from poseidon.reference import need
from review_transport import digest, load
from utxo_provenance_reference import read_original
import zip229_reference as v6
import zip244_reference as v5

POOLS = ('orchard', 'ironwood')
HEIGHTS = range(421, 427)
CANDIDATES = (422, 424, 426)
BLOCK_MEMBERS = (*(f'{h:010}.raw' for h in HEIGHTS), 'fork-424.raw')
ABSENT = {'status': 'absent'}
OCCURRENCE = ('height', 'transactionIndex', 'actionIndex', 'nullifier', 'commitment')
# Publication generations count writes, including detach, alternate and restore.
SITES = {
    'parent-422': (421, 421, 'install-421'),
    'candidate-422': (422, 422, 'install-422'),
    'parent-424': (423, 423, 'advance-423'),
    'candidate-424': (424, 424, 'install-424'),
    'funded-canonical': (424, 424, 'install-424'),
    'funded-rollback': (423, 425, 'rollback-funding'),
    'funded-alternate': (424, 426, 'install-funded-alternate'),
    'funded-restored': (424, 427, 'restore-canonical-funding'),
    'healthy-continuation': (425, 428, 'advance-425'),
    'parent-426': (425, 428, 'advance-425'),
    'candidate-426': (426, 429, 'install-426'),
}
FORK = ('funded-canonical', 'funded-rollback', 'funded-alternate', 'funded-restored', 'healthy-continuation')
STALE = ('funded-rollback', 'funded-alternate', 'funded-restored')


def occurrence(source):
    return {k: source[k] for k in OCCURRENCE}


def present(source):
    return {'status': 'present', 'occurrence': occurrence(source)}


def cut_scope(record, profile):
    return dict(height=record['cut'], tip=record['tip'], profileSha256=profile)


def pool_snapshot(state):
    return {p: dict(active=True, frontier=state[p+'Frontier'], leafCount=state[p+'LeafCount'],
                    root=state[p+'Root'], valueBalance=state[p+'ValueBalance']) for p in POOLS}


def retain(route, out):
    """Project selected historical outputs; never reissue them as fresh observations."""
    inputs, observed = route / 'inputs', route / 'observed'
    for h in HEIGHTS:
        name = f'{h:010}.raw'
        shutil.copyfile(inputs / 'blocks' / name, out / name)
    shutil.copyfile(inputs / 'fork-424.raw', out / 'fork-424.raw')
    branch, sdk, publications = {}, {}, {}
    def read(path):
        with path.open() as stream:
            yield from map(json.loads, stream)
    expected = {*(SITES.keys()), *(s + '-source' for s in SITES), *(s + '-stale' for s in STALE)}
    names = {site[2] for site in SITES.values()}
    paths = {actor: observed / name for actor, name in
             [('branch', 'output.jsonl'), ('sdk', 'sdk.output.jsonl'), ('native', 'native.output.jsonl')]}
    streams = {actor: iter(read(path)) for actor, path in paths.items()}
    for row in read(observed / 'steps.jsonl'):
        actor, label = row['actor'], row['label']
        result = next(streams[actor])
        if actor == 'branch' and label in expected:
            need(label not in branch, f'duplicate historical observation: {label}')
            branch[label] = result
        elif actor == 'branch' and label in names:
            state = result['state']['snapshot'][0]['state']
            publications[label] = ({k: result[k] for k in ('height', 'generation', 'head', 'tip', 'code', 'status')}
                | {'pools': pool_snapshot(state), 'snapshot': {k: state[k] for k in ('tip', 'height', 'profileSha256')},
                   'occurrenceSha256': (None if result['occurrence'] is None else
                                        read_original(bytes.fromhex(result['occurrence']['sourceHex'])).raw_sha256)})
        elif actor == 'sdk' and label in SITES:
            sdk[label] = result['roots']
        if set(branch) == expected and set(publications) == names and set(sdk) == set(SITES):
            break
    need(set(branch) == expected and set(publications) == names and set(sdk) == set(SITES),
         'historical observation coverage')
    reference_path = inputs / 'reference.jsonl'
    reference = {str(r['height']): pool_snapshot(r['state']) for r in read(reference_path) if r['height'] in HEIGHTS}
    return dict(branch=branch, published=publications, sdkRoots=sdk, reference=reference,
                originalSha256={key: digest(path) for key, path in (('steps', observed / 'steps.jsonl'),
                   ('branchOutput', paths['branch']), ('sdkOutput', paths['sdk']), ('reference', reference_path))})


def block_effects(block, height):
    """Reconstruct all pool events and signed contributions, not just tx 1."""
    events = {p: [] for p in POOLS}
    money = dict.fromkeys(POOLS, 0)
    for index, owner in enumerate(block.transactions):
        if owner.version < 5:
            continue
        tx = (v5 if owner.version == 5 else v6).parse(block.raw, *owner.interval)
        context = block.record(height) | dict(transactionIndex=index, transactionId=owner.txid,
                                              transactionInterval=list(owner.interval))
        for p in (('orchard',) if owner.version == 5 else POOLS):
            if owner.version == 5:
                actions, value = tx.orchard_actions, tx.orchard_value_balance
            else:
                component = getattr(tx, p)
                actions, value = component.actions, component.value_balance
            if value is not None:
                money[p] -= int.from_bytes(value, 'little', signed=True)
            for i, action in enumerate(actions):
                events[p].append(context | dict(actionIndex=i, nullifier=action.nullifier.hex(),
                                                commitment=action.cmx.hex()))
    return events, money


class Route:
    def __init__(self, root):
        self.profile = load(root / 'producer.json')['profile']
        self.records = load(root / 'lifecycle-state.json')
        self.blocks = {h: read_original((root / f'{h:010}.raw').read_bytes()) for h in HEIGHTS}
        self.alt = read_original((root / 'fork-424.raw').read_bytes())
        need(all(self.blocks[h].parent_hash == self.blocks[h-1].block_hash for h in tuple(HEIGHTS)[1:])
             and self.alt.parent_hash == self.blocks[423].block_hash
             and self.alt.block_hash != self.blocks[424].block_hash, 'original and alternate branch ancestry')
        self.effects = {h: block_effects(b, h) for h, b in self.blocks.items()}
        self.alt_effects = block_effects(self.alt, 424)
        self.views = {}
        for label, (height, generation, publication) in SITES.items():
            block = self.alt if label == 'funded-alternate' else self.blocks[height]
            scope = dict(tip=block.block_hash, cut=height, generation=generation)
            got = self.records['branch'][label + '-source']
            q = self.records['branch'][label]
            state = self.records['published'][publication]
            need(got == scope | dict(status='ok', pools=got['pools']) and
                 q == scope | dict(status='ok', results=q['results']), f'{label}: exact branch query ownership')
            need(state == dict(tip=block.block_hash, height=height, generation=generation, status='ok', code='ok',
                               head=423 if label == 'funded-rollback' else generation, pools=state['pools'],
                               snapshot=cut_scope(scope, self.profile), occurrenceSha256=block.raw_sha256),
                 f'{label}: exact branch publication')
            if label != 'funded-alternate':
                need(state['pools'] == self.records['reference'][str(height)], f'{label}: retained reference state')
            events, roots = {}, self.records['sdkRoots'][label]
            for p in POOLS:
                pool = got['pools'][p]
                events[p] = pool['events']
                keys = [(row['height'], row['transactionIndex'], row['actionIndex']) for row in events[p]]
                suffix = [occurrence(row) for h in range(421, height+1) for row in
                          (self.alt_effects if label == 'funded-alternate' and h == 424 else self.effects[h])[0][p]]
                need(keys == sorted(set(keys)) and all(key[0] <= height for key in keys) and
                     [row for row in events[p] if row['height'] >= 421] == suffix and
                     len(events[p]) == state['pools'][p]['leafCount'] == len(roots[p])-1 and
                     pool['root'] == roots[p][-1] and bytes.fromhex(pool['root'])[::-1].hex() ==
                     state['pools'][p]['root'], f'{label}: {p} ordered events, count and published root')
            if label in STALE:
                need(self.records['branch'][label + '-stale'] == scope | dict(status='refused', code='stale'),
                     f'{label}: retired publication query not refused')
            self.views[label] = (scope, state['pools'], events, roots, q['results'])
        common_events = self.views['parent-422'][2]
        for label, (_, _, events, _, _) in self.views.items():
            for p in POOLS:
                need([row for row in events[p] if row['height'] < 421] ==
                     [row for row in common_events[p] if row['height'] < 421],
                     f'{label}: {p} common retained prefix events')

    def scope(self, label):
        return cut_scope(self.views[label][0], self.profile)

    def owner(self, label):
        return self.scope(label) | {'generation': self.views[label][0]['generation']}

    def at(self, label, p, cut, position, path):
        _, _, events, roots, _ = self.views[label]
        prefix = [row for row in events[p] if row['height'] <= cut]
        if position >= len(prefix):
            need(path is None, f'{label}: {p} out-of-cut path')
        else:
            expected = {k: v for k, v in prefix[position].items() if k != 'nullifier'}
            need(path is not None and path == dict(expected, position=position, root=roots[p][len(prefix)],
                 siblings=path['siblings']) and len(path['siblings']) == 32,
                 f'{label}: {p} exact path occurrence, position or cut root')

    def candidate(self, height, record):
        before, after = f'parent-{height}', f'candidate-{height}'
        parent, installed = self.views[before], self.views[after]
        events, money = self.effects[height]
        ordered = [(p, row) for p in POOLS for row in events[p]]
        need(record['scope'] == self.scope(after) and parent[0]['tip'] == self.blocks[height].parent_hash
             and len(installed[4]) == 2*len(ordered) and len(record['actions']) == len(ordered),
             'candidate indexed scope and complete observation')
        need(installed[0]['generation'] == parent[0]['generation'] + 1, 'candidate publication generation')
        for p in POOLS:
            start, end = parent[1][p]['valueBalance'], installed[1][p]['valueBalance']
            need(record['monetary'][p] == dict(parent=start, contribution=money[p], installed=end)
                 and end == start + money[p], f'{p} installed signed pool contribution')
        preceding = {p: [] for p in POOLS}
        for i, ((p, source), row) in enumerate(zip(ordered, record['actions'], strict=True)):
            prefix = preceding[p]
            start = len(parent[2][p])
            position = start + len(prefix)
            ins = present(source)
            need(row['pool'] == p and row['source'] == source and row['position'] == position,
                 'candidate original indexed occurrence and position')
            need(row['fullParent'] == dict(start=0, end=height-1, result=ABSENT) and
                 source['nullifier'] not in {e['nullifier'] for e in parent[2][p]}, 'candidate exact full-parent interval')
            need(row['precedingCandidate'] == dict(start=start, end=position, events=prefix, result=ABSENT) and
                 source['nullifier'] not in {e['nullifier'] for e in prefix}, 'candidate exact ordered pool predecessors')
            need(row['insertion'] == dict(start=height-1, end=height, result=ins), 'candidate exact insertion interval')
            path = row['newPath']
            self.at(after, p, height, position, path)
            need(installed[4][2*i:2*i+2] == [dict(path=path, absence=ABSENT), dict(path=path, absence=ins)],
                 'candidate exact recorded interval results')
            root = row['anchor']
            need(row['matchingParentCuts'] == [cut for cut in range(height) if
                 parent[3][p][sum(e['height'] <= cut for e in parent[2][p])] == root], 'candidate exact anchor cuts')
            prefix.append(source)

    def fork(self, label, record, original):
        scope, pools, _, _, answers = self.views[label]
        common = 'parent-424'
        need(record == dict(scope=self.scope(label), owner=scope['generation'], commonCut=423,
                           pools=pools, routes=record['routes']) and all(p['valueBalance'] > 0 for p in pools.values()) and
             len(answers) == 3*len(original) and len(record['routes']) == len(original),
             'exact funded fork scope, publication or candidate census')
        abandoned = label in ('funded-rollback', 'funded-alternate')
        want = common if abandoned else 'candidate-424'
        need(pools == self.views[want][1], f'{label}: fork pool state')
        for i, (row, selected) in enumerate(zip(record['routes'], original, strict=True)):
            p, event, pos = selected['pool'], selected['source'], selected['position']
            status = ABSENT if abandoned else present(event)
            need(row['pool'] == p and row['event'] == event and row['interval'] == status,
                 f'{label}: exact fork interval occurrence')
            prior = len(self.views[common][2][p]) - 1
            self.at(label, p, 423, prior, row['commonPath'])
            self.at(label, p, scope['cut'], prior, row['selectedPath'])
            self.at(label, p, scope['cut'], pos, row['suffixPath'])
            if abandoned:
                need(row['commonPath'] == row['selectedPath'] and row['suffixPath'] is None,
                     f'{label}: abandoned suffix path')
            else:
                need(row['commonPath'] != row['selectedPath'] and row['suffixPath'] == selected['newPath'],
                     f'{label}: original retained suffix path')
            expected = [dict(path=row['commonPath'], absence=ABSENT), dict(path=row['selectedPath'], absence=status),
                        dict(path=row['suffixPath'], absence=status)]
            need(answers[3*i:3*i+3] == expected, f'{label}: exact recorded fork path / interval results')

    def link(self, pool, ch, sh, retained):
        creation, parent, spend = f'candidate-{ch}', f'parent-{sh}', f'candidate-{sh}'
        created, selected = retained['created'], retained['selected']
        path = created['path']
        pos = path['position']
        need(retained['parent'] == self.owner(parent) and retained['after'] == self.owner(spend)
             and created['scope'] == self.owner(creation) and retained['anchorCut'] == ch
             and retained['anchorOwner'] == self.blocks[ch].record(ch), f'{pool} exact link publication and anchor owner')
        prior = self.views[parent]
        for cut, name in [(ch, 'anchorPath'), (sh-1, 'updatedOldPath')]:
            self.at(parent, pool, cut, pos, retained[name])
        self.at(creation, pool, ch, pos, path)
        need(retained['anchorPath'] == path and retained['anchorPath']['root'] == selected['anchor']
             and retained['beforeAnchorAppends'] == [] and retained['intervening'] == [event for h in range(ch+1, sh)
                 for event in self.effects[h][0][pool]] and len(prior[4]) == 2 + sum(map(len, self.effects[sh][0].values()))
             and prior[4][:2] == [dict(path=retained[k], absence=ABSENT) for k in ('anchorPath', 'updatedOldPath')]
             and all(r == dict(path=None, absence=ABSENT) for r in prior[4][2:]), f'{pool} exact old path and parent witnesses')
