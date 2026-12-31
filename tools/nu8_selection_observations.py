"""Trusted reader of retained duplex observations. Never launches a worker.

The expected roster, source chain, total, rank, cut, permission, scope retirement
and published state are not taken from the selector's reported winner.
"""
from __future__ import annotations

from hashlib import sha256
from itertools import chain, islice
import json
from pathlib import Path
from statistics import median

from nu8_acceptance_exact import exact
from nu8_reports import Report, array, captured, canonical_sha, logical_file
import nu8_acceptance_projection as projection
import nu8_acceptance_stages as stages
import nu8_acceptance_trees as runtime_trees
from nu8_funded_prefix_mine import decode, retarget
import nu8_selection_campaign as producer
from nu8_selection_capsule import load
from nu8_selection_reference import compact_work, compare_ranking
import nu8_selection_scenarios as cases
from nu8_selection_scenarios import data, genesis, header_hash, originals, raw, require, scenario, wire, word


REPLY = {'status', 'rank', 'owner', 'notices', 'height', 'phase', 'tip', 'work', 'progress', 'checked',
         'issued', 'state', 'ticket', 'attempts', 'detail'}
POOLS = ('sapling', 'orchard', 'ironwood')
ENTERED_FAULTS = ('timeout', 'association', 'refusal')
TREE_FAULTS = (*ENTERED_FAULTS, 'idle')
MONEY_FIELDS = {'historicalRoot', 'historicalRootHeight', 'historicalTip', 'historicalHeight',
                'activationPredecessor', 'selected', 'historicalSkippedOutputValue', 'modernSkippedOutputValue',
                'historicalClaimLoss', 'storedSeedCredit', 'historicalSources', 'modernEdges'}
EDGE_RECEIPT_FIELDS = {'generation', 'attemptTickets'}
EDGE_FIELDS = EDGE_RECEIPT_FIELDS | {'receivedAt', 'height', 'parent', 'block', 'fingerprint', 'skippedOutputValue',
                                    'scheduledIssuance', 'deferredDelta', 'fdldfDelta', 'reserveDelta',
                                    'publicLedgerDelta'}


def digest(obj):
    return canonical_sha(obj)


def meta(state):
    return state['historical']['snapshot'][0]['state']


def entry(block, h):
    return [h, {'height': h, 'blockHash': header_hash(block), 'rawSha256': sha256(block).hexdigest()}]


def prefix(root, name, *, profile=None, advance=None):
    profile_path, init_path, default_advance = genesis(root, name, profile=profile)
    advances = default_advance if advance is None else advance
    init = data(init_path)
    profile = data(profile_path)
    require(init['profileSha256'] == sha256(profile_path.read_bytes()).hexdigest() and
            init['consensus'] == profile['consensus'], name + ' genesis profile')
    g = init['block']
    original = bytes.fromhex(profile['consensus']['genesis']['rawHex'])
    first = entry(original, 0)
    require((g['hash'], g['rawSha256'], g['nBits']) == (first[1]['blockHash'], first[1]['rawSha256'], word(original, 104)),
            name + ' genesis header')
    total = compact_work(g['nBits'])
    height = cases.ROOTS[name]

    def original_prefix():
        nonlocal total
        previous = first[1]['blockHash']
        yield first
        h = 0
        with advances.open('rb') as stream:
            for h, line in enumerate(stream, 1):
                command = json.loads(line)
                require(command['generation'] == h-1 and command['op'] == 'advance',
                        f'{advances.name}: original order at {h}')
                [frame] = command['blocks']
                block = raw(frame)
                require(block[4:36][::-1].hex() == previous, 'broken prefix H' + str(h))
                row = entry(block, h)
                previous = row[1]['blockHash']
                total += compact_work(word(block, 104))
                yield row
        require(h == height, 'historical source extent')
    recorded = logical_file(default_advance.parent / f'h{height}.json')['state']
    if name in cases.LEGACY_SESSIONS:
        profile['consensus']['activations']['nu8'] = 600
        recorded['profile']['consensus'] = profile['consensus']
        for item in (recorded['profile'], recorded['modern']):
            item['profileSha256'] = init['profileSha256']
        recorded = projection._patch(recorded, ('snapshot', 0, 'state', 'profileSha256'), init['profileSha256'])
    projection._rows_eq('certified original prefix', recorded['maps']['prefix'], original_prefix())
    return recorded, total


def historical_match(observed, expected, label):
    projection._check_historical(label + ' historical state', observed['historical'], expected)
    projection._check_inventory(label + ' embedding', observed['entries'],
                                (projection._typed_legacy(u) for _, u in expected['maps']['utxos']))
    exact(observed['fdldf'], 0, label + ' no historical second lockbox')


def state_shape(state, path, blocks, base, total, label):
    require(set(state) == {'historical', 'entries', 'fdldf', 'decision', 'nu8Activation', 'stop'}, label + ' fields')
    old = state['historical']
    summary = meta(state)
    exact([state['decision'], state['nu8Activation'], state['stop'], old['profile']],
          [projection.DECISION, 600, base['profile']['consensus'].get('nu8Stop'), base['profile']], label + ' deployment')
    height = base['snapshot'][0]['state']['height']
    prefix_rows = chain(base['maps']['prefix'], (entry(raw(blocks[n]), height+i) for i, n in enumerate(path, 1)))
    projection._rows_eq(label + ' complete original prefix', old['maps']['prefix'], prefix_rows)
    tip = header_hash(raw(blocks[path[-1]])) if path else base['snapshot'][0]['state']['tip']
    exact([summary['height'], summary['tip'], summary['chainWork'], summary['nsmValueBalance']],
          [height + len(path), tip, str(total), old['nsmRaw']], label + ' ledger identity')
    require(set(old['maps']) == set(base['maps']) and set(old) == set(base), label + ' map coverage')
    projection._check_map(label + ' derived legacy projection', old['maps']['utxos'],
                          projection._legacy_map(state['entries']))
    window = projection._snapshot_consistency(old)
    exact(old['headerWork'], [compact_work(r['nBits']) for r in window], label + ' header window')


def modern(root, case, block, parent, observed, frontier, records, *, curated=True):
    """Independent original transaction, inventory, pool and MMR recurrence.

    Native compression answers are observations, not proofs. The funded
    round trip also checks the separately collected whole-tree witness.
    """
    prior, end = meta(parent), meta(observed)
    height = prior['height'] + 1
    old, new = parent['historical'], observed['historical']
    parsed = projection._parsed(block)
    projected = projection._project_transactions(parent['entries'], parsed, height, projection._anchor_sets(old))
    entries, rows, effects, counts = projected
    projection._check_inventory(case + ' original typed creators', observed['entries'], entries)
    for p in POOLS:
        projection._check_pool_maps(p, old['maps'], new['maps'], end[p+'Root'], effects[p]['nullifiers'],
                                    label=case + ' ')
        tree = {'count': prior[p+'LeafCount'], 'root': projection._display(prior[p+'Root']),
                'frontier': prior[p+'Frontier']}
        with runtime_trees.trees.Trees(transcript=records) as oracle:
            child = oracle.append(p, tree, effects[p]['leaves'])
        exact([end[p+'LeafCount'], end[p+'Root'], end[p+'Frontier']],
              [child['count'], projection._display(child['root']), child['frontier']], case + ' restored ' + p)
        exact(end[p+'ValueBalance'], prior[p+'ValueBalance'] - sum(r[3][POOLS.index(p)] for r in rows),
              case + ' ' + p + ' balance')
    net = sum(int(c['value']) for row in rows for c in row[2]) - sum(int(c['value']) for row in rows for c in row[1])
    exact(end['transparentValueBalance'], prior['transparentValueBalance'] + net, case + ' transparent balance')
    for key in ('sproutRoot', 'sproutFrontier', 'sproutValueBalance', 'sproutLeafCount'):
        exact(end[key], prior[key], case + ' ' + key)
    exact(new['maps']['sproutNullifiers'], old['maps']['sproutNullifiers'], case + ' Sprout spends')
    exact(new['maps']['sproutAnchors'], old['maps']['sproutAnchors'], case + ' Sprout anchors')
    gross, voluntary = sum(r[4] for r in rows), sum(r[5] for r in rows)
    reserve = prior['nsmValueBalance']
    release = (reserve * (6_931_680_000 // 864) + 9_999_999_999) // 10_000_000_000
    subsidy = (1_250_000_000 // 2 // 3) // 2 + release
    deferred = future = 0
    for stream in old['profile']['consensus']['subsidy']['fundingStreams']:
        if stream['startHeight'] <= height < stream['endHeight']:
            share = subsidy * stream['numerator'] // stream['denominator']
            if all(r['kind'] == 'deferred' for r in stream['recipients']):
                deferred += share
            elif stream['id'] == 2:
                future += share
            else:
                raise ValueError('unexpected direct stream in the activation fixture')
    exact([end['nsmValueBalance'], end['deferredValueBalance'], observed['fdldf']],
          [reserve - release + 6*gross//10 + voluntary, prior['deferredValueBalance'] + deferred, parent['fdldf'] + future],
          case + ' reserve and lockboxes')
    epoch = projection.HistoryEpoch(3, projection.BRANCH)
    if height == 600:
        frontier = projection.HistoryFrontier(epoch)
    roots = tuple(bytes.fromhex(end[p+'Root'])[::-1] for p in POOLS)
    item = projection.HistorySource(bytes.fromhex(header_hash(block))[::-1], block[100:108], tuple(counts), (0, 0))
    frontier = frontier.append(item.leaf(height, roots, epoch))
    calculated = frontier.cache()
    exact(end['history'], {k: v for k, v in calculated.items() if k != 'peaks'}, case + ' epoch history')
    exact(projection._page_contents(new['snapshot'])['historyPeaks'], calculated['peaks'], case + ' peaks')
    if curated and (case in cases.LIVE_RAW or (case in (cases.A, cases.ALT) and observed['stop'] is None)):
        projection.check_child(root, parent, observed, case, block, height, calculated, parsed=parsed,
                               projected=projected)
    return frontier


def tree_fault(event, reason, block, job):
    # The first Pedersen operation is the eager level-zero empty-tree call.
    node = '01' + '00' * 31
    expected = dict(job=job, round=0, pool='sapling', phase='empty', level=0, position=0,
                    left=node, right=node, domain='Zcash_PH', message=(64 + (1 << 261)).to_bytes(65, 'little').hex(),
                    candidate=header_hash(block), parent=block[4:36][::-1].hex(), rawSha256=sha256(block).hexdigest())
    idle = reason == 'idle'
    exact(event['request'], wire([expected]).decode(), reason + ' attempted compression')
    require(event.get('retired') is True and event.get('writeFailed') is idle and
            event['deadlineMs'] == (60000 if idle else 1000) and type(event['elapsedMs']) is int and
            event['elapsedMs'] >= (1000 if reason == 'timeout' else 0), reason + ' deadline or retirement')
    reply = ('!transport' if idle else '!' + reason if reason != 'association' else
             wire([{'request': dict(expected, job=job-1), 'result': '00'*32}]).decode().rstrip('\n'))
    exact(event['reply'], reply, reason + ' supervisor outcome')


def attempt(trace, block, at, session, generation, height, deployment, status, reason, case, pq, parent, records):
    exact([trace['generation'], trace['height'], trace['profile'], trace['receivedAt'], trace['parent']],
          [generation, height, deployment, at, block[4:36][::-1].hex()], case + ' job owner or context')
    fingerprint = sha256(block).hexdigest()
    fault = reason in TREE_FAULTS
    require(('treeFault' in trace) == fault, case + ' unexpected or omitted tree exchange')
    if height < 600:
        code = 'provider' if fault else reason or ('resource' if status == 'blocked' else 'ok')
        exact([trace['session'], trace['raw'], trace['status']], [session, fingerprint, code], case + ' historical check')
        return
    exact(trace['status'], 'provider' if fault else 'ok' if status == 'checked' else status, case + ' modern attempt')
    if reason:
        exact(trace['reason'], 'Sapling compression' if fault else reason, case + ' refusal stage')
    if status == 'timeDeferred' or reason == 'header context':
        exact([trace['earlySource'], trace['stages']], [fingerprint, ['admitted', 'prepared']], case + ' early refusal')
        return
    exact(trace['equihash'], {'request': {'job': generation, 'n': 200, 'k': 9, 'raw': block[:1487].hex()},
                              'valid': True}, case + ' genuine proof request')
    if status == 'stale':
        exact(trace['earlySource'], fingerprint, 'foreign header scope')
        return
    exact(trace['scope'], {'block': header_hash(block), 'fingerprint': fingerprint,
                           'generation': generation, 'session': session}, case + ' source and owner')
    exact(trace['revision'], 'a2273ec795575a5d2e509fedec37b771c610b598', case + ' decision revision')
    resolution = trace['resolution']
    exact(resolution['id'], f'{session}:{generation}', case + ' fresh transaction scope')
    rows = resolution['rows']
    parsed = projection._parsed(block)
    _, resolved, effects, _ = projection._project_transactions(parent['entries'], parsed, height,
                                                                include_inventory=False)
    parsed = parsed['occurrences']
    q = {'id': resolution['id'], 'epoch': str(projection.BRANCH), 'job': str(generation), 'budget': '2000000'}
    locks = [12500002, 8333334] if case in cases.LIVE_RAW or case == 'heavy600' else [0, 0]
    exact([trace['deferred'], trace['fdldf']], locks, case + ' deposits')
    cut = {'profile': deployment, 'parentId': block[4:36].hex(), 'parent': str(height-1), 'height': str(height),
           'activation': '600', 'maxSubsidy': '1250000000', 'revision': 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'}
    stages.check_resolution(case, resolution, parent, cut, parsed, resolved, block, q, locks)
    frames = [stages.coins._frame(q, stages.original_tx(occ, n)) for n, occ in enumerate(parsed)]
    positive = stages.ORIGINALS.get(case, case)
    stages.check_scripts(case, positive, trace, parsed, frames, rows)
    if case == cases.BAD:
        exact(trace['stages'], stages.MILESTONES[:3], 'real legacy script refusal')
        return
    stages.check_jobs(case, positive, trace, block, parsed, q, rows, cut)
    stages.check_recovery(case, positive, trace, block, parsed)
    if positive in (cases.C, cases.L2):
        pq.append([resolution['id'], str(generation)])
    if status == 'checked':
        exact(trace['stages'], stages.MILESTONES, case + ' full validation pipeline')
        charged = int(positive in (cases.C, cases.L2))
        exact(trace['charges'], {'total': charged, 'pq': charged, 'p2sh': 0, 'dynamic': charged, 'covered': charged*7858},
              case + ' checked PQ cost')
        require(trace['history']['leaves'] == height - 599, 'history write')
        runtime_trees.check(trace, meta(parent), effects, header_hash(block), fingerprint, records)
    elif fault:
        exact([trace['stages'], trace['sapling'], trace['action']], [stages.MILESTONES[:5], [], []],
              case + ' tree fault after authorization')
        require('history' not in trace and 'charges' not in trace, 'advanced after tree fault')
    else:
        exact(trace['stages'], stages.MILESTONES[:4], 'real shielded authorization refusal')


def common(a, b):
    return next((j for j, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))


def _monetary_agreement(installed, contender, label):
    """Only issuance generation and assurance tickets may differ on replay."""
    exact({k: v for k, v in installed.items() if k != 'modernEdges'},
          {k: v for k, v in contender.items() if k != 'modernEdges'}, label)
    projection._rows_eq(label,
                        ({k: v for k, v in edge.items() if k not in EDGE_RECEIPT_FIELDS}
                         for edge in installed['modernEdges']),
                        ({k: v for k, v in edge.items() if k not in EDGE_RECEIPT_FIELDS}
                         for edge in contender['modernEdges']))


class _ChargeJournal:
    """Bind each command's settled ledger to the exact attempts which extended it."""
    def __init__(self, first, session):
        self.rows = []
        self.config = None
        self.mode = None
        if 'batch' in first:
            report = first['batch']
            cap = report['cap']
            require(type(cap) is int and 0 <= cap <= 1024, 'invalid selector charge capacity')
            exact(report['session'], session, 'selector charge session')
            self.config = {k: report[k] for k in ('session', 'cap', 'width', 'quota', 'entropy')}
            self.mode = report['mode']
            require(self.mode in ('serial', 'audit', 'conditional'), 'invalid selector charge mode')

    def _rows(self, report, label):
        require(isinstance(report, dict) and self.config is not None, label + ' missing charge journal')
        exact({k: report[k] for k in self.config}, self.config, label + ' charge journal configuration')
        exact(report['mode'], self.mode, label + ' charge journal mode')
        rows = report['rows']
        require(array(rows) and len(rows) <= self.config['cap'], label + ' charge journal extent')
        exact([report['attempts'], report['pending']], [len(rows), 0], label + ' settled charge journal')
        return rows

    def attempt(self, trace, generation, height, successful, label):
        if height < 600 or self.mode in (None, 'serial'):
            require('batch' not in trace, label + ' unexpected attempt charge journal')
            return {'generation': generation, 'parent': trace['parent'], 'mode': 'individual', 'tickets': []}
        rows = self._rows(trace.get('batch'), label + ' attempt')
        previous = iter(rows)
        projection._rows_eq(label + ' immutable attempt charges', islice(previous, len(self.rows)), self.rows)
        tickets = []
        audited = False
        for row in previous:
            exact([row['sequence'], row['generation'], row['mode']],
                  [len(self.rows), generation, self.mode], label + ' fresh charge occurrence')
            self.rows.append(row)
            if successful and row['mode'] == 'conditional':
                exact([row['aggregate'], row['abort'], row['loss']], [True, None, None],
                      label + ' unsuccessful selected charge')
                tickets.append(row['sequence'])
            elif successful:
                audited = True
        mode = 'conditional' if tickets else 'audit' if audited else 'individual'
        return {'generation': generation, 'parent': trace['parent'], 'mode': mode, 'tickets': tickets}

    def command(self, reply, label):
        if self.config is None:
            require('batch' not in reply and 'assurance' not in reply, label + ' unexpected charge observation')
        else:
            exact(self._rows(reply.get('batch'), label), self.rows, label + ' attempt-to-command charge journal')


class Observation:
    def __init__(self, source, root, name, first, records, *, blocks=None, script=None, curated=True, profile=None,
                 advance=None):
        self.records = records
        self.name, self.root = name, root
        self.blocks = originals(source, root, name) if blocks is None else blocks
        self.script = scenario(self.blocks, name) if script is None else script
        self.curated = curated
        self.base, self.work = prefix(root, name, profile=profile, advance=advance)
        self.h = cases.ROOTS[name]
        self.profile = self.base['profile']['profileSha256']
        self.session = first['owner'][0]
        self.g, self.r, self.notices = self.h, 0, 0
        self.paths, self.totals = {'root': []}, {'root': self.work}
        self.times, self.issued = {}, []
        self.sources, self.admission, self.installed = {}, {}, {}
        self.money_assets = {}
        self.money = 'monetary' in first
        require(self.money or 'diagnostics' not in first, 'missing streamed monetary observation')
        self.charges = _ChargeJournal(first, self.session)
        self.active = 'root'
        self.limits = {'anchor': None, 'retainedFrom': 0, 'maxUndo': None}
        self.saved, self.tickets = None, {}
        self.states, self.frontiers = {}, {}
        self.plans, self.publications, self.pq = {}, {}, []
        self.jobs, self.old_jobs = 0, 0
        # Archived, unframed selection sessions used a fixed operator limit.
        self.capacity = None if 'diagnostics' in first else 1024
        self.faults = []
        self.old_tree_jobs = 0
        self.agreement = {}
        self.windows = {'root': [(h['time'], h['nBits']) for h in
                                 projection._page_contents(self.base['snapshot'])['headers']]}
        self.limit = int(self.base['profile']['consensus']['pow']['powLimit'], 16)
        self.capture('root', first['state'])
        self.envelope(first, 'genesis-replay', True, 'checked', 0, 0)
        require('operation' not in first, 'unexpected startup report operation')
        exact([first['attempts'], first['detail']], [[], None], 'no forged initial attempts')

    def owner(self):
        return [self.session, self.g, self.r]

    def tip(self, n):
        return self.base['snapshot'][0]['state']['tip'] if n == 'root' else header_hash(raw(self.blocks[n]))

    def permitted(self, n):
        a, b = self.paths[self.active], self.paths[n]
        cut = common(a, b)
        anchor = self.limits['anchor']
        if anchor is None:
            return 'missingAnchor'
        if isinstance(anchor, dict):
            h = anchor['height']
            if not 0 <= h <= self.h + len(b):
                return 'outsideAnchor'
            # prefix() checked the dense, absolute-height map against original
            # genesis and every historical buffer. The candidate adds only b.
            expected = (self.base['maps']['prefix'][h][1]['blockHash'] if h <= self.h
                        else self.tip(b[h - self.h - 1]))
            if expected != anchor['block']:
                return 'outsideAnchor'
        if self.h + cut < self.limits['retainedFrom']:
            return 'pruned'
        limit = self.limits['maxUndo']
        return 'horizon' if limit is not None and len(a) - cut > limit else 'checked'

    def describe(self, n):
        path = self.paths[n]
        h = self.h + len(path)
        return {'rank': self.script.ranks[n], 'height': h, 'phase': 'modern' if h >= 600 else 'historical',
                'tip': self.tip(n), 'work': str(self.totals[n]), 'cut': self.h + common(self.paths[self.active], path),
                'status': self.permitted(n)}

    def decide(self, label):
        def path(n):
            return [{'occurrence': self.script.ranks[b], 'phase': 'modern' if self.h + j >= 600 else 'historical',
                     'bits': word(raw(self.blocks[b]), 104)} for j, b in enumerate(self.paths[n], 1)]
        contenders = [{'id': n, 'rank': self.script.ranks[n], 'path': path(n), 'status': 'checked'} for n in self.paths]
        allowed = {n for n in self.paths if self.permitted(n) not in ('missingAnchor', 'outsideAnchor')}
        maximum = self.limits['maxUndo']
        model = compare_ranking(contenders, path(self.active), base_height=self.h, base_work=self.work,
                                activation=600, horizon=self.limits['retainedFrom'], allowed=allowed,
                                max_undo=maximum if maximum is not None else len(self.paths[self.active]))
        self.plans[label] = model['ranking']
        if not model['ranking'] or self.permitted(self.active) != 'checked':
            self.saved = None
            return None
        chosen = model['ranking'][0]
        cut = model['common_height'][chosen]
        self.saved = {'rank': self.script.ranks[chosen], 'owner': self.owner(), 'length': cut-self.h,
                      'cut': cut, 'modern': self.h + len(self.paths[chosen]) >= 600}
        self.tickets[label] = self.saved['owner']
        return self.saved['rank']

    def cost(self, n):
        required = len(self.paths[n]) - common(self.paths[self.active], self.paths[n])
        capacity = required if self.capacity is None else self.capacity
        return {'required': required, 'capacity': capacity, 'withinCapacity': required <= capacity}

    def capture(self, n, state):
        if n in self.states:
            exact(state, self.states[n], n + ' published complete state')
            return
        state_shape(state, self.paths[n], self.blocks, self.base, self.totals[n], n)
        if n == 'root':
            historical_match(state, self.base, n)
        elif n in ('heavy599', 'light599'):
            prior = logical_file(self.root / (cases.FORK if n == 'heavy599' else cases.FUNDED) /
                                 'h599.json')['state']
            historical_match(state, prior, n)
        else:
            previous = self.script.parents[n]
            self.frontiers[n] = modern(self.root, n, raw(self.blocks[n]), self.states[previous], state,
                                       self.frontiers.get(previous), self.records, curated=self.curated)
            exact(self.agreement[n], meta(state)['history'], n + ' validator history binding')
        self.states[n] = state

    def monetary(self, n, report, receipts, label, state=None):
        require(isinstance(report, dict) and set(report) == MONEY_FIELDS, label + ' monetary fields')
        path = self.paths[n]
        historical_count = min(len(path), max(0, 599 - self.h))
        predecessor = path[historical_count - 1] if historical_count else 'root'
        exact([report['historicalRoot'], report['historicalRootHeight'], report['historicalTip'],
               report['historicalHeight']],
              [self.tip('root'), self.h, self.tip(predecessor), self.h + historical_count],
              label + ' monetary historical range')
        projection._rows_eq(label + ' monetary historical originals', report['historicalSources'],
                            (self.sources[x]['fingerprint'] for x in islice(path, historical_count)))
        selected = report['selected']
        exact([selected['height'], selected['tip'], selected['profile']],
              [self.h + len(path), self.tip(n), self.profile], label + ' monetary tip')
        if state is not None and n not in self.money_assets:
            summary = meta(state)
            self.money_assets[n] = {
                'typedCoinValue': sum(c['payload']['value'] for c in state['entries']),
                'transparent': summary['transparentValueBalance'], 'frozenSprout': summary['sproutValueBalance'],
                'sapling': summary['saplingValueBalance'], 'orchard': summary.get('orchardValueBalance', 0),
                'ironwood': summary.get('ironwoodValueBalance', 0), 'deferred': summary['deferredValueBalance'],
                'fdldf': state['fdldf'], 'storedReserve': state['historical']['nsmRaw'],
            }
        if n in self.money_assets:
            exact({k: v for k, v in selected.items() if k not in ('height', 'tip', 'profile')},
                  self.money_assets[n], label + ' monetary assets')
        edges = report['modernEdges']
        require(array(edges) and len(edges) == len(path) - historical_count, label + ' monetary edge count')
        for x, edge in zip(islice(path, historical_count, None), edges, strict=True):
            exact(set(edge), EDGE_FIELDS, label + ' monetary edge fields')
            source = self.sources[x]
            exact({k: edge[k] for k in source}, source, label + ' monetary original edge')
            expected = receipts[x]
            exact(edge['generation'], expected['generation'], label + ' monetary edge generation')
            exact(edge['attemptTickets'], expected['tickets'], label + ' monetary edge tickets')

    def check_assurance(self, n, actual, receipts, label):
        require(array(actual), label + ' missing assurance')
        projection._rows_eq(label + ' assurance receipt', actual,
                            (receipts[x] for x in reversed(self.paths[n]) if x in receipts))

    def envelope(self, reply, label, full, status, rank, progress):
        report_fields = {'monetary', 'detailMonetary', 'diagnostics', 'operation', 'batch', 'assurance'}
        require(set(reply) - report_fields == REPLY, label + ' reply shape')
        require(('monetary' in reply) == self.money, label + ' omitted monetary observations')
        self.charges.command(reply, label)
        if self.charges.config is not None:
            self.check_assurance(self.active, reply.get('assurance'), self.installed, label + ' installed')
        if self.money:
            require((reply['monetary'] is not None) == full, label + ' monetary observation scope')
        info = self.describe(self.active)
        expected = [status, rank, self.owner(), self.notices, progress, self.saved]
        exact([reply[k] for k in ('status', 'rank', 'owner', 'notices', 'progress', 'ticket')], expected,
              label + ' outcome, ownership or ticket')
        for k in ('height', 'tip', 'work', 'phase'):
            exact(reply[k], info[k], label + ' ' + k)
        if full:
            self.capture(self.active, reply['state'])
            exact(reply['issued'], self.issued, label + ' generation journal')
            if self.money:
                self.monetary(self.active, reply['monetary'], self.installed, label + ' installed', reply['state'])
            roster = {self.script.ranks[name]: name for name in self.paths}
            for tip in reply['checked']:
                name = roster.pop(tip['rank'], None)
                require(name is not None, label + ' known contender inventory')
                expected = self.describe(name)
                if self.money:
                    self.monetary(name, tip.get('monetary'), self.admission, label + ' contender')
                    if name == self.active:
                        _monetary_agreement(reply['monetary'], tip['monetary'], label + ' selected monetary agreement')
                else:
                    require('monetary' not in tip, label + ' unexpected contender monetary report')
                if self.charges.config is not None:
                    self.check_assurance(name, tip.get('assurance'), self.admission, label + ' contender')
                else:
                    require('assurance' not in tip, label + ' unexpected contender assurance')
                exact({k: v for k, v in tip.items() if k not in ('monetary', 'assurance')}, expected,
                      label + ' known contender inventory')
            require(not roster, label + ' known contender inventory')
        else:
            exact([reply['issued'], reply['state'], reply['checked']], [None, None, None], label + ' compact')

    def step(self, step, result):
        n, req, status, label = step.name, step.request, step.status, step.label
        op = req['op']
        if 'operation' in result:
            require(op in ('detach', 'publish') and result['operation'] == op, label + ' report operation')
        require(('detailMonetary' in result) == (self.money and op == 'inspect' and status == 'checked'),
                label + ' inspected monetary scope')
        rank, attempts, detail = None, [], None
        keep_installed = None
        if op == 'receive' and n:
            rank = self.script.ranks[n]
            if status != 'duplicate':
                self.r += 1
                self.notices += 1
                require(rank == self.notices, 'immutable ordinal')
        elif op == 'policy':
            self.limits = req['limits']
            self.r += 1
        elif op == 'check':
            rank = self.script.ranks[n]
            if status not in ('stale', 'duplicate', 'pending'):
                parent = self.script.parents[n]
                self.times[n] = req['block']['receivedAt']
                if status != 'unsupported' and req['budget']:
                    attempts.append((n, self.g, status, step.reason))
                block = raw(self.blocks[n])
                require(block[4:36][::-1].hex() == self.tip(parent), n + ' exact parent')
                win = self.windows[parent]
                time, bits = word(block, 100), word(block, 104)
                exact([time > median(t for t, _ in win[-11:]), bits == retarget(win, self.limit),
                       time > self.times[n] + 7200], [n != 'median', n != 'target', status == 'timeDeferred'],
                      n + ' context failure classification')
                if status == 'checked':
                    height = self.h + len(self.paths[parent]) + 1
                    tip = header_hash(block)
                    require(int(tip, 16) <= decode(bits), n + ' original target')
                    self.sources[n] = {'height': height, 'parent': self.tip(parent), 'block': tip,
                                       'fingerprint': sha256(block).hexdigest(), 'receivedAt': self.times[n]}
                    self.windows[n] = win[-112:] + [(time, bits)]
                    self.paths[n] = self.paths[parent] + [n]
                    self.totals[n] = self.totals[parent] + compact_work(bits)
                self.g += 1
                self.r += 1
        elif op == 'inspect':
            rank = self.script.ranks[n]
            self.capture(n, result['detail'])
            if 'detailMonetary' in result:
                self.monetary(n, result['detailMonetary'], self.admission, label + ' inspected', result['detail'])
        elif op == 'capacity':
            detail = self.capacity = req['edges']
        elif op == 'batchMode' and status == 'checked':
            require(self.charges.config is not None and req['mode'] in ('individual', 'audit', 'conditional'),
                    label + ' invalid charge mode selection')
            self.charges.mode = 'serial' if req['mode'] == 'individual' else req['mode']
            self.g += 1
            self.r += 1
            self.saved = None
        elif op == 'plan':
            rank = self.decide(label)
            if self.saved is not None:
                detail = self.cost(self.plans[label][0])
        elif op == 'publish' and step.reason == 'capacity':
            detail = self.cost(n)
            rank = self.script.ranks[n]
            require(not detail['withinCapacity'] and self.saved['rank'] == rank and self.saved['owner'] == self.owner()
                    and not step.progress and status == 'blocked', label + ' capability outcome')
            self.publications[label] = [self.active, status, step.progress, digest(result['state'])]
        elif op == 'publish':
            if self.saved is not None and req['ticket'] == 'saved':
                rank = self.script.ranks[n]
                require(rank == self.saved['rank'], label + ' selected occurrence')
                if self.saved['owner'] == self.owner():
                    cut = self.saved['length']
                    suffix = self.paths[n][cut:]
                    progress = step.progress
                    attempted = min(req['budget'], len(suffix))
                    require(self.capacity is None or len(suffix) <= self.capacity, label + ' exceeded preflight')
                    if step.reason == 'idle':
                        require(progress == 0 and attempted == 1 and status == 'blocked', label + ' first edge')
                    elif step.reason in ENTERED_FAULTS:
                        require(0 < progress < attempted and status == 'blocked', label + ' reached later edge')
                    elif step.reason == 'shielded authorization':
                        require(0 < progress < attempted and status == 'rejected', label + ' reached late authorization')
                    else:
                        require(progress + int(bool(step.reason)) == attempted, label + ' replay length')
                    attempts = [(x, self.g+j, 'checked', '') for j, x in enumerate(suffix[:progress])]
                    if step.reason:
                        attempts.append((suffix[progress], self.g+progress, status, step.reason))
                    elif progress < len(suffix) and self.h + cut + progress + 1 < 600:
                        attempts.append((suffix[progress], self.g+progress, status, 'resource'))
                    if status == 'published':
                        require(progress == len(suffix), label + ' incomplete installed suffix')
                        keep_installed = cut
                        self.active = n
                        self.issued = self.issued[:cut] + [[self.script.ranks[x], self.session, self.g+j, self.times[x]]
                                                          for j, x in enumerate(suffix)]
                    self.g += max(1, progress + int(status != 'published'))
                else:
                    require(status == 'stale', label + ' stale revision')
                self.saved = None
            else:
                require(status == 'stale' and self.tickets[req['ticket']] != self.owner(), 'retired ticket')
            self.publications[label] = [self.active, status, step.progress, digest(result['state'])]
        elif op == 'detach' and status == 'checked':
            self.active, rank = n, self.script.ranks[n]
            keep_installed = len(self.paths[n])
            self.issued = self.issued[:keep_installed]
            self.g += 1
        elif op == 'audit':
            d = result['detail']
            require(d['historicalHeight'] == 599 and d['checkpoint'] == 479 and d['stored'] == d['logical'],
                    'wrong audited prefix')
        if op not in ('inspect', 'audit'):
            exact(result['detail'], detail, label + ' side data')
        require(len(attempts) == len(result['attempts']), label + ' attempted edge count')
        replayed = {}
        for (x, gen, outcome, reason), trace in zip(attempts, result['attempts'], strict=True):
            height = self.h + len(self.paths[self.script.parents[x]]) + 1
            self.validate_attempt(trace, x, gen, height, outcome, reason)
            receipt = self.charges.attempt(trace, gen, height, outcome == 'checked', label)
            if height >= 600 and outcome == 'checked':
                if op == 'check':
                    self.admission[x] = receipt
                elif keep_installed is not None:
                    replayed[x] = receipt
            if height < 600:
                self.old_jobs += 1
                if outcome == 'checked' or reason in TREE_FAULTS:
                    self.old_tree_jobs += 1
            else:
                self.jobs += 1
                exact(trace['treeJob'], self.jobs, label + ' fresh tree job')
                if outcome == 'checked':
                    h = trace['history']
                    history = {'root': h['root'], 'branchId': h['branch'], 'leafCount': h['leaves'], 'nodeCount': h['nodes']}
                    exact(history, self.agreement.setdefault(x, history), label + ' replayed MMR')
                if outcome == 'stale':
                    require('foreign-header:599:600' in trace['stages'], 'did not substitute the actual old job')
            if reason in TREE_FAULTS:
                event = trace['treeFault']
                tree_fault(event, reason, raw(self.blocks[x]), self.old_tree_jobs if height < 600 else self.jobs)
                if reason in ENTERED_FAULTS:
                    self.faults.append([reason, event['request']])
        if keep_installed is not None:
            kept = islice(self.paths[self.active], keep_installed)
            replayed.update((x, self.installed[x]) for x in kept if x in self.installed)
            self.installed = replayed
        self.envelope(result, label, req['observe'], status, rank, step.progress)

    def validate_attempt(self, trace, name, generation, height, status, reason):
        attempt(trace, raw(self.blocks[name]), self.times[name], self.session, generation, height, self.profile,
                status, reason, name, self.pq, self.states.get(self.script.parents[name]), self.records)


def association(row, label, request, reply):
    if isinstance(reply, Report):
        digest = reply.copy_logical()
    else:
        require(reply.endswith(b'\n'), label + ' omitted observation')
        digest = sha256(reply).hexdigest()
    exact(row, [label, sha256(request).hexdigest(), digest], label + ' case binding')


def check_receipt(record, name, args, identity):
    require(set(record) == {'command', 'session', 'exit', 'producer', 'classification', 'rows', 'writes'} and
            record['command'] == args and record['session'] == name and type(record['exit']) is int and
            record['exit'] == 0 and record['producer'] == digest(identity), name + ' execution receipt')
    classification = {'foreign': 'fresh controlled header exchange',
                      'idle': 'fresh controlled idle exit after native validation',
                      'faults': 'fresh controlled tree exchanges'}.get(name, 'fresh combined worker')
    exact(record['classification'], classification, name + ' execution class')
    if name == 'idle':
        exact([r[0] for r in record['rows'] if r[0].startswith('idle-')],
              ['idle-parent', 'idle-ready', 'idle-refusal', 'idle-retry', 'idle-stale-owner',
               'idle-healthy', 'idle-aba'], 'idle lifecycle inventory')


def session(root: Path, source: Path, name: str, identity: dict, records):
    folder = root / 'sessions' / name
    inputs = root / 'originals'
    producer.check_inputs(source, inputs, name)
    record = load((folder / 'receipt.json').read_bytes())
    lock = producer.info(source / producer.LOCK)['sha256']
    args = producer.command(inputs, name, identity['programs'], lock)
    check_receipt(record, name, args, identity)
    with (folder / 'requests.jsonl').open('rb') as qs, (folder / 'replies.jsonl').open('rb') as rs:
        reports = captured(rs)
        def line(i, label, request=b''):
            reply = next(reports, None)
            require(reply is not None, label + ' omitted observation')
            association(record['rows'][i], label, request, reply)
            return reply.body
        observed = Observation(source, inputs, name, line(0, 'genesis-replay'), records)
        require(len(record['rows']) == 1 + len(observed.script.steps), name + ' required observations')
        writes = {}
        for i, step in enumerate(observed.script.steps, 1):
            q = qs.readline()
            saved = (observed.saved or {}).get('owner')
            require(q == producer.request(step, observed.owner(), saved, observed.tickets), step.label + ' input association')
            if name == 'frames':
                if step.label in ('over-limit', 'at-limit'):
                    require(len(q) == cases.FRAME_BYTES + (step.label == 'over-limit'), 'wrong frame length')
                writes[step.label] = {'sizes': list(map(len, producer.fragments(step, q))),
                                      'beforeLF': step.label == 'over-limit'}
            observed.step(step, line(i, step.label, q))
        require(not qs.read(1) and next(reports, None) is None, 'extra commands or observations')
    exact(record['writes'], writes, name + ' fragmented writes')
    pq, dispatched, idle = [], [], []
    for line in (folder / 'stderr.log').read_bytes().splitlines():
        answer = load(line)
        if 'idleExit' in answer:
            idle.append((len(pq), answer))
            continue
        if 'treeFault' in answer:
            require(type(answer['pid']) is int and answer['pid'] > 0, 'missing fault peer')
            dispatched.append([answer['treeFault'], answer['input']])
            continue
        binding = answer['request']['binding']
        exact([answer['accepted'], binding['kind'], binding['binarySha256'], binding['lockSha256']],
              [True, 'pq', identity['programs']['pq']['sha256'], lock], 'PQ provider identity')
        pq.append([binding['id'], binding['job']])
    exact(pq, observed.pq, 'PQ execution owners')
    exact(dispatched, observed.faults, 'child dispatch versus actor retirement')
    exact([k for k, _ in dispatched], list(ENTERED_FAULTS) if name == 'faults' else [], 'required entered operations')
    expected = [(1, {'idleExit': '--sapling-tree-lines', 'nativeStatus': -15, 'peerExit': 0})]
    exact(idle, expected if name == 'idle' else [], 'idle exit between first and second PQ checks')
    return observed
