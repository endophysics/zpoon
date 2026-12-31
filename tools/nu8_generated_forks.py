"""Original-byte fork choice and late-publication reduction on the public selector."""
from hashlib import sha256
from itertools import islice
from pathlib import Path

from bonsai_state import compare as compare_nonce
from nu8_acceptance_exact import exact
from nu8_acceptance_identity import info
import nu8_acceptance_stages as stages
import nu8_acceptance_trees as trees
from nu8_generated_selection import ROOT, ROLES, _ids, bound_reply, capture_session
from nu8_parallel_schedule import check_schedule
from nu8_parallel_selection import PROFILE as FUNDED_PROFILE
from nu8_reports import captured, iter_wire
import nu8_selection_campaign as producer
from nu8_selection_capsule import load
import nu8_selection_observations as observations
import nu8_selection_scenarios as cases
from nu8_selection_reference import compact_work
from nu8_transition_reader import check_pq, pq_packets
from nu8_transition_selector import publication as retained_publication
from v7_pq_observations import read_frames as read_pq_frames

A, B, C = cases.A, cases.B, cases.C
NOTES, CHAIN, BAD = 'h603-notes', 'h603-chain', 'h603-notes-bad'
ACCEPTED = (A, B, C, NOTES, CHAIN)
PRODUCTS = (*ACCEPTED, BAD)
HEIGHTS = dict(zip(PRODUCTS, (600, 601, 602, 603, 603, 603)))
PROFILE = ROOT / 'profiles/configured-regtest-nu7.json'
VARIANTS = ('full', 'reduced', 'fault', 'fault-reduced')
WORKERS = 2
PRE = 'preactivation'
CUT = 505
BUDGET = 'late-budget-blocked'
FAULT = 'late-shielded-rejected'
RETRY = 'healthy-publication'
FIRST = 'checked-first-published'
TIE = 'received-first-published'
FAIL = 'shielded authorization'
FORK_PIN = 'a58c181573790a6fcc53ef81fc807014663f8dab373abb6b84d738f675dd4cd4'
FORMAT = 'nu8-generated-forks-v1'


def fault_job(variant):
    """The provider intervention affects exactly this selector generation."""
    cases.require(variant in ('fault', 'fault-reduced'), 'not a selector fault variant')
    return 615


def _modes(variant):
    cases.require(variant in VARIANTS, 'selector variant')
    return ('serial', 'parallel', PRE) if variant == 'full' else (
        ('serial', 'parallel') if variant == 'reduced' else ('serial',))


def _blocks(inputs, originals):
    frames = {}
    parent = cases.LEGACY_ANCHORS[599]
    for name in PRODUCTS:
        raw = originals[name]
        if name in (A, B, C):
            exact(raw, (inputs / 'MixedFixtures' / (name + '.raw')).read_bytes(), name + ' retained original')
        exact(raw[4:36][::-1].hex(), parent, name + ' original parent')
        frames[name] = cases.block_frame(raw)
        if name in (A, B, C):
            parent = cases.header_hash(raw)
    cases.require(len({cases.header_hash(originals[n]) for n in (NOTES, CHAIN, BAD)}) == 3,
                  'generated original siblings must be distinct')
    exact(compact_work(cases.word(originals[NOTES], 104)), compact_work(cases.word(originals[CHAIN], 104)),
          'generated siblings must tie in work')
    return frames


def _script(blocks, variant):
    _modes(variant)
    noisy = variant in ('full', 'fault')
    injected = variant in ('fault', 'fault-reduced')
    script = cases.Script(blocks)
    script.policy('expired-cut', anchor={'height': 599, 'block': cases.LEGACY_ANCHORS[599]}, retained=599)

    def unrelated(label, advertised):
        if noisy:
            script.add(label, 'announce', 'announced', advertised=advertised)

    unrelated('unrelated-high-advertisement', 2**300)
    for name, parent in ((A, 'root'), (B, A), (C, B)):
        script.admit(name, parent)
        script.inspect(name)
    before = blocks[NOTES]['receivedAt'] - 7201
    cases.require(before > 0, 'generated future clock')
    script.receive(NOTES, C, at=before)
    script.check(NOTES, 'timeDeferred', at=before, reason='local-future')
    script.admit(CHAIN, C)
    script.inspect(CHAIN)
    script.plan('checked-first-only')
    script.publish(FIRST, CHAIN, 4)
    script.receive(BAD, C)
    script.check(BAD, 'rejected', reason=FAIL)
    unrelated('unrelated-after-refusal', 0)
    script.receive(NOTES, C, at=before+1, again=True)
    script.check(NOTES, 'stale', at=before-1, label='stale-clock')
    script.check(NOTES, 'stale', alternate=CHAIN, label='foreign-original')
    script.plan('before-notes-check')
    script.check(NOTES, at=before+1)
    script.inspect(NOTES)
    script.publish('stale-on-completion', CHAIN, 0, status='stale')
    script.check(NOTES, 'duplicate', at=before+1, label='duplicate-check')
    script.plan('received-first-tie')
    script.publish(TIE, NOTES, 1)
    script.plan('before-detach')
    script.detach('detach-to-h601', B)
    script.publish('stale-on-detach', NOTES, 0, status='stale')
    unrelated('unrelated-before-budget', 2**300)
    script.plan('budget-plan')
    script.publish(BUDGET, NOTES, 1, budget=1, status='blocked')
    script.plan('post-budget-plan')
    script.publish('stale-after-budget', NOTES, 0, status='stale', ticket='budget-plan')
    if injected:
        script.publish(FAULT, NOTES, 1, budget=2, status='rejected', reason=FAIL)
        script.plan('post-fault-plan')
        script.publish('stale-after-fault', NOTES, 0, status='stale', ticket='post-budget-plan')
    unrelated('unrelated-before-healthy-retry', 1)
    script.publish(RETRY, NOTES, 2, budget=2)
    script.plan('incumbent-plan')
    script.publish('retired-ticket-after-healthy', NOTES, 0, status='stale', ticket='post-budget-plan')
    script.publish('incumbent-noop', NOTES, 0)
    return script


def _historical_script(inputs, *, review=True):
    directory = inputs / 'Deployment/fork'
    exact(info(directory / 'profile.json'), info(FUNDED_PROFILE), 'heavier-shorter funded deployment')
    light = cases.historical(inputs / 'LivePrefix/advance.jsonl', 1, 599)
    heavy = cases.historical(directory / 'advance.jsonl', 1, 599)
    exact([heavy[h] for h in range(1, CUT+1)], [light[h] for h in range(1, CUT+1)], 'historical common prefix')
    blocks = {f'{branch}{h}': history[h] for branch, history in (('light', light), ('heavy', heavy))
              for h in range(CUT+1, 600)}
    alias = {cases.L0: 'funded-00-live-h600', cases.L1: 'funded-02-live-h601', 'heavy600': 'fork-00-a600-original'}
    expected, committed = {}, {}
    published = cases.data(inputs / 'Campaign/files.json')
    for name, stem in alias.items():
        q = inputs / 'Campaign' / (stem + '.request.json')
        r = q.with_name(stem + '.json')
        exact(info(r)['sha256'], published[r.name], name + ' retained acceptance identity')
        frame, = cases.data(q)['blocks']
        raw = (bytes.fromhex((directory / 'h600.hex').read_text()) if name == 'heavy600' else
               (inputs / 'MixedFixtures' / (name + '.raw')).read_bytes())
        exact(cases.raw(frame), raw, name + ' retained source frame')
        blocks[name] = frame
        if review:
            result = cases.data(r)
            trace, = result['attempts']
            exact([result['status'], trace['receivedAt'], trace['scope']['fingerprint']],
                  ['ok', frame['receivedAt'], sha256(raw).hexdigest()], name + ' retained acceptance outcome')
            expected[name] = result['observed']
            if name in (cases.L1, 'heavy600'):
                modern = cases.data(inputs / 'Proofs/Zebra' / r.name)
                exact(modern['status'], 'ok', name + ' retained modern Commit outcome')
                committed[name] = modern['observed']
    issuance = inputs / 'Proofs/Historical/fork-mining.json'
    exact(info(issuance)['sha256'], FORK_PIN, 'retained fork issuance')
    for h, row in zip(range(CUT+1, 601), cases.data(issuance)['records'], strict=True):
        block = cases.raw(blocks[f'heavy{h}'])
        exact([row['height'], row['sha256'], row['bits'], row['time'], row['work']],
              [h, sha256(block).hexdigest(), cases.word(block, 104), cases.word(block, 100),
               str(compact_work(cases.word(block, 104)))], 'retained alternative issuance H' + str(h))
    script = cases.Script(blocks)
    cut = cases.raw(blocks['light506'])[4:36][::-1].hex()
    exact(cases.raw(blocks['heavy506'])[4:36][::-1].hex(), cut, 'original fork cut')
    # The historical fork re-mines the same bodies at 1s versus 300s.
    # Work/history diverge before activation; coins diverge at the published tips.
    for h in range(CUT + 1, 600):
        light_raw, heavy_raw = (cases.raw(blocks[f'{branch}{h}']) for branch in ('light', 'heavy'))
        exact(light_raw[1487:], heavy_raw[1487:], 'historical fork body H' + str(h))
        exact([cases.word(raw, 100) for raw in (light_raw, heavy_raw)],
              [1795825577 + delay * (h - CUT) for delay in (300, 1)], 'preactivation fork clocks')
    script.policy('historical-settled-cut', anchor={'height': CUT, 'block': cut}, retained=CUT)
    script.history('light')
    script.admit(cases.L0, 'light599')
    script.inspect(cases.L0)
    script.admit(cases.L1, cases.L0)
    script.inspect(cases.L1)
    script.plan('historical-longer-only')
    script.publish('historical-lighter-longer', cases.L1, 96)
    script.history('heavy')
    script.admit('heavy600', 'heavy599')
    script.inspect('heavy600')
    script.plan('historical-heaviest-shorter')
    script.publish('historical-heavier-shorter', 'heavy600', 95)
    if review:
        expected.update(light599=cases.data(inputs / 'LivePrefix/h599.json')['state'],
                        heavy599=cases.data(directory / 'parent.json')['state'])
    return script, expected, committed


def _sources(inputs, folder, mode):
    if mode == PRE:
        return {'profile': inputs / 'Deployment/fork/profile.json', 'initialize': inputs / 'LivePrefix/initialize.jsonl',
                'advance': folder / 'through505.jsonl'}
    profile, initialize, advance = cases.genesis(inputs, 'legacy', profile=PROFILE)
    return {'profile': profile, 'initialize': initialize, 'advance': advance}


def _command(ids, mode):
    flags = ['--parallel', str(WORKERS)] if mode == 'parallel' else []
    if mode != PRE:
        flags.append('--legacy-h600')
    lock = info(ROOT / producer.LOCK)['sha256']
    return ['@selection', *flags, '@profile', '@initialize', '@advance', '@sha', '@blake', '@native', '@pq',
            ids['pq']['sha256'], lock, '@shielded', str(CUT if mode == PRE else 599)]


def _session_run(inputs, folder, script, ids, mode):
    folder.mkdir()
    sources = _sources(inputs, folder, mode)
    if mode == PRE:
        with (inputs / 'LivePrefix/advance.jsonl').open('rb') as original, sources['advance'].open('xb') as cut:
            cut.writelines(islice(original, CUT))
    command = _command(ids, mode)
    paths = {**{k: row['path'] for k, row in ids.items()}, **{k: str(v) for k, v in sources.items()}}
    rows = capture_session(folder, script, [paths[a[1:]] if a.startswith('@') else a for a in command], step_timeout=900)
    receipt = {'command': command, 'sources': {k: info(v) for k, v in sources.items()}, 'exit': 0,
               'rows': rows, 'stderr': info(folder / 'stderr.log')}
    with (folder / 'receipt.json').open('xb') as f:
        f.write(cases.wire(receipt))
    return len(rows) - 1


def _run_identity(originals, ids, transcript, variant):
    programs = {k: ids[k] for k in ROLES}
    for k, row in programs.items():
        exact(set(row), {'path', 'sha256', 'bytes'}, k + ' selector executable identity fields')
        cases.require(Path(row['path']).is_absolute() and len(bytes.fromhex(row['sha256'])) == 32 and
                      type(row['bytes']) is int and row['bytes'] > 0, k + ' selector executable identity')
    return {'format': FORMAT, 'programs': programs, 'variant': variant, 'modes': list(_modes(variant)),
            'control': {'generation': fault_job(variant), 'pool': 'orchard', 'role': 'binding'}
            if variant in ('fault', 'fault-reduced') else None, 'extraTranscript': observations.digest(transcript),
            'originals': {name: sha256(originals[name]).hexdigest() for name in PRODUCTS}}


def run(inputs, originals, programs, folder, transcript, variant):
    """Capture real sessions; check() joins the independently accepted images."""
    inputs, folder = Path(inputs).resolve(strict=True), Path(folder).resolve()
    cases.require(folder.is_dir() and not any(folder.iterdir()), 'fork output must be an empty directory')
    ids = _ids({k: programs[k] for k in ROLES})
    identity = _run_identity(originals, ids, transcript, variant)
    script = _script(_blocks(inputs, originals), variant)
    scripts = {mode: script for mode in identity['modes']}
    if PRE in scripts:
        scripts[PRE], _, _ = _historical_script(inputs, review=False)
    captured = {mode: _session_run(inputs, folder / mode, scenario, ids, mode) for mode, scenario in scripts.items()}
    from nu8_generated_evidence import unchanged
    unchanged(_ids({k: programs[k] for k in ROLES}), ids, 'fork executables changed during capture')
    with (folder / 'run.json').open('xb') as f:
        f.write(cases.wire(identity))
    return {'variant': variant, 'commands': len(script.steps), 'captured': captured}


class _ForkObservation(observations.Observation):
    def __init__(self, inputs, script, first, records, accepted):
        self.accepted = {n: accepted[n] for n in ACCEPTED}
        self.lane = {'prefix': cases.LEGACY, 'profile': info(PROFILE)['sha256'], 'activation': 600}
        self.specs = {}
        for name, frame in script.blocks.items():
            source = cases.raw(frame)
            self.specs[name] = {'case': name, 'frame': frame, 'product': name,
                                'role': 'generated' if name in (NOTES, CHAIN, BAD) else 'curated',
                                'rawSha256': sha256(source).hexdigest(), 'parent': source[4:36][::-1].hex(),
                                'height': HEIGHTS[name], 'expect': {'status': 'ok', 'reason': ''}}
        super().__init__(ROOT, inputs, 'legacy', first, records, blocks=script.blocks, script=script,
                         curated=False, profile=PROFILE)

    def capture(self, n, state):
        if n == 'root':
            return super().capture(n, state)
        if n not in self.states:
            expected = self.accepted[n]
            observations.state_shape(expected, self.paths[n], self.blocks, self.base, self.totals[n], n)
            exact(self.agreement[n], observations.meta(expected)['history'], n + ' checked MMR')
            self.states[n] = expected
        exact(state, self.states[n], n + ' independently accepted complete state')

    def _step(self, name, status='ok', reason=''):
        step, clock = self.specs[name], self.times[name]
        frame = step['frame']
        if clock != frame['receivedAt']:
            step = dict(step, frame=dict(frame, receivedAt=clock))
        if status != 'ok':
            step = dict(step, expect={'status': status, 'reason': reason})
        return step

    def validate_attempt(self, trace, name, generation, height, status, reason):
        # Scheduling is checked separately. Do not mutate a decoded attempt:
        # spooled occurrences are re-read when the observer traverses them.
        if 'parallel' in trace:
            trace = {k: v for k, v in trace.items() if k != 'parallel'}
        if name in (A, B, C):
            exact(set(trace), stages.BASE | stages.PLANNED | {'equihash', 'shielded', 'recovery', 'history', 'charges'},
                  name + ' retained replay attempt fields')
            return super().validate_attempt(trace, name, generation, height, status, reason)
        exact(height, HEIGHTS[name], name + ' selector attempt height')
        step = self._step(name, 'ok' if status == 'checked' else status, reason)
        if status == 'timeDeferred':
            exact(trace, {'action': [], 'sapling': [], 'generation': generation, 'height': height,
                          'parent': step['parent'], 'profile': self.profile, 'receivedAt': self.times[name],
                          'treeJob': self.jobs+1, 'status': status, 'reason': 'local-future',
                          'earlySource': step['rawSha256'], 'stages': stages.MILESTONES[:2]},
                  name + ' only local-future context deferred')
            return
        from nu8_generated_state import check_attempt

        parent = self.script.parents[name]
        check_attempt(self.root, self.lane, step, self.states[parent], trace, self.records,
                      [self._step(n) for n in self.paths[parent]], session=self.session, generation=generation)


class _HistoricalObservation(observations.Observation):
    def __init__(self, inputs, script, first, records, expected, sources):
        self.expected = expected
        super().__init__(ROOT, inputs, 'cross', first, records, blocks=script.blocks, script=script,
                         profile=sources['profile'], advance=sources['advance'])

    def capture(self, n, state):
        if n in ('light599', 'heavy599') and n not in self.states:
            observations.state_shape(state, self.paths[n], self.blocks, self.base, self.totals[n], n)
            observations.historical_match(state, self.expected[n], n + ' retained historical replay')
            self.states[n] = state
            return
        super().capture(n, state)
        if n in (cases.L0, cases.L1, 'heavy600'):
            exact(state, self.expected[n], n + ' retained complete acceptance state')

    def validate_attempt(self, trace, name, generation, height, status, reason):
        if height < 600:
            exact(set(trace), {'session', 'generation', 'parent', 'height', 'receivedAt', 'profile', 'raw', 'status'},
                  name + ' historical replay attempt fields')
        super().validate_attempt(trace, name, generation, height, status, reason)


def _receipt(inputs, folder, script, ids, mode):
    wanted = {'receipt.json', 'requests.jsonl', 'replies.jsonl', 'stderr.log'}
    if mode == PRE:
        wanted.add('through505.jsonl')
    exact({p.name for p in folder.iterdir()}, wanted, mode + ' selector members')
    receipt = load((folder / 'receipt.json').read_bytes())
    exact(set(receipt), {'command', 'sources', 'exit', 'rows', 'stderr'}, mode + ' selector receipt fields')
    sources = _sources(inputs, folder, mode)
    if mode == PRE:
        with sources['advance'].open('rb') as cut, (inputs / 'LivePrefix/advance.jsonl').open('rb') as retained:
            for i in range(1, CUT + 1):
                row = retained.readline()
                cases.require(row.endswith(b'\n'), 'missing retained cut command ' + str(i))
                exact(cut.readline(), row, 'retained cut command ' + str(i))
            exact(cut.read(1), b'', 'extra historical cut commands')
    exact(receipt['sources'], {k: info(v) for k, v in sources.items()}, mode + ' selector source files')
    exact(receipt['command'], _command(ids, mode), mode + ' backend command')
    exact(receipt['exit'], 0, mode + ' selector exit')
    exact(receipt['stderr'], info(folder / 'stderr.log'), mode + ' provider stream receipt')
    exact(len(receipt['rows']), len(script.steps) + 1, mode + ' selector frame count')
    return receipt, sources


def _attempt_view(trace):
    return {'height': trace['height'], 'parent': trace['parent'], 'status': trace['status'],
            'reason': trace.get('reason', ''), 'rawSha256': trace['scope']['fingerprint'], 'stages': trace['stages']}


def _binding(trace, site=None):
    matches = []
    for row in trace['shielded']:
        req = row['request']
        for call in row['response']['calls']:
            where = (req['pool'], int(req['scope']['ordinal']), call['role'], call['index'])
            if (call['accepted'] is False if site is None else where == site):
                matches.append((row, call))
    cases.require(len(matches) == 1, 'fault and recovery must identify one provider verdict')
    return matches[0]


def _publication(variant, observed, event, originals):
    # The observer already checked real ancestry, ownership, and every public
    # image. These causal slices are stable across different process sessions.
    budget, continuation = event[BUDGET], event[RETRY]
    parent, notes = observed.states[B], observed.states[NOTES]
    parent_sha, notes_sha = observations.digest(parent), observations.digest(notes)
    exact([budget['active'], budget['stateSha256'], budget['status'], budget['progress']],
          [B, parent_sha, 'blocked', 1], 'publication budget must leave prior image installed')
    exact([a['height'] for a in budget['attempts']], [602], 'budget refused before H603 collector')
    exact([continuation['active'], continuation['stateSha256'], continuation['status'], continuation['progress']],
          [NOTES, notes_sha, 'published', 2], 'healthy publication continuation')
    exact([a['height'] for a in continuation['attempts']], [602, 603], 'healthy continuation rechecks full suffix')
    exact(continuation['attempts'][0], budget['attempts'][0], 'same independently checked private H602')
    exact(event[TIE]['stateSha256'], notes_sha, 'detached and restored same complete notes image')
    target = {'profile': observed.profile, 'origin': cases.LEGACY, 'activation': 600, 'forkCut': 602,
              'publicationCut': 601, 'target': NOTES, 'targetRawSha256': sha256(originals[NOTES]).hexdigest()}
    def retirement(label):
        stale = event[label]
        exact([stale['active'], stale['stateSha256'], stale['issuedSha256'], stale['status'], stale['progress'],
               stale['attempts']], [B, parent_sha, budget['issuedSha256'], 'stale', 0, []],
              label + ' stale ticket must not perform work or publish')
        return stale['status']

    fault = None
    if variant in ('fault', 'fault-reduced'):
        refused = event[FAULT]
        exact([refused['active'], refused['stateSha256'], refused['issuedSha256'], refused['status'], refused['progress']],
              [B, parent_sha, budget['issuedSha256'], 'rejected', 1], 'private semantic fault did not publish')
        exact(refused['attempts'][0], budget['attempts'][0], 'same private H602 with and without injected verdict')
        attempt = refused.pop('targetTrace')
        exact(attempt['generation'], fault_job(variant), 'static intervention generation')
        row, call = _binding(attempt)
        site = (row['request']['pool'], int(row['request']['scope']['ordinal']), call['role'], call['index'])
        exact((site[0], *site[2:]), ('orchard', 'binding', None), 'fault selector role')
        restored_row, restored_call = _binding(continuation['targetTrace'], site)
        q, restored_q = row['request'], restored_row['request']
        exact({**q, 'scope': {**q['scope'], 'job': restored_q['scope']['job']}}, restored_q,
              'healthy retry uses same shielded request with fresh job')
        exact(dict(call, accepted=True), restored_call, 'healthy retry differs solely in fault verdict at same site')
        fault = {**target, **refused, 'layer': 'injected native verdict', 'obligation': FAIL,
                 'site': {'pool': site[0], 'occurrence': site[1], 'role': site[2], 'index': site[3],
                          'argumentSha256': observations.digest(call['args'])},
                 'blockedHeight': 603, 'published': False, 'retiredTicket': retirement('stale-after-fault')}
    continuation.pop('targetTrace')
    return {'budget': {**target, **budget, 'layer': 'operational attempt budget', 'budget': 1,
                       'blockedHeight': 603, 'published': False, 'retiredTicket': retirement('stale-after-budget')},
            'fault': fault, 'healthy': {**target, **continuation, 'published': True}}


def _event(observed, reply):
    issued = sha256(b'[')
    for i, (rank, _, generation, clock) in enumerate(reply['issued']):
        if i:
            issued.update(b',')
        for data in iter_wire([rank, generation, clock], lf=False):
            issued.update(data)
    issued.update(b']\n')
    return {'active': observed.active, 'height': reply['height'], 'tip': reply['tip'], 'work': reply['work'],
            'status': reply['status'], 'progress': reply['progress'], 'stateSha256': observations.digest(reply['state']),
            'issuedSha256': issued.hexdigest(), 'attempts': [_attempt_view(a) for a in reply['attempts']]}


def _read_session(inputs, folder, script, ids, mode, records, accepted, originals, variant, *, paired=False,
                  committed=None, at_command=None):
    if at_command:
        at_command(mode, 'genesis-replay')
    receipt, sources = _receipt(inputs, folder, script, ids, mode)
    packets, schedules, event = [], [], {}
    stderr = folder / 'stderr.log'
    with (folder / 'requests.jsonl').open('rb') as qs, (folder / 'replies.jsonl').open('rb') as rs:
        reports = captured(rs)
        first = bound_reply(reports, receipt['rows'][0], 'genesis-replay', b'')
        cases.require(type(first['owner'][0]) is int and 0 <= first['owner'][0] < 2**64, 'selector session nonce')
        observed = (_HistoricalObservation(inputs, script, first, records, accepted, sources) if mode == PRE else
                    _ForkObservation(inputs, script, first, records, accepted))
        yield None, first if paired else None, None
        by_raw = {sha256(cases.raw(frame)).hexdigest(): frame for frame in script.blocks.values()}
        for i, step in enumerate(script.steps, 1):
            if at_command:
                at_command(mode, step.label)
            q = qs.readline()
            reply = bound_reply(reports, receipt['rows'][i], step.label, q)
            exact(q, producer.request(step, observed.owner(), (observed.saved or {}).get('owner'), observed.tickets),
                  step.label + ' source and owner command')
            for j, trace in enumerate(reply['attempts']):
                scoped = 'scope' in trace
                parallel = mode == 'parallel' and scoped
                exact('parallel' in trace, parallel, step.label + ' schedule placement')
                if parallel:
                    schedules.append({'step': step.label, 'ordinal': j, 'height': trace['height'],
                                      **check_schedule(trace, WORKERS)})
                if scoped and trace.get('transparent', {}).get('pq'):
                    frame = by_raw[trace['scope']['fingerprint']]
                    packets.extend(pq_packets(trace, frame, ids))
            observed.step(step, reply)
            if committed is not None and step.request['op'] == 'publish':
                retained_publication(reply, accepted[step.name], committed[step.name], by_raw.keys(), observed.profile)
            if step.label in (FIRST, TIE, BUDGET, FAULT, RETRY, 'stale-after-budget', 'stale-after-fault'):
                event[step.label] = _event(observed, reply)
                if step.label in (FAULT, RETRY):
                    event[step.label]['targetTrace'] = reply['attempts'][-1]
            elif step.label == 'rejected-' + BAD:
                declined, = reply['attempts']
                event[BAD] = _attempt_view(declined)
            if at_command and paired:
                at_command('paired', step.label)
            yield (load(q), reply, None) if paired else (None, None, None)
        if at_command:
            at_command(mode, 'summary')
        cases.require(not qs.read(1) and next(reports, None) is None, mode + ' extra selector frames')
    # Across workers, dispatch order is physical telemetry, not ownership.
    if mode == 'parallel':
        actual = read_pq_frames(stderr) if stderr.stat().st_size else []

        def order(packet):
            b = packet['request']['binding']
            return b['job'], b['occurrence'], b['index'], b['ordinal']

        exact(sorted(actual, key=order), sorted(packets, key=order), 'parallel native PQ exchange')
        cases.require(any(row['maxLive'] >= WORKERS for row in schedules), 'parallel selector did not exercise concurrency')
    else:
        check_pq(folder, stderr, packets)
    if mode == PRE:
        left, right = observed.describe(cases.L1), observed.describe('heavy600')
        cases.require(right['height'] < left['height'] and int(right['work']) > int(left['work']), 'heavier shorter fork')
        light, heavy = (observed.states[key] for key in ('light599', 'heavy599'))
        before, alternative = map(observations.meta, (light, heavy))
        exact(light['entries'], heavy['entries'], 'equal-body historical inventory')
        cases.require(before['history']['root'] != alternative['history']['root']
                      and int(before['chainWork']) < int(alternative['chainWork']), 'preactivation history and work')
        incumbent, replacement = (observed.states[key] for key in (cases.L1, 'heavy600'))
        changed = [key for key, value in observations.meta(incumbent).items()
                   if key.endswith('ValueBalance') and value != observations.meta(replacement)[key]]
        cases.require(incumbent['entries'] != replacement['entries'] and incumbent['fdldf'] != replacement['fdldf']
                      and {'transparentValueBalance', 'deferredValueBalance', 'nsmValueBalance'} <= set(changed),
                      'different installed funded inventories and balances')
        exact(observed.active, 'heavy600', 'shorter history must actually publish')
        summary = {'origin': 'configured funded genesis; retained originals, fresh selector', 'cut': CUT,
                   'firstDivergence': CUT+1, 'commands': len(script.steps), 'historicalAttempts': observed.old_jobs,
                   'modernAttempts': observed.jobs, 'lighterLonger': left, 'heavierShorter': right,
                   'preactivationRoots': [s['history']['root'] for s in (before, alternative)],
                   'publishedBalanceDifferences': [*changed, 'fdldf'],
                   'reference': 'retained standalone acceptance images and modern Commit chain identity, not Zebra fork choice',
                   'publications': observed.publications}
    else:
        left, right = (observations.meta(observed.states[n]) for n in (NOTES, CHAIN))
        exact(left['chainWork'], right['chainWork'], 'published tie work')
        pools = [p for p in observations.POOLS if any(left[p+suffix] != right[p+suffix] for suffix in
                                                     ('Root', 'Frontier', 'LeafCount', 'ValueBalance'))]
        cases.require(pools and observed.states[NOTES]['entries'] != observed.states[CHAIN]['entries'],
                      'siblings must differ in typed coins and shielded state, not just header')
        exact(event[FIRST]['active'], CHAIN, 'checked-first installation')
        exact(event[TIE]['active'], NOTES, 'received-first replacement')
        exact(observed.active, NOTES, 'healthy continuation installed')
        summary = {'publication': _publication(variant, observed, event, originals),
                   'plans': observed.plans, 'states': {n: observations.digest(observed.states[n]) for n in ACCEPTED},
                   'fork': {'checkedFirst': event[FIRST], 'receivedFirst': event[TIE], 'shieldedDifference': pools,
                            'rejectedSibling': event[BAD]},
                   'modernAttempts': observed.jobs}
    yield None, None, {**summary, 'schedules': schedules, 'pqExchanges': len(packets)}


def _paired(script, streams):
    labels = ['genesis-replay', *(step.label for step in script.steps), 'provider-receipts']
    try:
        result = None
        for label, rows in zip(labels, zip(*streams, strict=True), strict=True):
            q, reply, _ = rows[0]
            if label == 'genesis-replay':
                sessions = [r[1]['owner'][0] for r in rows]
            for (other_q, other_reply, _), other_session in zip(rows[1:], sessions[1:], strict=True):
                if q is not None:
                    compare_nonce(q, other_q, sessions[0], other_session)
                if reply is not None:
                    compare_nonce(reply, other_reply, sessions[0], other_session, ignore_parallel=True)
            result = [row[2] for row in rows]
        return result
    finally:
        for stream in streams:
            stream.close()


def check(inputs, originals, ids, folder, transcript, variant, accepted, *, at_command=None):
    """Rebuild the roster, independently validate replies, and compare complete images."""
    inputs, folder = Path(inputs), Path(folder)
    identity = _run_identity(originals, ids, transcript, variant)
    exact({p.name for p in folder.iterdir()}, {'run.json', *identity['modes']}, 'fork capture members')
    exact(load((folder / 'run.json').read_bytes()), identity, 'fork capture identity')
    records = trees.transcript(inputs) + transcript
    with trees.trees.Trees(transcript=records):
        pass
    script = _script(_blocks(inputs, originals), variant)
    modern_modes = [m for m in identity['modes'] if m != PRE]
    streams = [_read_session(inputs, folder / m, script, ids, m, records, accepted, originals, variant,
                             paired=len(modern_modes) > 1, at_command=at_command) for m in modern_modes]
    by_mode = _paired(script, streams)
    semantic = {k: v for k, v in by_mode[0].items() if k != 'schedules'}
    for mode in by_mode[1:]:
        exact({k: v for k, v in mode.items() if k != 'schedules'}, semantic, 'paired selector semantic summary')
    historic = None
    if PRE in identity['modes']:
        pre, expected, committed = _historical_script(inputs)
        historic, = _paired(pre, [_read_session(inputs, folder / PRE, pre, ids, PRE, records, expected, originals,
                                                variant, committed=committed, at_command=at_command)])
    return {'variant': variant, 'commands': len(script.steps), **semantic, 'preactivation': historic,
            'modes': {mode: {'workers': WORKERS if mode == 'parallel' else None, 'schedules': row['schedules']}
                      for mode, row in zip(modern_modes, by_mode, strict=True)}}


def compare(full, reduced):
    """The permitted reduction removes only no-op advertisements, never block bytes."""
    variants = (full['variant'], reduced['variant'])
    cases.require(variants in (('full', 'reduced'), ('fault', 'fault-reduced')), 'selector reduction variants')
    cases.require(reduced['commands'] < full['commands'], 'selector reduction must drop unrelated commands')
    exact(full['publication']['fault'] is not None, variants[0] == 'fault', 'selector reduction fault classification')
    for key in ('publication', 'states', 'plans', 'fork', 'modernAttempts', 'pqExchanges'):
        exact(reduced[key], full[key], 'selector reduction preserved ' + key)
    return {'commands': [full['commands'], reduced['commands']], 'publication': reduced['publication'],
            'classification': 'smaller command roster; original bytes unchanged'}
