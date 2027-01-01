"""Selection scenarios. Expectations are fixed before the actor receives a command.

Each reference checkpoint comes from a different, forward-only process. For the
finite configured forks the only non-original suffix is one mined sibling.
"""
from copy import deepcopy
from dataclasses import dataclass
from pathlib import Path

from branch_reference import normalized
from branch_replay import _forward_session, lifecycle
from branch_sessions import encode
from historical_reports import REPORT_FIELDS
from report_transport import array, canonical_sha, identical
from review_transport import require
from sapling_recovery_transport import load_pinned_script_frames
import seed_histories as histories
import seed_reference as seed
from utxo_provenance_reference import read_original
from work_reference import bits_of, total_work, work


def raw(frame):
    return bytes.fromhex(frame['request']['sourceHex'])


def header(frame):
    data = raw(frame)
    block = read_original(data)
    return dict(block=block.block_hash, parent=block.parent_hash, rawSha256=block.raw_sha256,
                bits=bits_of(data[:block.header_stop]), receivedAt=frame['receivedAt'])


def sources(inputs):
    init, frames, entries = histories.prepare(inputs)
    original = [header(frame) for frame in frames]
    for i, block in enumerate(original):
        require(block['block'] == entries[i]['tip'] and block['parent'] == entries[i]['parent'],
                f'original header association H{i+1}')
    exact, exact_entries = histories.alternate_h279(inputs, init, frames)
    alternate, = [f for f in load_pinned_script_frames(inputs, 'script-fork.input.jsonl')
                  if f['request']['id'] == 'fork-valid-accepted']
    siblings = {279: exact, 478: alternate}
    for height, frame in siblings.items():
        row, other = original[height - 1], header(frame)
        require(row['parent'] == other['parent'] and row['block'] != other['block'] and
                row['rawSha256'] != other['rawSha256'] and row['bits'] == other['bits'], 'not tied siblings')
    return init, frames, entries, siblings, exact_entries, original


def limits(anchor='research', floor=0, horizon=None):
    return dict(anchor=anchor, retainedFrom=floor, maxUndo=horizon)


def best(rows):
    eligible = [r for r in rows if r['status'] == 'checked']
    return min(eligible, key=lambda x: (-int(x['work']), x['rank']))['rank'] if eligible else None


def compare_rows(label, actual, expected):
    require(isinstance(actual, dict) and actual.keys() - REPORT_FIELDS == expected.keys(), label + ': reply fields')
    for k, v in expected.items():
        if k == 'state' and v is not None:
            require(identical(normalized(actual[k]), v), label + ': complete state')
        elif k == 'checked' and v is not None:
            require(array(actual[k]) and identical(sorted(actual[k], key=lambda x: x['rank']),
                    sorted(v, key=lambda x: x['rank'])), label + ': checked inventory')
        else:
            require(identical(actual[k], v), f'{label}: {k} expected {v!r}, got {actual[k]!r}')


def compare_work(state, bits, tip):
    meta = state['snapshot'][0]['state']
    require(meta['chainWork'] == str(total_work(bits)) and meta['tip'] == tip and meta['height'] == len(bits)-1,
            'stored score not the complete chronological sum')
    headers = [h for frame in state['snapshot'] if frame.get('component') == 'headers' for h in frame['entries']]
    require(headers and state['headerWork'] == [work(h['nBits']) for h in headers], 'header work readback')


@dataclass(frozen=True)
class PathInfo:
    height: int
    tip: str
    total: int
    sibling: bool = False

    def cut(self, other):
        if self.sibling != other.sibling:
            fork = self if self.sibling else other
            return min(fork.height - 1, self.height, other.height)
        return min(self.height, other.height)


class Schedule:
    """Ordinal book for one selected fork. It never uses an output as an input."""
    def __init__(self, init, frames, base, paths, states, entries):
        self.init, self.paths, self.states, self.entries = init, paths, states, entries
        self.initial, self.base, self.gen, self.rev = frames[:base], base, base, 0
        self.active, self.checked, self.admitted = base, {}, {}
        self.issued = list(range(1, base + 1))
        self.policy = limits()
        self.commands, self.expected = [], []

    def describe(self, rank, key):
        candidate, current = self.paths[key], self.paths[self.active]
        common = current.cut(candidate)
        anchor, horizon = self.policy['anchor'], self.policy['maxUndo']
        status = 'checked'
        if anchor is None:
            status = 'missingAnchor'
        elif isinstance(anchor, dict):
            h = anchor['height']
            if h > candidate.height or anchor['block'] != (candidate.tip if h == candidate.height else self.paths[h].tip):
                status = 'outsideAnchor'
        if status == 'checked':
            if common < self.policy['retainedFrom']:
                status = 'pruned'
            elif horizon is not None and current.height - common > horizon:
                status = 'horizon'
        return dict(rank=rank, height=candidate.height, tip=candidate.tip, work=str(candidate.total),
                    cut=common, status=status)

    def table(self):
        return [self.describe(rank, key) for rank, key in self.checked.items()]

    def send(self, name, op, status, *, result=None, advance=0, revision=0, progress=0, full=True, **args):
        self.commands.append(dict(op='work' + op, generation=self.gen, revision=self.rev, observe=full, **args))
        self.gen += advance
        self.rev += revision
        path = self.paths[self.active]
        self.expected.append((name, dict(status=status, rank=result, generation=self.gen, revision=self.rev,
                              height=path.height, tip=path.tip, work=str(path.total), progress=progress,
                              checked=self.table() if full else None, state=self.states[self.active] if full else None)))

    def open(self, bad=None):
        args = dict(profile=self.init['profileId'], digest=self.init['profileSha256'], genesis=self.init['block']['hash'])
        if bad:
            args[bad] = '00' * 32
            self.send('wrong-' + bad, 'Open', 'wrongContext', policy=self.policy, full=False, **args)
        else:
            self.checked[0] = self.active
            self.send('open', 'Open', 'checked', policy=self.policy, result=0, **args)

    def receive(self, name, parent, frame, *, expected='pending', again=None, **extra):
        rank = again
        if expected == 'pending':
            rank = len(self.admitted) + 1
            self.admitted[rank] = frame
        self.send(name, 'Receive', expected, result=rank, revision=int(expected == 'pending'), parent=parent,
                  sourceHex=frame['request']['sourceHex'], receivedAt=frame['receivedAt'], full=False, **extra)
        return rank

    def check(self, name, rank, key=None, *, status='checked', budget=1, frame=None, failure=None):
        if status == 'checked':
            self.checked[rank] = key
        attempted = int(status not in ('duplicate', 'pending', 'stale'))
        self.send(name, 'Check', status, result=None if status == 'stale' else rank,
                  advance=attempted, revision=attempted, rank=rank, budget=budget, block=frame or self.admitted[rank])
        if failure is not None:
            stage, reason = failure
            self.expected[-1][1]['failure'] = dict(stage=stage, reason=reason)

    def configure(self, name, policy):
        self.policy = policy
        self.send(name, 'Policy', 'checked', policy=policy, revision=1)

    def plan(self, name, rank=None, status='checked'):
        predicted = best(self.table())
        allowed = self.describe(-1, self.active)['status'] == 'checked'
        expected = 'empty' if predicted is None else 'checked' if allowed else 'activeExcluded'
        require(expected == status and rank == (predicted if allowed else None), name + ': inconsistent reference plan')
        self.owner, self.selected = [self.gen, self.rev], rank
        self.send(name, 'Plan', status, result=rank)

    def publish(self, name, *, budget=1024, status='published', owner=None):
        progress = advance = 0
        if status != 'stale':
            key = self.checked[self.selected]
            current, target = self.paths[self.active], self.paths[key]
            cut = current.cut(target)
            count = target.height - cut
            progress = min(count, budget)
            if count > budget:
                require(status == 'blocked', 'expected operational refusal')
                advance = progress + 1
            else:
                require(status == 'published', 'expected a successful switch')
                self.active = key
                self.issued[cut:] = range(self.gen+1, self.gen+1+count)
                advance = max(1, count)
        self.send(name, 'Publish', status, budget=budget, owner=owner or self.owner, advance=advance,
                  progress=progress, result=self.selected if owner is None else None)

    def rewind(self, name, rank, status='checked'):
        if status == 'checked':
            self.active = self.checked[rank]
            del self.issued[self.paths[self.active].height:]
        self.send(name, 'Rewind', status, rank=rank, result=rank if status == 'checked' else None,
                  advance=int(status == 'checked'))

    def audit(self, name, k, backed):
        rows = [dict(e, issued=i) for e, i in zip(self.entries[self.active], self.issued, strict=True)]
        expected = seed.expected(self.init, rows, len(rows), k, self.gen)
        require(expected['backed'] is backed, name + ': wrong independent audit landmark')
        self.commands.append(dict(op='seedAudit', checkpoint=k))
        self.expected.append((name, expected))

    def run(self, session, name):
        cmd = dict(op='switch', generation=0, blocks=self.initial, undo=[], observe=True)
        rows = session(name, 'native', self.init, [cmd, *self.commands] if self.base else self.commands)
        prefix = rows[1] if self.base else rows[0]
        require(prefix['status'] == ('ok' if self.base else 'initialized') and prefix['generation'] == self.base and
                normalized(prefix['state']) == self.states[self.base], name + ': prefix differs from forward replay')
        records = {}
        for (label, expected), actual in zip(self.expected, rows[2 if self.base else 1:], strict=True):
            require(label not in records, 'duplicate case ' + label)
            if 'checkpoint' in expected:
                seed.compare(actual, expected)
            else:
                compare_rows(label, actual, expected)
            records[label] = {k: v for k, v in expected.items() if k not in ('state', 'entries')}
            records[label]['responseSha256'] = canonical_sha(actual, lf=False)
        return records


def _fork(s, frames, alternate):
    for bad in ('profile', 'digest', 'genesis'):
        s.open(bad)
    s.open()
    s.send('provisional-only', 'Announce', 'announced', advertised=1 << 330)
    s.plan('incumbent-only', 0)
    s.publish('incumbent-no-op')
    original = frames[477]
    s.receive('unknown-parent', 99, original, expected='unknownParent')
    s.receive('caller-score', 0, original, expected='blocked', score=1 << 300)
    malformed = deepcopy(original)
    malformed['request']['sourceHex'] += '00'
    s.receive('not-an-exact-buffer', 0, malformed, expected='unsupported')
    invalid = deepcopy(original)
    data = bytearray(raw(original))
    data[104:108] = bytes(4)
    invalid['request']['sourceHex'] = data.hex()
    bad = s.receive('zero-target-observed', 0, invalid)
    s.check('zero-target-refused', bad, status='rejected', failure=('prepare', 'difficulty'))
    first = s.receive('earlier-sibling', 0, alternate)
    second = s.receive('later-original', 0, original)
    child = s.receive('observed-child', second, frames[478])
    s.check('unvalidated-parent', child, status='pending')
    s.check('budget-exhausted', first, status='blocked', budget=0, failure=('operational', 'resource'))
    s.check('wrong-completion-source', first, status='stale', frame=original)
    s.plan('nothing-provisional-wins', 0)
    s.check('later-validated-first', second, 478)
    s.publish('check-invalidated-ticket', status='stale')
    s.plan('only-checked-sibling', second)
    s.publish('later-active')
    s.check('earlier-validated-last', first, 'sibling')
    s.receive('duplicate-foreign-time', 0, dict(alternate, receivedAt=1), expected='duplicate', again=first)
    s.check('cannot-refresh', first, status='duplicate')
    s.plan('first-leaf-beats-incumbent', first)
    s.publish('tie-switch')
    s.rewind('not-our-ancestor', second, 'wrongContext')
    s.plan('first-retains-tie', first)
    saved = s.owner
    s.rewind('detach-tied-leaf', 0)
    s.publish('stale-on-detach', status='stale')
    s.plan('same-rank-on-reapply', first)
    s.publish('reapply-first-leaf')
    s.plan('return-to-identical-tip', first)
    s.publish('aba-owner-rejected', owner=saved, status='stale')
    third = s.receive('observe-activation', child, frames[479])
    s.publish('new-revision-same-generation', status='stale')
    s.check('h479-original', child, 479)
    s.check('h480-original', third, 480)
    s.configure('anchor-unavailable', limits(None))
    s.plan('empty-without-trust', status='empty')
    s.configure('original-anchor', limits(dict(height=478, block=s.paths[478].tip)))
    s.plan('no-implicit-active-eviction', status='activeExcluded')
    s.configure('alternate-anchor', limits(dict(height=478, block=s.paths['sibling'].tip)))
    s.plan('outside-anchor-still-valid', first)
    s.configure('pruned-before-478', limits(floor=478))
    s.publish('policy-invalidated-plan', status='stale')
    s.plan('unavailable-common-cut', first)
    s.configure('zero-rollback', limits(horizon=0))
    s.plan('outside-horizon', first)
    s.configure('inclusive-bound', limits(dict(height=420, block=s.paths[420].tip), 477, 1))
    s.plan('heavier-eligible', third)
    s.publish('late-failure', budget=2, status='blocked')
    s.plan('retry-unchanged-collection', third)
    s.publish('retry-complete')
    s.audit('heavier-unbacked', 278, False)
    s.plan('audit-not-filter', third)
    s.publish('no-op-after-audit')
    s.rewind('activation-rollback', child)
    s.audit('before-seed-storage', 279, True)
    s.plan('activation-again', third)
    s.publish('activation-replayed')
    s.audit('after-seed-storage', 279, True)
    rank = third
    for h in range(481, 484):
        rank = s.receive(f'notice-{h}', rank, frames[h-1])
        s.check(f'checked-{h}', rank, h)
        s.plan(f'plan-{h}', rank)
        s.publish(f'published-{h}')
    s.rewind('horizon-refuses-detach', third, 'horizon')
    s.configure('retain-all', limits())
    s.rewind('remove-shielded-and-spend', child)
    s.plan('validated-suffix-unchanged', rank)
    s.publish('reapply-shielded-and-spend')
    s.audit('healthy-continuation', 279, True)


def _clock_cases(session, init, frames, alternate, paths, states):
    """Fixed original H478 bytes; only validation times change on the positive paths."""
    t0, t1, stamp = 1795773201, 1795773202, 1795780402
    allowance = init['consensus']['exceptions']['localFutureSeconds']
    prefix = [dict(f, receivedAt=t0) for f in frames[:477]]
    times = [int.from_bytes(raw(f)[100:104], 'little') for f in prefix]
    b, c = (dict(f, receivedAt=t1) for f in (frames[477], alternate))
    identities = [header(f) for f in (b, c)]
    require(allowance == 7200 and max(times) == 1795780327 <= t0 + allowance < stamp == t1 + allowance and
            [r['rawSha256'] for r in identities] == [
                '38d4f44c971ce836a3e45e329e7ff3a7d9cf7792669c9b7bd4307b7faae0121b',
                '9fddfb54cc749fc0b549b4bdecf6777d3f6792c10ee478950ff2c5385b9dda5d'] and
            all(r['bits'] == 536910410 for r in identities) and
            all(int.from_bytes(raw(f)[100:104], 'little') == stamp for f in (b, c)) and
            paths[478].total == paths['sibling'].total == 75055, 'wrong H478 clock witness')
    early = dict(b, receivedAt=t0)
    entries = {478: seed.inventory(init, prefix + [b]), 'sibling': seed.inventory(init, prefix + [c])}
    entries[477] = entries[478][:-1]
    result = {}
    for delayed in (True, False):
        name = 'clock-delayed' if delayed else 'clock-retry'
        s = Schedule(init, prefix, 477, paths, states, entries)
        s.open()
        first = s.receive('receive-B-T0', 0, early)
        if delayed:
            s.check('first-check-at-T1', first, 478, frame=b)
            s.plan('first-still-owns-rank', first)
            s.publish('publish-delayed-B')
            s.audit('delayed-B-source-T1', 279, True)
            result[name] = s.run(session, name)
            continue

        s.plan('plan-before-deferral', 0)
        s.check('defer-B-T0', first, status='timeDeferred', failure=('prepare', 'local-future'))
        s.publish('deferred-scope-retired', status='stale')
        s.receive('receive-B-T1', 0, b, expected='duplicate', again=first)
        second = s.receive('receive-C-T1', 0, c)
        s.check('admit-C-first', second, 'sibling')
        s.plan('only-C-checked', second)
        s.publish('publish-C')
        s.audit('C-source-T1', 279, True)
        s.plan('C-live-ticket', second)
        s.check('before-reception', first, status='stale', frame=dict(b, receivedAt=t0-1))
        s.check('different-raw', first, status='stale', frame=c)
        s.send('clock-out-of-range', 'Check', 'blocked', rank=first, budget=1, block=dict(b, receivedAt=2**64))
        s.send('old-owner-with-fresh-clock', 'Check', 'stale', rank=first, budget=1, block=b)
        s.commands[-1]['generation'] -= 1
        s.check('missing-receipts', first, status='blocked', failure=('finish', 'receipt'),
                frame=dict(b, finalize=dict(b['finalize'], receipts=[])))
        s.publish('failed-attempt-invalidates-ticket', status='stale')
        s.check('foreign-receipts', first, status='blocked', failure=('finish', 'receipt'),
                frame=dict(b, finalize=c['finalize']))
        s.plan('C-before-B-admission', second)
        s.check('admit-B-T1', first, 478, frame=b)
        s.publish('clock-retry-invalidates-ticket', status='stale')
        s.plan('B-wins-tie', first)
        later = dict(b, receivedAt=t1+1)
        s.receive('certified-duplicate', 0, later, expected='duplicate', again=first)
        s.check('certified-clock-frozen', first, status='duplicate', frame=later)
        s.publish('publish-B-over-C')
        s.audit('B-source-T1', 279, True)
        s.rewind('detach-B', 0)
        s.audit('retained-T0-prefix', 279, True)
        s.plan('B-wins-after-detach', first)
        s.publish('reapply-B')
        s.audit('B-replayed-T1', 279, True)
        wrong = s.receive('different-parent-different-rank', second, b)
        s.check('cannot-reparent-B', wrong, status='unknownParent', failure=('prepare', 'parent'))
        # A malformed header at median equality fails before PoW/receipt work.
        changed = bytearray(raw(b))
        changed[100:104] = sorted(times[-11:])[5].to_bytes(4, 'little')
        bad = s.receive('median-equality-notice', 0, dict(b, request=dict(b['request'], sourceHex=changed.hex())))
        s.check('median-equality-refused', bad, status='rejected', failure=('prepare', 'header-time'))
        s.plan('healthy-after-refusals', first)
        s.publish('unchanged-B')
        s.audit('B-still-T1', 279, True)
        result[name] = s.run(session, name)
    return result


def _seed_fork(s, frames, alternate):
    s.open()
    exact = s.receive('exact-first', 0, alternate)
    original = s.receive('underclaimed-second', 0, frames[278])
    s.check('underclaimed-checked', original, 279)
    s.plan('choose-underclaimed', original)
    s.publish('underclaimed-active')
    s.audit('certificate-at-cut', 279, True)
    s.check('exact-checked', exact, 'sibling')
    s.plan('earlier-exact-claim', exact)
    s.audit('read-only-while-planned', 279, True)
    s.publish('unbacked-branch-installed')
    s.audit('no-inherited-certificate', 279, False)
    s.rewind('remove-exact-claim', 0)
    s.plan('heavier-than-parent-without-backing', exact)
    s.publish('heavier-without-backing')
    s.audit('still-not-backed', 279, False)
    child = s.receive('cross-nu6', original, frames[279])
    s.check('nu6-checked', child, 280)
    s.plan('work-before-reception', child)
    s.publish('nu6-published')
    s.audit('certificate-reconstructed', 279, True)


def _controls(states):
    before, after = states[479], states[480]
    prior, next_epoch = (s['snapshot'][0]['state']['history'] for s in (before, after))
    require(prior['branchId'] != next_epoch['branchId'] and next_epoch['leafCount'] == 1 and
            before['nsmRaw'] == 0 and after['nsmRaw'] == 20001, 'missing epoch/reserve distinction')
    def keys(h, field):
        return {encode(key) for key, _ in states[h]['maps'][field]}
    spent = set().union(*(keys(h, 'utxos') for h in range(479, 483))) - keys(483, 'utxos')
    nullifiers = keys(483, 'orchardNullifiers') - keys(479, 'orchardNullifiers')
    anchors = keys(483, 'orchardAnchors') - keys(479, 'orchardAnchors')
    require(spent and nullifiers and anchors, 'missing fork-local spend, nullifier or anchor')
    def challenge(name, h, field, altered):
        expected = states[h]
        maps = expected['maps'] | {field: altered}
        try:
            compare_rows(name, dict(state=expected | {'maps': maps}), dict(state=expected))
        except ValueError as error:
            require(str(error) == name + ': complete state', 'unexpected rejection reason')
            return canonical_sha(altered, lf=False)
        raise ValueError('state observer accepted ' + name)
    coins = states[483]['maps']['utxos']
    changed = deepcopy(coins)
    changed[0][1]['value'] += 1
    old = [pair for pair in states[481]['maps']['utxos'] if encode(pair[0]) in spent]
    require(len(old) == len(spent) == 1, 'expected a genuine H482 spend')
    leaked = states[483]['maps']['orchardNullifiers']
    return {'spent-outpoint': old[0], 'orchard-nullifiers': [k.decode().strip() for k in sorted(nullifiers)],
            'orchard-anchors': [k.decode().strip() for k in sorted(anchors)],
            'activation-epoch': [prior, next_epoch],
            'changed-coin-same-key': challenge('changed amount', 483, 'utxos', changed),
            'retained-spent-coin': challenge('spent coin', 483, 'utxos', coins + old),
            'leaked-nullifiers': challenge('leaked keys', 479, 'orchardNullifiers', leaked)}


def exercise(inputs: Path, session):
    init, frames, entries, siblings, exact_entries, original = sources(inputs)
    words = [init['block']['nBits'], *[block['bits'] for block in original]]
    tips = {0: init['block']['hash'], **{h: b['block'] for h, b in enumerate(original, 1)}}
    total, paths = 0, {}
    for h, word in enumerate(words):
        total += work(word)
        paths[h] = PathInfo(h, tips[h], total)
    heights = {278, 279, 280, *range(477, 484)}
    states = _forward_session(session, 'original-forward', init, frames, tips, heights)
    for h, state in states.items():
        compare_work(state, words[:h+1], tips[h])
    result = {'coordinates': _controls(states), 'headers': original, 'genesis': init['block'], 'siblings': {}}
    for h, schedule in ((478, _fork), (279, _seed_fork)):
        alternate = siblings[h]
        info = header(alternate)
        result['siblings'][str(h)] = info
        sibling = PathInfo(h, info['block'], paths[h].total, True)
        refs = _forward_session(session, f'sibling-{h}-forward', init, frames[:h-1] + [alternate],
                                {**tips, h: sibling.tip}, {h-1, h})
        require(refs[h-1] == states[h-1], 'different common ancestors')
        compare_work(refs[h], words[:h] + [info['bits']], sibling.tip)
        known, checkpoints = {**paths, 'sibling': sibling}, {**states, 'sibling': refs[h]}
        if h == 478:
            result.update(_clock_cases(session, init, frames, alternate, known, checkpoints))
        s = Schedule(init, frames, h-1, known, checkpoints,
                     {**{k: entries[:k] for k in heights}, 'sibling': exact_entries})
        schedule(s, frames, alternate)
        result[f'fork-{h}'] = s.run(session, f'fork-{h}')
    result['live-owners'] = lifecycle(session, init, frames)
    provider = Schedule(init, frames, 0, paths, states, {})
    provider.open()
    rank = provider.receive('provider-input', 0, frames[0])
    provider.check('provider-unavailable', rank, status='blocked', failure=('operational', 'provider'))
    provider.plan('unavailable-cannot-score', 0)
    result['provider'] = provider.run(session, 'unavailable-sha')
    # As in the branch controls, this schedule alteration is a supplied
    # capability case. No configured history or NU8 admission claim here.
    supplied = deepcopy(init)
    supplied['consensus']['activations']['nu8'] = 482
    supplied_refs = _forward_session(session, 'supplied-forward', supplied, frames[:481], tips, {481})
    s = Schedule(supplied, frames, 481, paths, supplied_refs, {})
    s.open()
    rank = s.receive('future-notice', 0, frames[481])
    s.check('nu8-unsupported', rank, status='unsupported', failure=('capability', 'nu8'))
    s.plan('incumbent-not-future', 0)
    result['supplied-cutoff'] = s.run(session, 'supplied-cutoff')
    return result, words + [row['bits'] for row in result['siblings'].values()]
