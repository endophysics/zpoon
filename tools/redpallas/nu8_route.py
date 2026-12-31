#!/usr/bin/env python3
"""Focused executed qualification of --local-redpallas on both production consumers."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import shlex
import sys

from nu8_route_compare import compare_attempt, digest, fully_shielded, hex_bytes, nat, require, wire
from nu8_route_inputs import (BASE, FAILURES, ROOT, build_identity, capsule, file_info, new_cases,
                              program, save, setup, write_capsule)
from nu8_route_proxy import packets, write

sys.path.insert(0, str(ROOT / 'tools'))
from bonsai_session import Session
from nu8_reports import captured
from v7_digest_json import load
import nu8_ledger
import nu8_worker


def recovery_source(trace, raw):
    """The one-shot recovery exchange belongs to the original coinbase, not another batch."""
    coinbase = [row['request'] for row in trace.get('shielded', [])
                if row['request']['pool'] == 'ironwood' and nat(row['request']['scope']['ordinal']) == 0]
    recovery = trace.get('recovery', [])
    require(len(recovery) == len(coinbase), 'native ledger: recovery ownership')
    for job, row in zip(coinbase, recovery, strict=True):
        request = row['request']
        require(request['rawSha256'] == trace['scope']['fingerprint'] == sha256(raw).hexdigest(),
                'native ledger: recovery block')
        actions = job['bundle']['actions']
        require(len(actions) == len(request['actions']), 'native ledger: recovery action inventory')
        start, stop = map(nat, job['scope']['source'] if 'key' in job['scope']
                          else (job['scope']['start'], job['scope']['stop']))
        for action, encoded in zip(actions, request['actions'], strict=True):
            payload = hex_bytes(encoded, 820)
            at = raw.find(payload, start, stop)
            require(at >= 0 and encoded.startswith(''.join(action[k] for k in ('cv', 'nf', 'rk', 'cmx', 'epk'))),
                    'native ledger: recovery action source')
            start = at + len(payload)


class Lane:
    def __init__(self, worker, out, cases, observations, selection, enabled, width, *, capture=True):
        self.capture = capture
        self.observations = observations
        self.ledger = Counter(processes=0, packets=0, recovery=0, emptySteps=0)
        self.last_release_ns = 0
        self.worker = worker
        self.out = out
        self.cases = cases
        self.selection = selection
        self.enabled = enabled
        self.width = width
        self.reply = worker.receive()
        require(self.reply['status'] == ('checked' if selection else 'initialized') and self.reply['height'] == 599,
                'historical replay root was not reached')
        self.steps = {}
        self.installed = {}
        self.ranks = {}

    def tip(self, reply=None):
        r = self.reply if reply is None else reply
        return r['tip'] if self.selection else self.state(r)['historical']['snapshot'][0]['state']['tip']

    def state(self, reply=None):
        r = self.reply if reply is None else reply
        return r['state' if self.selection else 'observed']

    def generation(self, reply):
        return reply['owner'][1] if self.selection else reply['generation']

    def session(self, reply):
        return reply['owner'][0] if self.selection else reply['session']

    def frame(self, name, at=None):
        frame = self.cases[name]['frame']
        return frame if at is None else dict(frame, receivedAt=at)

    def future_clock(self):
        return int.from_bytes(self.cases['mixed']['raw'][100:104], 'little') - 7201

    def step(self, label, cmd, inputs=(), *, status, attempt='ok', fault=None, failed_site=None,
             advance=None, progress=0, install=None, at=None):
        require(label not in self.steps, 'duplicate qualification step')
        before = self.reply
        generation = self.generation(before)
        folder = self.out / 'native' / label
        control = {'folder': str(folder), 'fault': fault, 'transaction': 2,
                   'index': failed_site['index'] if failed_site else None,
                   'rendezvous': fault == 'later-mismatch' and self.width == 4,
                   'previous': str(self.out / 'native' / 'native-false')}
        cmd = ({'owner': before['owner'], 'observe': True} if self.selection else
               {'session': before['session'], 'generation': generation}) | cmd
        request = wire(cmd)
        if self.capture:
            folder.mkdir()
            write(self.out / 'control.json', control)
            with (self.out / 'requests.jsonl').open('ab') as stream:
                stream.write(request)
        else:
            require(folder.is_dir(), f'{label}: physical receipt directory absent')
        r = self.worker.exchange(request)
        require(r['status'] == status, f"{label}: worker {r['status']} != {status}: {r.get('reason')}")
        require(r['progress'] == progress and self.session(before) == self.session(r), f'{label}: publication progress or session')
        if advance is None:
            advance = len(inputs)
        require(self.generation(r) == generation + advance, f'{label}: generation did not retire exactly')
        if self.selection:
            require(r['owner'][2] >= before['owner'][2], f'{label}: journal revision regressed')
        require(len(r['attempts']) == len(inputs), f'{label}: executed candidate inventory')
        ledger = nu8_ledger.validate(folder, r['attempts'], self.width, rendezvous=control['rendezvous'],
                                     after_ns=self.last_release_ns)
        native = ledger.packets
        self.last_release_ns = ledger.end_ns
        self.ledger.update(processes=ledger.processes, packets=len(native), emptySteps=int(not ledger.processes),
                           recovery=sum(len(a.get('recovery', [])) for a in r['attempts']))
        rows = []
        used = 0
        for i, (name, trace) in enumerate(zip(inputs, r['attempts'], strict=True)):
            c = self.cases[name]
            require(trace['height'] == c['height'], f'{label}: checked height')
            job = generation + i
            direct = [p for p in native if int(p['request']['scope']['job']) == job]
            used += len(direct)
            if 'native' in c and trace['status'] != 'timeDeferred':
                def operands(receipt):
                    q = receipt['request']
                    return (q['pool'], int(q['scope']['ordinal']), q['bundle'], receipt['derived'], receipt['calls'])
                require(sorted(operands(p['original']) for p in direct) == sorted(map(operands, c['native'])),
                        f'{label}: actual native operands differ from the independently issued sidecar')
            when = self.frame(name, at)['receivedAt']
            row = compare_attempt(trace, c['raw'], when, job, direct,
                                  enabled=self.enabled, expected=attempt if i == len(inputs) - 1 else 'ok',
                                  fault=fault if i == len(inputs) - 1 else None, failed_site=failed_site)
            if name in self.observations:
                prior = self.observations[name]
                require(row['jobs'] == prior['jobs'] and digest(row['native']) == digest(prior['native']),
                        f'{label}: retained shielded inventory')
            recovery_source(trace, c['raw'])
            deferred = trace['status'] == 'timeDeferred'
            if deferred:
                require(when + 7200 < int.from_bytes(c['raw'][100:104], 'little') and
                        not any(trace.get(k) for k in ('redpallas', 'shielded', 'recovery')) and
                        trace['earlySource'] == sha256(c['raw']).hexdigest(), 'future time entered a verifier or shifted candidate')
            require(('parallel' in trace) == (self.width is not None and not deferred), 'unexpected isolated scheduler invocation')
            if self.width is not None and not deferred:
                parallel = trace['parallel']
                require(parallel['session'] == self.session(r) and parallel['generation'] == job and
                        parallel['workers'] == self.width, 'isolated worker owner and width')
                row['parallel'] = {k: parallel[k] for k in ('generation', 'workers', 'startedNs', 'finishedNs')}
                shielded = [t for t in parallel['tasks'] if t['family'] == 'shielded']
                row['parallel']['shielded'] = [{k: t[k] for k in ('slot', 'occurrence', 'startNs', 'endNs', 'joinNs')}
                                                for t in shielded]
                if control['rendezvous']:
                    left, right = shielded
                    require(right['endNs'] < left['endNs'] and left['slot'] < right['slot'],
                            'later mismatching task did not physically finish before earlier canonical job')
            row.update(case=name, tip=c['tip'], generation=job, receivedAt=when)
            if name in ('mixed', 'action-repeated') and attempt not in ('stale',) and row['native']:
                self.context_checks(trace, row, name)
            if name == 'shielded-only':
                row['fullyShielded'] = fully_shielded(trace, row['native'])
            rows.append(row)
        require(used == len(native), f'{label}: unowned physical native jobs')
        if fault == 'replay-labels':
            donor, = [p for p in packets(Path(control['previous'])) if p['request']['pool'] == 'orchard' and
                      int(p['request']['scope']['ordinal']) == 2]
            changed, = [p for p in native if p['fault'] == fault]
            require(donor['request']['scope']['txid'] == changed['request']['scope']['txid'] and
                    donor['original']['calls'][1]['accepted'] is True and
                    donor['original']['calls'][1]['args'] == changed['delivered']['calls'][1]['args'],
                    'label replay did not use a genuinely valid same-transaction Orchard tuple')
        after_hash = digest(self.state(r))
        if install is None:
            require(after_hash == digest(self.state(before)) and r['height'] == before['height'] and
                    r['issued'] == before['issued'], f'{label}: changed published state without authorization')
        else:
            c = self.cases[install]
            require(r['height'] == c['height'] and self.tip(r) == c['tip'], f'{label}: wrong published source')
            if 'state' in c:
                require(after_hash == c['state'], f'{label}: returned state differs from unchanged publication')
            if c.get('history') is not None:
                head = self.state(r)['historical']['snapshot'][0]['state']
                require(head['history']['root'] == c['history'], f'{label}: independently derived history root')
            self.installed[label] = {'case': install, 'state': after_hash, 'tip': c['tip'], 'height': r['height']}
            if self.selection:
                require([entry[2] for entry in r['issued'][-len(inputs):]] == list(range(generation, generation + len(inputs))),
                        'selection issued receipts not bound to publication generation')
            elif inputs:
                require(r['issued'][:len(inputs)] == list(range(generation + len(inputs) - 1, generation - 1, -1)),
                        'acceptance issued receipts not bound to publication generation')
        self.reply = r
        self.steps[label] = {'action': cmd['op'], 'input': [self.cases[n]['tip'] for n in inputs],
                             'status': status, 'generation': self.generation(r), 'progress': r['progress'],
                             'request': digest(cmd), 'state': after_hash, 'tip': self.tip(), 'height': r['height'],
                             'attempts': rows, 'publication': install, 'issued': r['issued']}
        if self.selection:
            self.steps[label]['revision'] = r['owner'][2]
        return r

    @staticmethod
    def context_checks(trace, row, name):
        tx, = [r for r in trace['resolution']['rows'] if int(r['ordinal']) == 2]
        require({c['kind'] for c in tx['spent']} == {'legacy', 'pq'}, 'genuine resolved legacy and PQ spends')
        entries = [s for s in row['native'] if s['transaction'] == 2]
        for pool in ('orchard', 'ironwood'):
            sites = [s for s in entries if s['pool'] == pool]
            require(len(sites) >= 3 and all(s['version'] == 7 for s in sites) and
                    len({s['message'] for s in sites}) == len(sites), 'genuine multi-site V7 signing messages')
        if name == 'action-repeated':
            a, b = [s for s in entries if s['pool'] == 'orchard' and s['index'] in (0, 1)]
            require(a['signature'] == b['signature'] and a['job'] == b['job'] and
                    a['accepted'] is True and b['accepted'] is False, 'same payload did not exercise two distinct sites')
        row['resolvedKinds'] = sorted(c['kind'] for c in tx['spent'])

    def switch(self, label, cases, *, detach=0, status='ok', executed=None, at=None, **kwargs):
        attempts = cases if executed is None else executed
        progress = len(attempts) if status == 'ok' else len(attempts) - 1
        self.step(label, {'op': 'switch', 'detach': self.reply['issued'][:detach],
                          'blocks': [self.frame(name, at) for name in cases]}, attempts,
                  status=status, progress=progress, at=at, **kwargs)

    def receive(self, name, parent, *, at=None, retry=False):
        r = self.step(('duplicate-' if retry else 'receive-') + name,
                      {'op': 'receive', 'parent': 0 if parent is None else self.ranks[parent], 'notice': self.frame(name, at)},
                      status='duplicate' if retry else 'pending')
        if retry:
            require(self.ranks[name] == r['rank'], 'retry did not retain the same source occurrence')
        else:
            self.ranks[name] = r['rank']

    def check(self, label, name, *, status='checked', at=None, **kwargs):
        self.step(label, {'op': 'check', 'rank': self.ranks[name], 'block': self.frame(name, at), 'budget': 8},
                  (name,), status=status, at=at, **kwargs)

    def plan(self, label, winner):
        r = self.step(label, {'op': 'plan'}, status='checked')
        ticket = r['ticket']
        require(ticket['rank'] == self.ranks[winner] and ticket['owner'] == r['owner'], 'wrong fresh selection ticket')
        return ticket['owner']

    def publish(self, label, ticket, cases, *, status='published', **kwargs):
        self.step(label, {'op': 'publish', 'ticket': ticket, 'budget': 8}, cases, status=status,
                  progress=len(cases) if status == 'published' else 0, **kwargs)

    def negatives(self, enter, select=False):
        for name in FAILURES:
            c = self.cases[name]
            enter(name, name, status='rejected', attempt='rejected', failed_site=c['failure'])
        failed = self.cases['action-invalid']['failure']
        enter('native-true', 'action-invalid', status='blocked' if select else 'provider', attempt='provider',
              fault='false-to-true', failed_site=failed)
        enter('native-false', 'mixed', status='blocked' if select else 'provider', attempt='provider', fault='true-to-false')
        for fault in ('replay-labels', 'missing-binding', 'surplus-call', 'stale-reply'):
            status = 'stale' if fault == 'stale-reply' else 'provider'
            enter(fault, 'mixed', status='blocked' if select and status == 'provider' else status, attempt=status, fault=fault)
        enter('later-mismatch', 'action-invalid', status='rejected', attempt='rejected',
              fault='later-mismatch', failed_site=failed)

    def acceptance(self):
        self.switch('base', BASE, install='h602')
        for name in ('retained-older', 'retained-shielded', 'shielded-only'):
            if name not in self.cases:
                continue
            self.switch(name, (name,), install=name)
            self.step('rewind-' + name, {'op': 'switch', 'detach': self.reply['issued'][:1], 'blocks': []},
                      status='ok', advance=1, install='h602')
        if 'mixed' not in self.cases:
            return
        self.switch('future-time', ('mixed',), status='timeDeferred', attempt='timeDeferred', at=self.future_clock())
        if self.enabled:
            self.negatives(lambda label, name, **kw: self.switch(label, (name,), **kw))
        self.step('prepare-mixed', {'op': 'prepare', 'block': self.frame('mixed')}, status='ok')
        require(self.reply['announced'] is not None, 'staged source was not announced')
        if self.enabled:
            self.step('stale-command', {'op': 'resume', 'generation': self.generation(self.reply) - 1,
                                        'block': self.frame('mixed')}, status='stale')
        self.step('mixed', {'op': 'resume', 'block': self.frame('mixed')}, ('mixed',),
                  status='ok', progress=1, install='mixed')
        self.switch('continuation', ('successor',), install='successor')
        if self.enabled:
            self.switch('aborted-replacement', ('action-invalid', 'replacement-successor'), detach=2,
                        status='rejected', executed=('action-invalid',), attempt='rejected',
                        failed_site=self.cases['action-invalid']['failure'])
        self.switch('replacement', ('replacement', 'replacement-successor'), detach=2, install='replacement-successor')

    def selector(self):
        self.step('policy', {'op': 'policy', 'limits': {'anchor': 'research', 'retainedFrom': 599, 'maxUndo': None}}, status='checked')
        parent = None
        for name in BASE:
            self.receive(name, parent)
            self.check('check-' + name, name)
            parent = name
        self.publish('base', self.plan('plan-base', 'h602'), BASE, install='h602')
        if 'mixed' not in self.cases:
            for name in ('retained-older', 'retained-shielded'):
                self.receive(name, 'h602')
                self.check(name, name)
            ticket = self.plan('plan-retained', 'retained-older')
            self.publish('retained-older-publish', ticket, ('retained-older',), install='retained-older')
            return
        self.receive('mixed', 'h602', at=self.future_clock())
        self.check('future-time', 'mixed', status='timeDeferred', attempt='timeDeferred', at=self.future_clock())
        self.receive('shielded-only', 'h602')
        self.check('check-shielded-only', 'shielded-only')
        self.publish('shielded-only', self.plan('plan-shielded-only', 'shielded-only'),
                     ('shielded-only',), install='shielded-only')
        if self.enabled:
            for name in FAILURES:
                self.receive(name, 'h602')
            self.negatives(self.check, select=True)
        self.receive('mixed', 'h602', retry=True)
        self.check('check-mixed', 'mixed')
        if self.enabled:
            self.publish('blocked-publication', self.plan('plan-blocked', 'mixed'), ('mixed',),
                         status='blocked', attempt='provider', fault='true-to-false')
            # This intervention is a second actual revalidation with no state installation.
        ticket = self.plan('plan-mixed', 'mixed')
        self.publish('mixed', ticket, ('mixed',), install='mixed')
        self.publish('stale-ticket', ticket, (), status='stale')
        for name in ('retained-older', 'retained-shielded'):
            self.receive(name, 'h602')
            self.check(name, name)
        # Receive the competing continuation first; equal work is resolved by
        # arrival order once both competitors have been checked.
        self.receive('replacement', 'h602')
        self.receive('replacement-successor', 'replacement')
        self.receive('successor', 'mixed')
        self.check('check-successor', 'successor')
        self.publish('continuation', self.plan('plan-continuation', 'successor'), ('successor',), install='successor')
        self.check('check-replacement', 'replacement')
        self.check('check-replacement-successor', 'replacement-successor')
        self.publish('replacement', self.plan('plan-replacement', 'replacement-successor'),
                     ('replacement', 'replacement-successor'), install='replacement-successor')


def readback(lane, entry, mode):
    final = ('replacement' if 'mixed' in lane.cases else
             'retained-older-publish' if lane.selection else 'rewind-retained-shielded')
    return {'complete': final in lane.steps, 'entrypoint': entry, 'mode': mode,
            'steps': lane.steps, 'installed': lane.installed}


class RecordedSession:
    def __init__(self, requests, replies):
        self.requests = requests
        self.replies = captured(replies)

    def receive(self):
        report = next(self.replies, None)
        require(report is not None, 'missing saved worker report')
        return report.body

    def exchange(self, request):
        require(request == self.requests.readline(), 'saved request differs from the original candidate/owner')
        return self.receive()

    def finish(self):
        require(not self.requests.read(1) and next(self.replies, None) is None, 'surplus saved transport frames')


def native_identity(root):
    root = root / 'native'
    require(root.is_dir(), 'physical native ledger is absent')
    directories = list(root.iterdir())
    require(all(p.is_dir() and not p.is_symlink() for p in directories), 'native ledger: unexpected step member')
    files = {path.relative_to(root).as_posix(): file_info(path) for directory in directories
             for path in directory.iterdir() if path.name.startswith(('packet-', 'process-', 'stderr-'))}
    return {'sha256': digest(files), 'files': len(files), 'bytes': sum(f['bytes'] for f in files.values())}


def verify(path, cases, prior, fixtures, *, compiled=None):
    result = load(path / 'result.json')
    for key, name in (('request', 'requests.jsonl'), ('stdout', 'stdout.jsonl'),
                      ('stderr', 'stderr'), ('readback', 'readback.json'), ('identity', 'identity.json')):
        require(result[key] == file_info(path / name), f'{key}: saved frame identity')
    require(type(result['exit']) is int and result['exit'] == 0 and result['native'] == native_identity(path),
            'saved process exit or physical ledger identity')
    identity = load(path / 'identity.json')
    require(digest(identity['provider']) == digest(prior) and identity['fixtures'] == fixtures,
            'detached prerequisite identity')
    report = load(path / 'readback.json')
    entry, mode = report['entrypoint'], report['mode']
    require(entry in ('acceptance', 'selection') and mode in ('default', 'serial', '1', '4'), 'saved route identity')
    nu8_worker.validate(identity, entry, compiled)
    width = None if mode in ('serial', 'default') else int(mode)
    enabled = mode != 'default'
    require(identity['command'] == route_command(entry, enabled, width, prior), 'saved command')
    with (path / 'requests.jsonl').open('rb') as qs, (path / 'stdout.jsonl').open('rb') as rs:
        tape = RecordedSession(qs, rs)
        lane = Lane(tape, path, cases, prior['observations'], entry == 'selection', enabled, width, capture=False)
        (lane.selector if lane.selection else lane.acceptance)()
        tape.finish()
    require({p.name for p in (path / 'native').iterdir()} == lane.steps.keys(), 'native ledger: unexpected step')
    require(digest(readback(lane, entry, mode)) == digest(report), 'detached comparison differs from recorded readback')
    versions = {kind: sorted({s['version'] for step in lane.steps.values() for a in step['attempts'] for s in a[kind]})
                for kind in ('native', 'redpallas')}
    return {'status': 'passed', 'scope': 'detached readback only; programs were not executed or re-identified',
            'entrypoint': entry, 'mode': mode, 'inputReceipt': result['readback'], 'ledger': dict(lane.ledger),
            'versions': versions, 'worker': identity['worker'], 'buildRecordCompared': compiled is not None}


def route_command(entry, enabled, width, prior):
    options = ([] if width is None else ['--parallel', str(width)]) + (['--local-redpallas'] if enabled else [])
    args = ['@profile', '@initialize', '@advance', '@sha', '@blake', '@native', '@pq',
            prior['programs']['pq']['sha256'], prior['dependencies']['crates/bonsai-native/Cargo.lock']['sha256'],
            '@shielded-relay']
    return ['@' + entry, *options, '--legacy-h600', *args] + (['599'] if entry == 'selection' else [])


def run(args, prefix, providers, cases, prior, fixtures):
    out = args.out.resolve()
    out.mkdir()
    (out / 'native').mkdir()
    selection = args.entrypoint == 'selection'
    enabled = args.mode != 'default'
    width = None if args.mode in ('default', 'serial') else int(args.mode)
    exe = args.worker.resolve(strict=True)
    relay = out / 'shielded-relay'
    relay.write_text('#!/bin/sh\nexec ' + shlex.join([sys.executable, '-B', str(Path(__file__).with_name('nu8_route_proxy.py')),
                                                     str(providers['shielded']), str(out / 'control.json')]) + '\n')
    relay.chmod(0o700)
    logical = route_command(args.entrypoint, enabled, width, prior)
    bindings = prefix | providers | {args.entrypoint: exe, 'shielded-relay': relay}
    actual = [str(bindings[p[1:]]) if p.startswith('@') else p for p in logical]
    identity = {'command': logical, 'worker': program(exe), 'tools': build_identity(),
                'relaySource': file_info(Path(__file__).with_name('nu8_route_proxy.py')),
                'provider': prior, 'fixtures': fixtures}
    nu8_worker.validate(identity, args.entrypoint)
    save(out / 'identity.json', identity)
    with Session(actual, cwd=ROOT, timeout=args.timeout, step_timeout=args.step_timeout,
                 stdout_path=out / 'stdout.jsonl', stderr_path=out / 'stderr') as child:
        lane = Lane(child, out, cases, prior['observations'], selection, enabled, width)
        try:
            (lane.selector if selection else lane.acceptance)()
            child.finish()
        finally:
            save(out / 'readback.json', readback(lane, args.entrypoint, args.mode))
    save(out / 'result.json', dict(exit=0, stdout=file_info(out / 'stdout.jsonl'), stderr=file_info(out / 'stderr'),
                                  request=file_info(out / 'requests.jsonl'), readback=file_info(out / 'readback.json'),
                                  identity=file_info(out / 'identity.json'), native=native_identity(out)))


def matrix(paths, *, compiled=None):
    reports, identities = {}, {}
    for path in paths:
        result = load(path / 'result.json')
        require(type(result['exit']) is int and result['exit'] == 0 and result['readback'] == file_info(path / 'readback.json') and
                result['identity'] == file_info(path / 'identity.json'), 'session receipt identity')
        report = load(path / 'readback.json')
        require(report['complete'], 'incomplete live qualification lane')
        key = report['entrypoint'], report['mode']
        require(key not in reports, 'duplicate route lane')
        reports[key] = report
        identities[key] = load(path / 'identity.json')
        nu8_worker.validate(identities[key], key[0], compiled)
    require(set(reports) == {(e, m) for e in ('acceptance', 'selection') for m in ('default', 'serial', '1', '4')},
            'missing mandatory production route modes')
    reference = identities['acceptance', 'default']
    checkpoints = ('base', 'shielded-only', 'mixed', 'continuation', 'replacement')
    require(reference['fixtures']['cases']['shielded-only']['zeroTransparent'] is True, 'missing fully shielded fixture')
    baseline = {k: reports['acceptance', 'default']['installed'][k] for k in checkpoints}
    execution = {}
    for (entry, mode), r in reports.items():
        identity = identities[entry, mode]
        require(all(identity[k] == reference[k] for k in ('tools', 'provider', 'fixtures', 'relaySource')) and
                identity['worker'] == identities[entry, 'default']['worker'], 'mixed executable, local toolchain or input identities')
        require({k: r['installed'][k] for k in checkpoints} == baseline, f'{entry}/{mode}: published state differs')
        future, = r['steps']['future-time']['attempts']
        retried, = r['steps']['mixed']['attempts']
        require(future['tip'] == retried['tip'] and future['receivedAt'] < retried['receivedAt'] and
                future['generation'] < retried['generation'] and not future['native'] and not future['redpallas'],
                'future-time retry is not the same source with fresh ownership and later clock')
        if mode != 'default':
            proof, = r['steps']['proof-invalid']['attempts']
            require(proof['native'] == retried['native'] and proof['native'] and
                    all(s['accepted'] for s in proof['native']) and not proof['redpallas'],
                    'negative aggregate is not adjacent to the same valid individual signature inventory')
            serial = reports[entry, 'serial']
            require(r['steps'].keys() == serial['steps'].keys(), 'mode step inventory')
            for step, a in r['steps'].items():
                b = serial['steps'][step]
                fields = ('input', 'status', 'generation', 'progress', 'state', 'tip', 'height', 'publication')
                require(all(a[k] == b[k] for k in fields), f'{entry}/{mode}/{step}: controller observables differ')
                fields = ('case', 'native', 'redpallas', 'failure', 'stages', 'reason', 'generation', 'receivedAt')
                require([[x[k] for k in fields] for x in a['attempts']] ==
                        [[x[k] for k in fields] for x in b['attempts']], f'{entry}/{mode}/{step}: invoked decisions differ')
        attempts = [a for step in r['steps'].values() for a in step['attempts']]
        controls = {}
        for label, step in r['steps'].items():
            failures = [a['failure'] for a in step['attempts'] if a['failure']]
            if failures or step['status'] == 'timeDeferred':
                controls[label] = {'status': step['status'], 'firstFailure': failures[0] if failures else None,
                                   'publication': step['publication'], 'progress': step['progress'],
                                   'localCalls': sum(len(a['redpallas']) for a in step['attempts'])}
        effect = {}
        for implementation in ('native', 'redpallas'):
            calls = [call for a in attempts for call in a[implementation]]
            effect[implementation] = {'roles': dict(Counter(c['role'] for c in calls)),
                                      'messageBytes': dict(Counter(len(c['message']) // 2 for c in calls)),
                                      'true': sum(c['accepted'] for c in calls),
                                      'false': sum(not c['accepted'] for c in calls)}
        execution[f'{entry}-{mode}'] = {'attempts': len(attempts), 'controls': controls, **effect}
    return {'status': 'passed', 'lanes': [list(k) for k in sorted(reports)], 'published': baseline,
            'execution': execution}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation', required=True)
    for operation in ('prerequisites', 'run', 'verify'):
        p = sub.add_parser(operation)
        p.add_argument('--broader', type=Path)
        p.add_argument('--transition', type=Path, help='retained transition-queries/worker root')
        p.add_argument('--out', type=Path, required=True)
        p.add_argument('--fresh', type=Path, help='fresh fixture directory containing manifest.json')
        p.add_argument('--manifest-sha256', help='required when running fresh fixtures')
    sub.choices['prerequisites'].add_argument('--seal-inputs', type=Path, help='write the exact detached input slice')
    p = sub.choices['verify']
    p.add_argument('--session', type=Path, required=True)
    p.add_argument('--capsule', type=Path, help='verify without previous campaigns or provider binaries')
    p.add_argument('--capsule-sha256', help='trusted capsule identity, required with --capsule')
    p = sub.choices['run']
    p.add_argument('--entrypoint', choices=('acceptance', 'selection'), required=True)
    p.add_argument('--mode', choices=('default', 'serial', '1', '4'), required=True)
    p.add_argument('--worker', type=Path, required=True)
    p.add_argument('--timeout', type=float, default=900)
    p.add_argument('--step-timeout', type=float, default=120)
    p = sub.add_parser('compare')
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('runs', type=Path, nargs='+')
    for operation in ('verify', 'compare'):
        sub.choices[operation].add_argument('--compiled-identities', type=Path,
                                            help='selected unchanged-build record (mandatory in release readback)')
    args = parser.parse_args()
    compiled = None
    if getattr(args, 'compiled_identities', None):
        compiled = load(args.compiled_identities)
        require(isinstance(compiled, dict), 'compiled worker record')
    if args.operation == 'compare':
        save(args.out, matrix(args.runs, compiled=compiled))
    elif args.operation == 'verify' and args.capsule is not None:
        if not args.capsule_sha256 or args.broader or args.transition or args.fresh or args.manifest_sha256:
            parser.error('capsule verify requires its trusted SHA-256 and no external inputs')
        cases, prior, fixtures = capsule(args.capsule, args.capsule_sha256)
        save(args.out, verify(args.session, cases, prior, fixtures, compiled=compiled))
    else:
        if not args.broader or not args.transition:
            parser.error('provide --broader and --transition, or verify a pinned --capsule')
        prefix, providers, cases, prior = setup(args.broader, args.transition, verify_programs=args.operation != 'verify')
        fixtures = None
        if args.fresh is not None:
            if args.operation != 'prerequisites':
                require(args.manifest_sha256 is not None, 'pin the fresh manifest before qualification')
            cases, fixtures = new_cases(args.fresh, cases, args.manifest_sha256)
        if args.operation == 'prerequisites':
            save(args.out, {'retained': prior, 'fresh': fixtures})
            if args.seal_inputs is not None:
                write_capsule(args.seal_inputs, cases, prior, fixtures)
        elif args.operation == 'verify':
            save(args.out, verify(args.session, cases, prior, fixtures, compiled=compiled))
        else:
            run(args, prefix, providers, cases, prior, fixtures)


if __name__ == '__main__':
    main()
