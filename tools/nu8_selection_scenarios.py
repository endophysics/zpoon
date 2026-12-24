"""Original-buffer command scripts. No expected post-state is passed to the worker."""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path


LEGACY = 'Prefix-complete'
FUNDED = 'LivePrefix'
FORK = 'CrossFork'
LEGACY_SESSIONS = ('legacy', 'foreign', 'stop', 'frames')
FORK_SESSIONS = ('cross', 'cold', 'faults')
ROOTS = {**dict.fromkeys(LEGACY_SESSIONS, 599), 'funded': 599, 'idle': 599, **dict.fromkeys(FORK_SESSIONS, 505)}
FRAME_BYTES = 512  # includes the terminating LF
# Measured from the reviewed legacy originals, not from an actor reply.
LEGACY_ANCHORS = {
    0: '05a60a92d99d85997cce3b87616c089f6124d7342af37106edc76126334a2c38',
    598: '007318d9b31a8f9ef79c8124c84f9028d0339826af250c31ad3fe3e682c7742d',
    599: '00be9c2d900446c27cbc49d116363706bdde57a1ed4bdf99dcb4b7c0263799e1',
}
A, B, C = 'h600', 'h601', 'h602'
ALT, BAD = 'h600-competing', 'h601-bad-legacy-auth'
L0, L1, L2, L3 = ('live-h' + str(h) for h in range(600, 604))
X, Y = 'live-competing-h600', 'live-competing-h601'
FALSE = 'live-h602-bad-binding'
LEGACY_RAW = (A, B, C, ALT, BAD)
LIVE_RAW = (L0, L1, L2, L3, X, Y, FALSE)


def require(value, label):
    if not value:
        raise ValueError(label)


def wire(obj):
    return (json.dumps(obj, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def data(path):
    from v7_digest_json import load
    return load(path)


def raw(frame):
    return bytes.fromhex(frame.get('request', frame)['sourceHex'])


def header_hash(block):
    require(block[140:143] == b'\xfd\x40\x05' and len(block) > 1487, 'configured header framing')
    return sha256(sha256(block[:1487]).digest()).digest()[::-1].hex()


def word(block, offset):
    return int.from_bytes(block[offset:offset+4], 'little')


def block_frame(block, received=None):
    return {'sourceHex': block.hex(), 'receivedAt': word(block, 100) if received is None else received}


def historical(path, start, end):
    rows = {}
    with path.open('rb') as stream:
        for h, line in enumerate(stream, start):
            row = json.loads(line)
            require(row['generation'] == h-1 and row['op'] == 'advance', f'{path.name}: original order at {h}')
            [frame] = row['blocks']
            rows[h] = frame
    require(list(rows) == list(range(start, end+1)), 'historical source extent')
    return rows


def genesis(root, name, *, profile=None):
    legacy = name in LEGACY_SESSIONS
    folder = root / (LEGACY if legacy else FUNDED)
    profile = profile if profile is not None else (folder / 'profile.json' if name != 'stop' else folder / 'bounded.json')
    init = folder / ('bounded-init.jsonl' if name == 'stop' else 'initialize.jsonl')
    advance = folder / ('bounded-advance.jsonl' if name == 'stop' else
                        'through505.jsonl' if ROOTS[name] == 505 else 'advance.jsonl')
    return profile, init, advance


def originals(source, root, name):
    """Rebind candidates to frozen originals or the new miner's manifest."""
    fixtures = source / 'fixtures/nu8-acceptance'
    cases = {c['id']: c for c in data(fixtures / 'suffix.json')['cases']}
    funded = name not in LEGACY_SESSIONS
    if funded:
        cases = data(root / FUNDED / 'suffix.json')['cases']
    result = {}
    for key in (LIVE_RAW if funded else LEGACY_RAW):
        c = cases[key]
        block = (root / 'MixedFixtures' / (key + '.raw')).read_bytes()
        require(sha256(block).hexdigest() == c['sha256'] and header_hash(block) == c['headerHash'], key + ' raw')
        result[key] = block_frame(block, c['receivedAt'])
    if not funded:
        for key, offset, value in [('median', 100, 1), ('target', 104, 0x01010000)]:
            block = bytearray(raw(result[A]))
            block[offset:offset+4] = value.to_bytes(4, 'little')
            result[key] = block_frame(block, result[A]['receivedAt'])
    if name in FORK_SESSIONS:
        light = historical(root / FUNDED / 'advance.jsonl', 1, 599)
        heavy = historical(root / FORK / 'advance.jsonl', 506, 599)
        for h in range(506, 600):
            result[f'light{h}'] = light[h]
            result[f'heavy{h}'] = heavy[h]
        result['heavy600'] = block_frame((root / FORK / 'h600.raw').read_bytes())
    return result


@dataclass(frozen=True)
class Step:
    label: str
    request: dict
    status: str
    name: str = ''
    reason: str = ''
    progress: int = 0


class Script:
    """Named steps pin the mandatory roster independently of any saved output."""
    def __init__(self, blocks):
        self.blocks = blocks
        self.ranks = {'root': 0}
        self.parents = {}
        self.steps = []

    def add(self, label, op, status='checked', *, name='', reason='', progress=0, full=False, **fields):
        self.steps.append(Step(label, {'op': op, 'observe': full, **fields}, status, name, reason, progress))

    def policy(self, label='research', *, anchor='research', retained=0, undo=None):
        self.add(label, 'policy', limits={'anchor': anchor, 'retainedFrom': retained, 'maxUndo': undo})

    def receive(self, name, parent='root', *, at=None, again=False):
        frame = self.blocks[name]
        if not again:
            require(name not in self.ranks, 'duplicate step name')
            self.ranks[name] = len(self.ranks)
            self.parents[name] = parent
        else:
            require(self.parents[name] == parent, 'duplicate changes parent')
        self.add(('duplicate-' if again else 'receive-') + name, 'receive', 'duplicate' if again else 'pending',
                 name=name, parent=self.ranks[parent], notice=block_frame(raw(frame), frame['receivedAt'] if at is None else at))

    def check(self, name, status='checked', *, at=None, budget=1, reason='', alternate=None, label=None, full=False):
        frame = self.blocks[alternate or name]
        if at is not None:
            frame = dict(frame, receivedAt=at)
        self.add(label or status + '-' + name, 'check', status, name=name, reason=reason, full=full,
                 rank=self.ranks[name], block=frame, budget=budget)

    def admit(self, name, parent='root'):
        self.receive(name, parent)
        self.check(name)

    def inspect(self, name):
        self.add('inspect-' + name, 'inspect', name=name, rank=self.ranks[name])

    def plan(self, label, status='checked'):
        self.add(label, 'plan', status, full=True)

    def publish(self, label, name, progress, *, budget=1024, status='published', reason='', ticket='saved'):
        self.add(label, 'publish', status, name=name, progress=progress, budget=budget, ticket=ticket,
                 full=True, reason=reason)

    def detach(self, label, name='root', status='checked'):
        self.add(label, 'detach', status, full=True, name=name, rank=self.ranks[name])

    def capacity(self, label, edges):
        self.add(label, 'capacity', full=True, edges=edges)

    def frames(self):
        self.policy()
        self.plan('before-bad-frames')
        for label in ('over-limit', 'invalid-utf8', 'noncanonical', 'bad-json'):
            self.add(label, 'frame', 'blocked')
        self.add('at-limit', 'frame', 'announced')
        self.publish('after-bad-frames', 'root', 0)
        self.policy('fragmented-utf8', anchor={'height': 0, 'block': 'é'})
        self.plan('utf8-policy-took-effect', 'empty')
        self.policy('healthy-command')
        self.plan('before-eof')
        self.add('truncated', 'frame', 'blocked')

    def legacy(self):
        self.plan('no-trust', 'missingAnchor')
        for height, block in LEGACY_ANCHORS.items():
            self.policy('settled-' + str(height), anchor={'height': height, 'block': block})
            self.plan('certified-anchor-' + str(height))
        self.policy('wrong-root', anchor={'height': 599, 'block': LEGACY_ANCHORS[598]})
        self.plan('outside-certified-prefix', 'empty')
        self.policy()
        self.add('high-advertisement', 'announce', 'announced', advertised=2**300)
        self.add('unknown-ordinal', 'receive', 'unknownParent', parent=700, notice=self.blocks[A])
        future = word(raw(self.blocks[A]), 100) - 7201
        self.receive(A, at=future)
        self.receive(B, A)
        self.check(B, 'pending')
        self.check(A, 'timeDeferred', at=future, reason='local-future')
        self.admit(ALT)
        self.inspect(ALT)
        self.plan('only-completed')
        self.receive(A, at=future+5, again=True)
        self.check(A, 'stale', at=future-1)
        self.check(A, 'stale', alternate=ALT, label='foreign-bytes')
        self.check(A)
        self.inspect(A)
        self.publish('completion-invalidates', ALT, 0, status='stale')
        self.check(A, 'duplicate', label='repeat-completion')
        self.capacity('no-replay', 0)
        self.plan('tie-first-reception')
        self.publish('extension-over-capacity', A, 0, status='blocked', reason='capacity')
        self.capacity('one-edge', 1)
        self.publish('install-activation', A, 1, budget=1025)
        self.capacity('legacy-default', 1024)
        self.plan('before-arrival')
        self.receive('target')
        self.publish('arrival-invalidates', A, 0, status='stale')
        self.check('target', 'rejected', reason='header context')
        self.receive('median')
        self.check('median', 'rejected', reason='header context')
        self.receive(BAD, A)
        self.check(BAD, 'rejected', reason='legacyScript')
        self.check(B, 'blocked', budget=0)
        self.plan('refused-not-contenders')
        self.policy('change-while-planned', undo=1)
        self.publish('policy-invalidates', A, 0, status='stale')
        self.policy('anchored-on-rival', anchor={'height': 600, 'block': header_hash(raw(self.blocks[ALT]))})
        self.plan('incumbent-excluded', 'activeExcluded')
        self.policy('restrict-undo', undo=0)
        self.detach('horizon-refusal', status='horizon')
        self.policy('restrict-cut', retained=600)
        self.detach('pruned-refusal', status='pruned')
        self.policy('allow-research')
        self.check(B)
        self.inspect(B)
        self.admit(C, B)
        self.inspect(C)
        self.plan('before-offline-detach')
        self.detach('back-to-historical')
        self.publish('offline-invalidates', C, 0, status='stale')
        self.plan('heavier-retained')
        self.publish('modern-prefix-fails', C, 2, budget=2, status='blocked')
        self.plan('retry-after-retirement')
        self.publish('healthy-rebuild', C, 3)
        self.plan('record-aba')
        self.detach('aba-away', A)
        self.plan('aba-return')
        self.publish('aba-reissued', C, 2)
        self.publish('aba-retired', C, 0, status='stale', ticket='record-aba')
        self.add('seed-audit', 'audit', full=True, checkpoint=479)
        self.plan('after-audit')
        self.receive(C, B, again=True)
        self.publish('noop-retires', C, 0)
        self.plan('incumbent-after-noop')
        self.publish('pre-noop-ticket-retired', C, 0, status='stale', ticket='after-audit')
        self.publish('current-ticket-live', C, 0)

    def foreign(self):
        self.policy()
        self.admit(A)
        self.plan('original-job')
        self.publish('matching-old-receipt', A, 0, status='stale', reason='equihash request')
        self.plan('new-job')
        self.publish('retired-foreign-plan', A, 0, status='stale', ticket='original-job')
        self.publish('fresh-receipt', A, 1)

    def stop(self):
        self.policy()
        self.admit(A)
        self.receive(B, A)
        self.add('beyond-capability', 'announce', 'announced', advertised=2**300)
        self.check(B, 'unsupported')
        self.plan('exclusive-stop')
        self.publish('last-supported', A, 1)
        self.check(B, 'unsupported', label='same-capability-after-publish', full=True)
        self.plan('still-last-supported')

    def idle(self):
        self.policy()
        self.admit(L0)
        self.inspect(L0)
        self.admit(L1, L0)
        self.inspect(L1)
        self.plan('funded-pq')
        self.publish('idle-parent', L1, 2)
        self.admit(L2, L1)
        self.inspect(L2)
        self.plan('idle-ready')
        self.publish('idle-refusal', L2, 0, status='blocked', reason='idle')
        self.plan('idle-retry')
        self.publish('idle-stale-owner', L2, 0, status='stale', ticket='idle-ready')
        self.publish('idle-healthy', L2, 1)
        self.publish('idle-aba', L2, 0, status='stale', ticket='idle-ready')

    def funded(self):
        self.policy()
        self.admit(X)
        self.inspect(X)
        self.receive(Y, X)
        self.admit(L0)
        self.inspect(L0)
        self.admit(L1, L0)
        self.inspect(L1)
        self.check(Y)
        self.inspect(Y)
        self.plan('funded-tie')
        self.publish('funded-rival', Y, 2)
        self.receive(FALSE, L1)
        self.check(FALSE, 'rejected', reason='shielded authorization')
        self.admit(L2, L1)
        self.inspect(L2)
        self.plan('funded-rerank')
        self.publish('funded-abort', L2, 2, budget=2, status='blocked')
        self.detach('funded-rival-across-activation')
        self.plan('funded-retry')
        self.publish('funded-shielded', L2, 3)
        self.admit(L3, L2)
        self.inspect(L3)
        self.plan('funded-continuation')
        self.publish('funded-extend', L3, 1)
        self.detach('funded-undo')
        self.plan('funded-reapply')
        self.publish('funded-restored', L3, 4)

    def history(self, branch):
        for h in range(506, 600):
            case = branch + str(h)
            parent = 'root' if h == 506 else branch + str(h-1)
            if branch == 'light' and h == 506:
                clock = word(raw(self.blocks[case]), 100) - 7201
                self.receive(case, parent, at=clock)
                self.check(case, 'timeDeferred', at=clock, reason='local-future')
                self.check(case)
            else:
                self.admit(case, parent)
        self.inspect(branch + '599')

    def cold(self):
        self.policy()
        self.history('heavy')
        self.admit('heavy600', 'heavy599')
        self.inspect('heavy600')
        self.plan('only-alternative')
        self.publish('cold-heavy', 'heavy600', 95)

    def cross(self):
        settled = {'height': 505, 'block': raw(self.blocks['heavy506'])[4:36][::-1].hex()}
        self.policy('cross-settled', anchor=settled)
        self.history('light')
        self.admit(L0, 'light599')
        self.inspect(L0)
        self.admit(L1, L0)
        self.inspect(L1)
        self.plan('longer-only')
        self.publish('lighter-longer', L1, 96)
        self.admit(L2, L1)
        self.inspect(L2)
        self.plan('cold-funded-continuation')
        self.publish('cold-funded-shielded', L2, 1)
        self.detach('restore-lighter-incumbent', L1)
        self.history('heavy')
        self.admit('heavy600', 'heavy599')
        self.inspect('heavy600')
        self.policy('horizon-95', undo=95)
        self.plan('shorter-too-deep')
        self.policy('cut-pruned', retained=506)
        self.plan('shorter-pruned')
        self.policy('exact-cut-and-depth', anchor=settled, retained=505, undo=96)
        self.capacity('short-by-one', 94)
        self.plan('heaviest-shorter')
        self.publish('cross-over-capacity', 'heavy600', 0, status='blocked', reason='capacity')
        self.capacity('exact-cross-cost', 95)
        self.publish('old-prefix-refusal', 'heavy600', 2, budget=2, status='blocked')
        self.plan('at-activation')
        self.publish('activation-refusal', 'heavy600', 94, budget=94, status='blocked')
        self.plan('retry-entire-history')
        self.publish('cross-activation', 'heavy600', 95)
        self.detach('detach-heavy-to-cut')
        self.plan('post-detach-alternative')
        self.publish('reapplied-heavy', 'heavy600', 95)
        self.add('selected-spine', 'audit', full=True, checkpoint=479)

    def faults(self):
        self.policy()
        self.history('light')
        for child, parent in ((L0, 'light599'), (L1, L0), (L2, L1)):
            self.admit(child, parent)
            self.inspect(child)
        for label, count, reason, recovery in (
                ('historical', 1, 'timeout', 97), ('activation', 94, 'association', 97),
                ('modern', 2, 'refusal', 3)):
            if label != 'historical':
                self.detach(label + '-parent', 'root' if label == 'activation' else 'light599')
            self.plan(label + '-ready')
            self.publish(label + '-entered', L2, count, status='blocked', reason=reason)
            self.plan(label + '-retry')
            self.publish(label + '-stale-owner', L2, 0, status='stale', ticket=label + '-ready')
            self.publish(label + '-healthy', L2, recovery)
            self.publish(label + '-aba', L2, 0, status='stale', ticket=label + '-ready')


def scenario(blocks, name):
    require(name in ROOTS, 'unknown session')
    script = Script(blocks)
    getattr(script, name)()
    require(len({s.label for s in script.steps}) == len(script.steps), name + ' event identities')
    return script
