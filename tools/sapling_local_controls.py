#!/usr/bin/env python3
"""Run the selected original-byte Sapling branch controls against pedersen_branch.

The residual receipt provider is a bounded replay, not a fresh native verdict.
The actor prepares original bytes, computes Sapling authorization and publishes
(or retains) actual branch state. Private witnesses below are fixture inputs
for an independent opening/path/accounting check; the actor never sees them.
"""

import argparse
import sys
from collections import Counter
from copy import deepcopy
from hashlib import file_digest, sha256
from itertools import chain
import json
import os
from pathlib import Path
import shutil
import subprocess
from threading import Timer

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from branch_sessions import iter_reports, iter_rows
from historical_reports import HistoricalReader, checked_attempts
from report_transport import wire_equal
from sapling_lifecycle_witness import (
    add, compress, enc, fixture_draws, fixture_key, incoming, le, nfp,
    output_equations, path_for, point, raw_node, require, scale, value_commit, walk,
    _find_group_hash,
)
from sapling_provenance_reference import source_events
from sapling_reference import read_block as modern_plans
from sapling_tree_reference import PerfectTree
from utxo_provenance_reference import read_original
from v4_sapling_reference import plans as v4_plans
from v6_reference import _block
from zip229_reference import authorization_tree, parse as parse_v6


SAPLING = 6
SIBLING = 'select-genuine-v6-sibling'
ATTEMPTS = '04-history/packet/v4/checked/attempts.jsonl'
FILES = {
    ATTEMPTS: '104dc7f6c0eaa7fbf5f146a60a44b4830dc5f85da1ab0706683889624628ac25',
    '02-route/packet/fixtures/initialize.jsonl': '4b4dde17b7cbfa9ecebd0419f57f897851b9c6fafccd331453ab51e27f20814f',
    '02-route/packet/fixtures/h425.accepted.json': 'd38a5fe8b6cdcda9548117c72fa204a250018eee8bc9c96ac0e24a63daee4498',
    '02-route/packet/fixtures/h429.accepted.json': '181a56fcf76b88fb6b24158c196bc1a270bcd66a8428d1bc1bc23c992247b441',
    '02-route/packet/fixtures/h432.accepted.json': '0c84270398e4317b17b221d0cc99ec8a82320e130bcc6c5613a1f3023c3418ed',
}
OBSERVE = frozenset((104, 105, 106, 107, 108, 412, 424, 425, 428, 429, 430, 431, 432))


def wire(value):
    return json.dumps(value, separators=(',', ':'), sort_keys=True) + '\n'


def records(path):
    with path.open() as stream:
        yield from map(json.loads, stream)


def digest(path):
    with path.open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def equal(actual, expected, label):
    require(wire_equal(actual, expected), label)


def rows(frame):
    return frame['finalize']['receipts']


def job_list(frame):
    return [r['job'] for r in rows(frame)]


def raw(frame):
    req = frame['request']
    data = bytes.fromhex(req['sourceHex'])
    equal([req['start'], req['limit'], req['parentHistoryRoot']], [0, len(data), None], 'exact original framing')
    return data


def native_sapling(frame):
    return [r for r in rows(frame) if r['job']['kind'] == SAPLING]


def batch(frame, index):
    receipt, = [r for r in native_sapling(frame) if r['job']['txIndex'] == index]
    return receipt.get('saplingV4Authorization', receipt.get('saplingAuthorization'))


def residual(frame, requests):
    # This provider cannot answer a Sapling job. Selection is by complete job
    # identity in order, never by a matching count or just a receipt's kind.
    require(all(j['kind'] != SAPLING for j in requests), 'Sapling batch provider disabled')
    available = [r for r in rows(frame) if r['job']['kind'] != SAPLING]
    equal(requests, [r['job'] for r in available], 'residual replay request inventory')
    return {**frame, 'finalize': {**frame['finalize'], 'receipts': available}}


class Source:
    def __init__(self, height, frame, parent):
        data = raw(frame)
        n = parent.count if parent else 0
        self.spends, self.outputs, delta, _, span = source_events(data, height, n)
        self.sha = sha256(data).hexdigest()
        self.tip = sha256(sha256(data[slice(*span)]).digest()).digest()[::-1].hex()
        self.height = height
        self.parent = parent
        self.count = n + len(self.outputs)
        self.balance = (parent.balance if parent else 0) + delta
        self.nullifiers = (parent.nullifiers if parent else frozenset()) | {s['nullifier'] for s in self.spends}
        require(len(self.nullifiers) == (len(parent.nullifiers) if parent else 0) + len(self.spends), 'duplicate Sapling nullifier in fixture lineage')
        if parent:
            equal(data[4:36][::-1].hex(), parent.tip, 'source parent header')
            for field, expected in [('height', height), ('blockHash', self.tip), ('rawSha256', self.sha), ('parentHash', parent.tip)]:
                require(all(j[field] == expected for j in job_list(frame)), f'original receipt job {field}')
        self.frame = frame

    def leaves(self):
        path = []
        current = self
        while current is not None:
            path.append(current.outputs)
            current = current.parent
        return [o for block in reversed(path) for o in block]

    def observe(self, snapshot):
        state = snapshot['snapshot'][0]['state']
        tree = PerfectTree([le(bytes.fromhex(o['cmu'])) for o in self.leaves()], compress).observe()
        equal([state[k] for k in ('saplingLeafCount', 'saplingRoot', 'saplingFrontier', 'saplingValueBalance')],
              [tree.count, tree.root, tree.frontier, self.balance], f'H{self.height} original-source tree and balance')
        equal(snapshot['maps']['saplingNullifiers'], [[key, key] for key in sorted(self.nullifiers)],
              f'H{self.height} exact Sapling nullifier insertion')
        return tree


def load(evidence):
    for name, expected in FILES.items():
        equal(digest(evidence / name), expected, 'changed selected input: ' + name)
    frames = {f['request']['id']: f for f in records(evidence / ATTEMPTS)}
    folder = evidence / '02-route/packet/fixtures'
    init, = records(folder / 'initialize.jsonl')
    for height in (425, 432):
        frame = json.loads((folder / f'h{height}.accepted.json').read_text())['retainedAttempt']
        equal(raw(frame).hex(), raw(frames[f'h{height}']).hex(), f'selected H{height} bytes')
        equal(rows(frame), rows(frames[f'h{height}']), f'selected H{height} receipts')
    other = json.loads((folder / 'h429.accepted.json').read_text())
    genesis = init['consensus']['genesis']
    data = genesis['rawHex']
    primary = [Source(0, {'request': {'sourceHex': data, 'start': 0, 'limit': len(data) // 2, 'parentHistoryRoot': None}}, None)]
    equal([primary[0].tip, primary[0].sha], [genesis['blockHash'], genesis['rawSha256']], 'original genesis')
    for h in range(1, 433):
        f = frames[f'h{h}']
        require(all(r['ok'] is True for r in rows(f)), f'H{h} capture is not healthy')
        primary.append(Source(h, f, primary[-1]))
    alt = Source(429, other['retainedAttempt'], primary[428])
    equal(other['acceptance']['parent'], dict(height=428, blockHash=alt.parent.tip, rawSha256=alt.parent.sha),
          'pinned sibling parent')
    equal(other['acceptance']['selected'], dict(height=429, blockHash=alt.tip, rawSha256=alt.sha), 'pinned sibling selection')
    bad = Source(431, frames['zero-balance-binding'], primary[430])
    require(alt.tip != primary[429].tip and bad.tip != primary[431].tip, 'distinct fork bytes')
    refused, = native_sapling(bad.frame)
    equal([refused['job']['txIndex'], refused['ok'], refused['saplingFailure']], [1, False, 'batch'], 'captured Binding negative')
    plans = [v4_plans(raw(s.frame), init['profileSha256'], init['consensus'], 431) for s in (primary[431], bad)]
    (good,), (invalid,) = plans
    equal([invalid.job['txIndex'], invalid.observation['balance'], invalid.message],
          [1, 0, good.message], 'Binding negative original ZIP243 and zero balance')
    signatures = [p.observation['bindingSignature'] for p in (good, invalid)]
    require(signatures[0] != signatures[1], 'Binding negative changed no signature')
    equal({k: v for k, v in invalid.observation.items() if k != 'bindingSignature'},
          {k: v for k, v in good.observation.items() if k != 'bindingSignature'}, 'Binding-only bundle change')
    require(len({s['anchor'] for s in good.observation['spends']}) == 2, 'missing distinct V4 Spend anchors')
    return init, primary, alt, bad


def effects(source, transaction):
    data = raw(source.frame)
    return [(o, data[o['span'][0]:o['span'][0] + 756]) for o in source.outputs if o['transaction'] == transaction]


def fixture_path(creator, creator_tx, seed, spender, spend_tx, cut, expected):
    # Published deterministic fixture inputs, not extracted witnesses. Both
    # the creator cut and the spend's actual parent are used independently.
    ak, nsk, nk, ivk = fixture_key(bytes([seed]) * 32)
    (note, opening), = [(o, v) for o, data in effects(creator, creator_tx) if (v := incoming(data, ivk)) is not None]
    value, position = opening['value'], note['position']
    equal([note['output'], position, value], expected, 'nonzero original creator occurrence')
    gd, pkd = point(bytes.fromhex(opening['gd'])), bytes.fromhex(opening['pkd'])
    equal(enc(scale(gd, ivk)).hex(), pkd.hex(), 'same note address')
    parent = spender.parent
    equal(parent.leaves()[position], note, 'retained branch creator at exact position')
    leaves = tuple(le(bytes.fromhex(o['cmu'])) for o in cut.leaves())
    anchor, siblings = path_for(leaves, position)
    cm = point(bytes.fromhex(opening['cm']))
    equal(cm[0], leaves[position], 'original creator commitment')
    walked, _ = walk(cm[0], position, siblings)
    equal(walked, anchor, 'original retained path')
    _, nf = nfp(cm, position, nk)
    nf_display = nf[::-1].hex()
    require(nf_display not in parent.nullifiers and nf_display in spender.nullifiers, 'fresh nullifier effect')
    occurrence, = [s for s in spender.spends if s['transaction'] == spend_tx and s['nullifier'] == nf_display]
    equal(occurrence['anchor'], raw_node(anchor)[::-1].hex(), 'Spend belongs to this branch and source occurrence')
    auth = batch(spender.frame, spend_tx)
    spend = auth['spends'][occurrence['spend']]
    equal([spend.get('anchor', auth.get('anchor')), spend['nullifier']],
          [raw_node(anchor).hex(), nf.hex()], 'selected public inputs')
    return dict(creator=note, creatorTip=creator.tip, opening=opening, spend=occurrence, parent=parent.tip,
                fork=spender.tip, cut=cut.height, anchor=raw_node(anchor).hex(), siblings=siblings,
                ak=enc(ak).hex(), nsk=nsk, nk=enc(nk).hex(), ivk=ivk)


def fixture_witnesses(primary, alt):
    original = fixture_path(primary[425], 1, 0xea, alt, 1, primary[428], [1, 119, 50_000])
    creator = primary[425]
    opening = original['opening']
    gd, pkd = point(bytes.fromhex(opening['gd'])), bytes.fromhex(opening['pkd'])
    created = output_equations([b for _, b in effects(creator, 1)], fixture_draws(0xea, (gd, pkd))[2], 1, 50_000)
    equal({k: created[1][k] for k in ('rseed', 'cm', 'rcm', 'esk')},
          {k: opening[k] for k in ('rseed', 'cm', 'rcm', 'esk')}, 'same creator opening')
    original['createdOutputs'] = created
    leaves = tuple(le(bytes.fromhex(o['cmu'])) for o in creator.leaves())
    old_anchor, _ = path_for(leaves, original['creator']['position'])
    require(raw_node(old_anchor).hex() != original['anchor'], 'parent path did not distinguish the Sapling cuts')

    # V4's original two Spend inputs use different earlier roots. Keep each
    # output occurrence and path tied to its own creator and insertion.
    first = fixture_path(primary[429], 0, 0xa2, primary[431], 1, primary[429], [1, 123, 60_000])
    second = fixture_path(primary[430], 0, 0xa4, primary[431], 1, primary[430], [0, 125, 80_000])
    equal([first['spend']['spend'], second['spend']['spend']], [0, 1], 'V4 ordered distinct anchors')
    payment = fixture_path(primary[429], 0, 0xa1, primary[432], 1, primary[429], [2, 124, 50_000])
    further = fixture_path(primary[429], 0, 0xa3, primary[432], 2, primary[429], [0, 122, 70_000])
    for source, witness, seed in [(alt, original, 0xf5), (primary[432], payment, 0xc1)]:
        slot = witness['spend']['transaction']
        auth = batch(source.frame, slot)
        spend, = auth['spends']
        value = witness['opening']['value']
        rcv, alpha, draws = fixture_draws(seed)
        if seed == 0xc1:
            # H432 V5's captured fixture uses the opposite ordering of the
            # two dummy addresses, with the same per-slot randomness draws.
            draws = [(*recipient[:2], *d[2:]) for recipient, d in zip(reversed(draws), draws, strict=True)]
        equal(value_commit(value, rcv).hex(), spend['cv'], 'same Spend opening')
        ak = point(bytes.fromhex(witness['ak']))
        equal(enc(add(ak, scale(_find_group_hash(b'', b'Zcash_G_'), alpha))).hex(), spend['rk'],
              'randomized key of same Spend')
        outputs = output_equations([b for _, b in effects(source, slot)], draws)
        equal(auth['balance'], value - sum(o['value'] for o in outputs), 'same occurrence hidden values and signed balance')
        witness.update(rcv=rcv, alpha=alpha, outputs=outputs, transactionNet=auth['balance'])
    equal(alt.parent.balance - alt.balance, original['transactionNet'], 'installed V6 sibling debit')
    equal(primary[431].balance - primary[432].balance, payment['transactionNet'] + batch(primary[432].frame, 2)['balance'],
          'installed combined V5/V6 debit')
    return dict(v6Sibling=original, v4Paths=[first, second], v5Payment=payment, v6Path=further,
                balances={s.tip: s.balance for s in (alt.parent, alt, primary[431], primary[432])})


def substituted_proof(source):
    """Reuse the second Output's exact proof in the first V6 Output slot.

    V6 separates the unchanged TXID from the changed authorization. These
    are supplied residual test inputs, not fresh SDK receipts for this block.
    No check other than local authorization is claimed for the altered block.
    """
    frame = residual(source.frame, [j for j in job_list(source.frame) if j['kind'] != SAPLING])
    altered = deepcopy(frame)
    data = raw(frame)
    block, stop = _block(data, 0, len(data))
    equal(stop, len(data), 'exact V6 proof control block')
    first, second = [o['proof'] for o in block['transactions'][1]['v6']['sapling']['outputs']]
    start, end = first['location']
    require(end - start == 192 and first['wireHex'] != second['wireHex'], 'distinct genuine Output proofs')
    changed = data[:start] + bytes.fromhex(second['wireHex']) + data[end:]
    old, new = read_original(data), read_original(changed)
    equal([new.block_hash, [t.txid for t in new.transactions]],
          [old.block_hash, [t.txid for t in old.transactions]], 'copied proof leaves original header and TXIDs intact')
    bounds = old.transactions[1].interval
    require(authorization_tree(parse_v6(changed, *bounds))['digest'] != authorization_tree(parse_v6(data, *bounds))['digest'],
            'copied proof does not alter authorization')
    altered['request']['sourceHex'] = changed.hex()
    for r in rows(altered):
        r['job']['rawSha256'] = new.raw_sha256
    return altered


def foreign_recovery(source):
    frame = deepcopy(residual(source.frame, [j for j in job_list(source.frame) if j['kind'] != SAPLING]))
    receipt, = [r for r in rows(frame) if r['job']['kind'] == 10]
    trace, = receipt['saplingRecovery']
    equal(trace['rawSha256'], source.sha, 'bound recovery trace authority')
    trace['rawSha256'] = source.parent.sha
    return frame


class Schedule:
    def __init__(self, init, genesis):
        self.init = init
        self.generation = 0
        self.head = None
        self.active = genesis
        self.commands = []
        self.expected = []
        self.accepted = {}
        self.headers = {}

    def do(self, label, active, candidates=(), *, undo=None, code='ok', progress=None, observe=True,
           frame_override=None, operation=None, same_as=None):
        gen = self.generation
        if progress is None:
            progress = len(candidates) if code == 'ok' else 0
        frames = [residual(s.frame, [j for j in job_list(s.frame) if j['kind'] != SAPLING]) for s in candidates]
        if frame_override is not None:
            frames[-1] = frame_override
        cmd = dict(op=operation or ('switch' if undo is not None else 'advance'), generation=gen, observe=observe, blocks=frames)
        if undo is not None:
            cmd['undo'] = undo
        if operation == 'resume':
            cmd['completion'] = dict(owner=gen, response=cmd['blocks'].pop())
        prepared = frames[0] if operation == 'prepare' else None
        if prepared:
            cmd['blocks'] = [{**prepared, 'finalize': {**prepared['finalize'], 'receipts': []}}]
        if prepared is None:
            for i, source in enumerate(candidates[:progress], gen + 1):
                self.accepted[i] = source
            self.generation += progress + (code != 'ok')
            if code == 'ok':
                self.head = self.generation
        else:
            progress = 0
        if code != 'ok' or prepared:
            require(active is self.active, label + ': expected active lineage unchanged')
        self.active = active
        expected = dict(status='ok' if code == 'ok' else 'refused', code=code, progress=progress,
                        generation=self.generation, height=active.height, tip=active.tip, head=self.head,
                        pending=gen if prepared else None, jobs=job_list(prepared) if prepared else None)
        self.commands.append(cmd)
        self.expected.append((label, expected, active if observe else None, same_as))
        if code == 'ok':
            self.headers[active.height] = self.head


    def select_child(self, child):
        """Select the last edge again under a fresh ticket, not a stored state."""
        base = self.active
        gen = self.generation
        frame = residual(child.frame, [j for j in job_list(child.frame) if j['kind'] != SAPLING])
        revision = 0

        def send(op, status, expected_rank, *, issue=0, revise=0, progress=0, **fields):
            nonlocal revision
            self.commands.append(dict(op='work' + op, generation=self.generation, revision=revision,
                                      observe=True, **fields))
            self.generation += issue
            revision += revise
            active = child if progress else base
            result = dict(status=status, rank=expected_rank, generation=self.generation, revision=revision,
                          height=active.height, tip=active.tip, progress=progress)
            self.expected.append((f'{op}-{status}-{self.generation}', result, active, f'healthy-h{active.height}'))

        send('Open', 'checked', 0, profile=self.init['profileId'], digest=self.init['profileSha256'],
             genesis=self.init['block']['hash'], policy=dict(anchor='research', retainedFrom=0, maxUndo=None))
        send('Receive', 'pending', 1, revise=1, parent=0, sourceHex=frame['request']['sourceHex'],
             receivedAt=frame['receivedAt'])
        send('Check', 'checked', 1, revise=1, issue=1, rank=1, budget=1, block=frame)
        self.accepted[gen + 1] = child
        send('Plan', 'checked', 1)
        send('Publish', 'stale', None, owner=[gen, revision], budget=1)
        send('Publish', 'blocked', 1, owner=[self.generation, revision], budget=0, issue=1)
        send('Plan', 'checked', 1)
        send('Publish', 'published', 1, owner=[self.generation, revision], budget=1, issue=1, progress=1)
        self.accepted[self.generation] = child


def schedule(init, primary, alt, bad):
    s = Schedule(init, primary[0])
    for source in primary[1:431]:
        if source.height == 108:
            s.do('foreign-recovery-context', source.parent, [source], frame_override=foreign_recovery(source),
                 code='sapling-recovery-provider', same_as='h107')
        s.do(f'h{source.height}', source, [source], observe=source.height in OBSERVE)
    h430, h431, h432 = primary[430:]
    s.do('late-private-parent-failure', h430, [alt, h430], undo=[s.headers[h] for h in (430, 429)],
         code='prepare', progress=1, same_as='h430')
    # This is deliberately the full, genuine native-positive receipt list.
    # Only an injected control sends it; the ordinary provider never does.
    s.do('inject-forbidden-native-positive', h430, [h431], frame_override=h431.frame, code='receipt', same_as='h430')
    f = residual(h431.frame, [j for j in job_list(h431.frame) if j['kind'] != SAPLING])
    missing = {**f, 'finalize': {**f['finalize'], 'receipts': rows(f)[:-1]}}
    s.do('missing-residual', h430, [h431], frame_override=missing, code='receipt', same_as='h430')
    s.do('original-zero-balance-binding', h430, [h430, bad], undo=[s.headers[430]],
         code='local-sapling-binding', progress=1, same_as='h430')
    s.do('prepare-healthy-h431', h430, [h431], operation='prepare', same_as='h430')
    s.do('healthy-h431', h431, [h431], operation='resume')
    s.do('healthy-h432', h432, [h432])
    undo = [s.headers[h] for h in (432, 431, 430, 429)]
    s.do('copied-output-proof', h432, [alt], undo=undo, frame_override=substituted_proof(alt),
         code='local-sapling-proof', same_as='healthy-h432')
    s.do(SIBLING, alt, [alt], undo=undo)
    s.do('reapply-original-branch', h431, primary[429:432], undo=[s.head], same_as='healthy-h431')
    s.select_child(h432)
    return s


# The branch driver may invoke residual tree compression and Script primitives,
# never the SDK's combined authorization channel. Record actual child launches.
NATIVE_GATE = '''#!/bin/sh
printf '%s\n' "$1" >> "$ZPOON_CONTROL_NATIVE_LOG"
case "$#:$1" in
  1:--note-tree-lines|1:--script-primitive-lines) exec "$ZPOON_CONTROL_NATIVE" "$@" ;;
  *) printf 'Sapling batch provider disabled\n' >&2; exit 64 ;;
esac
'''


def with_actors(command, env, requests, output, timeout):
    with (output / 'branch.stdin.jsonl').open('wb') as sent, (output / 'branch.stdout.jsonl').open('wb') as replies, \
         (output / 'branch.stderr.jsonl').open('wb') as trace, \
         subprocess.Popen(command, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=trace) as actor:
        alarm = Timer(timeout, actor.kill)
        alarm.start()
        try:
            reader = HistoricalReader()
            reader.read(actor.stdout, None, capture=replies)
            prepared = None
            for request in requests:
                if request['op'] == 'resume':
                    response = request['completion']['response']
                    # The live issued jobs, not native advice, select the only
                    # replies the residual provider is asked to return.
                    response = residual(response, prepared)
                    request = {**request, 'completion': {**request['completion'], 'response': response}}
                data = wire(request).encode()
                actor.stdin.write(data)
                sent.write(data)
                actor.stdin.flush()
                row = reader.read(actor.stdout, request, capture=replies).body
                prepared = row['jobs'] if request['op'] == 'prepare' else None
            actor.stdin.close()
            reader.finish(actor.stdout, capture=replies)
            status = actor.wait()
            reader.exited(status)
            return status
        finally:
            alarm.cancel()
            if actor.poll() is None:
                actor.kill()


def execute(args, init, schedule, output):
    gate = output / 'residual-native'
    gate.write_text(NATIVE_GATE)
    gate.chmod(0o755)
    env = {**os.environ, 'LEAN_NUM_THREADS': '1', 'ZPOON_CONTROL_NATIVE': str(args.native),
           'ZPOON_CONTROL_NATIVE_LOG': str(output / 'native-operations.txt')}
    denied = subprocess.run([gate, '--primitives'], env=env, capture_output=True, timeout=5)
    equal([denied.returncode, denied.stdout.decode(), denied.stderr.decode()],
          [64, '', 'Sapling batch provider disabled\n'], 'provider is not actually disabled')
    command = [str(x) for x in (args.branch, args.sha, args.blake, gate, output / 'initialize.jsonl',
                               'local', '--local-sapling', '--local-recovery-keys')]
    launch = dict(command=command, mode='local-sapling', inputs=FILES,
                  executables={p.name: {'path': str(p), 'sha256': digest(p)}
                               for p in (args.branch, args.sha, args.blake, args.native, gate)},
                  residualProvider='captured ordered receipts; no kind 6', environment={'LEAN_NUM_THREADS': '1'})
    bad_init = deepcopy(init)
    bad_init['consensus']['genesis']['emptySaplingRoot'] = '00' * 32
    bad_path = output / 'wrong-root.jsonl'
    bad_path.write_text(wire(bad_init))
    refusal = subprocess.run([*command[:4], str(bad_path), *command[5:]], env=env, stdin=subprocess.DEVNULL,
                             capture_output=True, timeout=15)
    (output / 'wrong-root.stderr').write_bytes(refusal.stderr)
    (output / 'wrong-root.stdout').write_bytes(refusal.stdout)
    launch['wrongRoot'] = refusal.returncode
    launch['disabledProvider'] = denied.returncode
    # A proof flag after the Equihash path used to split recovery and
    # authorization policies. Reject it before opening the provider or genesis.
    raw_genesis = output / 'genesis.raw'
    raw_genesis.write_bytes(bytes.fromhex(init['consensus']['genesis']['rawHex']))
    launch['lateProofFlag'] = {}
    for recovery in ('--local-recovery-keys', '--local-recovery'):
        late = [*command[:6], recovery, '--local-equihash', str(raw_genesis), '--local-sapling']
        result = subprocess.run(late, env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=15)
        launch['lateProofFlag'][recovery] = [result.returncode, result.stdout.decode(), result.stderr.decode()]
    launch['exit'] = with_actors(command, env, schedule.commands, output, args.timeout)
    (output / 'launch.json').write_text(wire(launch))


def _snapshot_entries(state, component):
    return [entry for page in state['snapshot'][1:-1] if page['component'] == component
            for entry in page['entries']]


def _edge_receipt(source, kind):
    receipt, = (r for r in rows(source.frame) if r['job']['kind'] == kind)
    return receipt


def _check_anchor_set(state, roots, label):
    keys = sorted(roots)
    equal(_snapshot_entries(state, 'saplingAnchors'), keys, label + ': Sapling anchors snapshot')
    equal(state['maps']['saplingAnchors'], [[key, key] for key in keys], label + ': Sapling anchors map')


def _check_sibling_state(state, parent, source, common, init, tree):
    from historical_nu63_evidence import BRANCH, HistoryEpoch, HistoryFrontier, history_source
    from historical_script_branch import snapshot
    from utxo_provenance_reference import replay_original

    label = SIBLING
    consensus = init['consensus']
    activation = consensus['activations']
    subsidy = consensus['subsidy']
    height = source.height
    genesis = consensus['genesis']

    # Register exactly the common lineage's original append results, then the
    # alternate root computed from original commitments. No installed anchor
    # inventory (including the abandoned H429) supplies expected keys.
    roots = {genesis['emptySaplingRoot']}
    frontier = genesis['emptySaplingFrontier']
    for block in common[activation['sapling']:]:
        receipt = _edge_receipt(block, 7)
        equal(receipt['job']['saplingFrontier'], frontier, 'original Sapling append lineage')
        frontier = receipt['saplingFrontier']
        roots.add(receipt['saplingRoot'])
    _check_anchor_set(parent, roots, f'{label} parent')
    require(all(spend['anchor'] in roots for spend in source.spends), label + ': original Spend anchors')
    _check_anchor_set(state, roots | {tree.root}, label)

    selected = raw(source.frame)
    lineage = replay_original(chain((raw(block.frame) for block in common), (selected,)),
                              genesis=bytes.fromhex(genesis['rawHex']), maturity=subsidy['coinbaseMaturity'],
                              max_money=subsidy['maxMoney'])
    profile = {k: init[k] for k in ('profileId', 'profileSha256', 'zebraCompatible', 'consensus')}
    # Exact live coin types/values, transparent balance, original prefix,
    # retained headers/work, deployment, and consistency of all map views.
    snapshot(state, lineage, height, profile, label, actor=True)

    sibling = history_source(selected)
    require(all(tx.format == 'v6' for tx in lineage.blocks[-1].transactions) and sibling.action_counts == (0, 0),
            label + ': original sibling must have no Sprout, Orchard or Ironwood effects')
    before, after = (x['snapshot'][0]['state'] for x in (parent, state))
    for pool, kind in (('sprout', 4), ('orchard', 12), ('ironwood', 16)):
        for suffix in ('Anchors', 'Nullifiers'):
            key = pool + suffix
            equal(state['maps'][key], parent['maps'][key], label + ': unchanged ' + key)
        receipt = _edge_receipt(source.parent, kind)
        for suffix in ('Root', 'Frontier', 'LeafCount', 'ValueBalance'):
            key = pool + suffix
            equal(after[key], receipt[key] if suffix in ('Root', 'Frontier') else before[key],
                  label + ': preserved ' + key)

    # This edge has neither a deferred stream nor a lockbox/NSM transition.
    require(activation['nu6_2'] < height < activation['nu7'] and not any(
        stream['startHeight'] <= height < stream['endHeight'] and stream['recipients'][0]['kind'] == 'deferred'
        for stream in subsidy['fundingStreams']), label + ': unexpected deferred or reserve policy')
    equal(after['deferredValueBalance'], before['deferredValueBalance'], label + ': deferred balance')
    equal([state['nsmRaw'], after['nsmValueBalance']], [parent['nsmRaw'], before['nsmValueBalance']],
          label + ': reserve before NU7')

    # Rebuild the current ZIP 221 epoch from original headers/transactions and
    # original prefix append receipts, using the reconstructed sibling roots.
    epoch = HistoryEpoch(3, BRANCH)
    history = HistoryFrontier(epoch)
    for block in common[activation['nu6_3']:]:
        words = tuple(bytes.fromhex(_edge_receipt(block, kind)[key])[::-1]
                      for kind, key in ((7, 'saplingRoot'), (12, 'orchardRoot'), (16, 'ironwoodRoot')))
        history = history.append(history_source(raw(block.frame)).leaf(block.height, words, epoch))
    equal({**before['history'], 'peaks': _snapshot_entries(parent, 'historyPeaks')},
          history.cache(), label + ': original parent history root and peaks')
    words = tuple(bytes.fromhex(root)[::-1] for root in (tree.root, after['orchardRoot'], after['ironwoodRoot']))
    history = history.append(sibling.leaf(height, words, epoch))
    equal({**after['history'], 'peaks': _snapshot_entries(state, 'historyPeaks')},
          history.cache(), label + ': original sibling history root and peaks')


def check_states(schedule, primary, output):
    result = (report.body for report in iter_reports(output / 'branch.stdout.jsonl',
                                                     iter_rows(output / 'branch.stdin.jsonl')))
    initial = next(result)
    equal([initial[k] for k in ('status', 'height', 'tip', 'head', 'generation')],
          ['initialized', 0, primary[0].tip, None, 0], 'actual local initialization')
    primary[0].observe(initial['state'])
    observed = {}
    for (label, expected, source, same_as), row in zip(schedule.expected, result, strict=True):
        equal({k: row[k] for k in expected}, expected, label + ': retained transaction outcome')
        if 'revision' in expected:
            equal(row['state'], observed[same_as]['state'], label + ': selected complete active state')
            tips = sorted(row['checked'], key=lambda tip: tip['rank'])
            known = [primary[431]] + ([primary[432]] if row['revision'] == 2 else [])
            equal([(t['rank'], t['height'], t['tip'], t['status']) for t in tips],
                  [(i, s.height, s.tip, 'checked') for i, s in enumerate(known)], label + ': retained tips')
            for i, tip in enumerate(tips):
                equal(tip['work'], observed[f'healthy-h{known[i].height}']['state']['snapshot'][0]['state']['chainWork'],
                      label + ': retained work')
            equal(row['work'], row['state']['snapshot'][0]['state']['chainWork'], label + ': active work')
            observed[label] = row
            continue
        if label == 'original-zero-balance-binding':
            equal([row['detail']['txIndex'], row['detail']['spend']], [1, None], label + ': exact Binding site')
        if label == 'copied-output-proof':
            equal([row['detail'][k] for k in ('txIndex', 'role', 'ordinal')], [1, 'output', 0], label + ': exact proof site')
            require(row['detail']['checkError'].endswith('.equation'), label + ': did not reach Groth16 equation')
        if source is not None:
            equal(row['occurrence']['sourceHex'], source.frame['request']['sourceHex'], label + ': installed original occurrence')
            if same_as is not None:
                equal(row['state'], observed[same_as]['state'], label + ': complete active-state equality')
            observed[label] = row
            if expected['status'] == 'ok' and same_as is None:
                tree = source.observe(row['state'])
                if label == SIBLING:
                    _check_sibling_state(row['state'], observed[f'h{source.parent.height}']['state'],
                                         source, primary[:source.height], schedule.init, tree)
        else:
            equal(row['state'], None, label + ': no snapshot requested')
    return observed


def expected_authorization(frame, height, init, profile):
    data = raw(frame)
    old = v4_plans(data, init['profileSha256'], init['consensus'], height)
    previous = {j['txIndex']: j['previousOutputs'] for j in job_list(frame) if j['kind'] == SAPLING}
    modern = modern_plans(data, profile_bytes=profile, height=height, previous_outputs=previous)
    by_tx = {
        p.job['txIndex']: (p.observation, 'legacy' if height < init['consensus']['activations']['nu5'] else 'canonical',
                          [s['fields']['proof'] for s in p.spans['spendSpans']],
                          [o['fields']['proof'] for o in p.spans['saplingOutputSpans']]) for p in old
    }
    by_tx.update({p.job['txIndex']: (p.observation, 'canonical', [s['proof'] for s in p.source_spans['spends']],
                                    [o['proof'] for o in p.source_spans['outputs']]) for p in modern})
    expected = []
    for job in job_list(frame):
        if job['kind'] != SAPLING:
            continue
        tx = job['txIndex']
        view, policy, spend_spans, output_spans = by_tx.pop(tx)
        item = {k: view[k] for k in ('format', 'bindingKey', 'sighash', 'bindingSignature')}
        if view['format'] == 4:
            item['branchId'] = view['branchId']
        item.update(job=job, signaturePolicy=policy, spends=[{'index': i, **{k: row[k] for k in
            (('rk', 'signature', 'anchor') if view['format'] == 4 else ('rk', 'signature'))}}
            for i, row in enumerate(view['spends'])])
        for kind, spans, roles in [('spend', spend_spans, 'spends'), ('output', output_spans, 'outputs')]:
            item[kind + 'Proofs'] = [dict(ordinal=i, span=span, keySha256=view[kind + 'KeySha256'],
                proof=row['proof'], inputs=[le(bytes.fromhex(word)) for word in row['inputs']])
                for i, (span, row) in enumerate(zip(spans, view[roles], strict=True))]
        expected.append(item)
    equal(by_tx, {}, 'unaccounted original authorization occurrence')
    return expected


def check_trace(schedule, init, profile, output):
    seen = set()
    reports = iter_reports(output / 'branch.stdout.jsonl', iter_rows(output / 'branch.stdin.jsonl'))
    for report in reports:
        for row in checked_attempts(report.body):
            issued = row['generation'] + 1
            require(issued in schedule.accepted and issued not in seen, 'unassociated successful private edge')
            seen.add(issued)
            source = schedule.accepted[issued]
            equal([row['height'], row['sourceHex'], row['receivedAt']],
                  [source.height, source.frame['request']['sourceHex'], source.frame['receivedAt']],
                  'exact private edge source')
            jobs = job_list(source.frame)
            equal([r['job'] for r in row['normalized']], [j for j in jobs if j['kind'] != SAPLING],
                  'private edge residual jobs')
            sapling = row['localAuthorization']['sapling']
            require(sapling is not None, 'missing local Sapling inventory')
            equal([r['job'] for r in sapling], [j for j in jobs if j['kind'] == SAPLING],
                  'ordered locally checked jobs (not receipt inventory)')
            if source.height in OBSERVE:
                equal(sapling, expected_authorization(source.frame, source.height, init, profile),
                      f'H{source.height} independently computed policy, source, digest, proofs and inputs')
    require(len(seen) == len(schedule.accepted), 'every successful private edge must have a mandatory trace')

    # Only the separate Pedersen/recovery control still uses its diagnostics.
    recovery = {}
    pedersen = set()
    for row in records(output / 'branch.stderr.jsonl'):
        for site in row.get('recoveryKeysLocal', ()):
            if site['pool'] != 'sapling':
                continue
            require(site['match'] is True, 'concrete recovery disagreement')
            recovery.setdefault(site['rawSha256'], set()).add(site['role'])
        for call in row.get('saplingTreeTrace', ()):
            pedersen.add(call['request']['rawSha256'])
    for source in schedule.accepted.values():
        if source.height in (108, 412):
            require({'pkd', 'shared', 'epk'} <= recovery.get(source.sha, set()),
                    f'H{source.height} missing concrete Sapling recovery key checks')
        if source.height in (425, 431, 432):
            require(source.sha in pedersen, f'H{source.height} missing concrete Sapling tree exchanges')


def readback(output, init, primary, alt, bad, profile):
    session = schedule(init, primary, alt, bad)
    with (output / 'branch.stdin.jsonl').open() as stream:
        for i, (record, expected) in enumerate(zip(stream, session.commands, strict=True)):
            equal(json.loads(record), expected, f'command {i} original body and residual input')
    equal(json.loads((output / 'initialize.jsonl').read_text()), init, 'actual initialization payload')
    changed = deepcopy(init)
    changed['consensus']['genesis']['emptySaplingRoot'] = '00' * 32
    equal(json.loads((output / 'wrong-root.jsonl').read_text()), changed, 'wrong root is the only initialization change')
    launch = json.loads((output / 'launch.json').read_text())
    equal([launch['mode'], launch['inputs'], launch['exit'], launch['disabledProvider']],
          ['local-sapling', FILES, 0, 64], 'actual selected provider and process disposition')
    equal((output / 'genesis.raw').read_bytes().hex(), init['consensus']['genesis']['rawHex'], 'genesis bytes')
    equal(launch['lateProofFlag'], {option: [2, '', ''] for option in ('--local-recovery-keys', '--local-recovery')},
          'late local authorization must fail before recovery profile selection')
    command = launch['command']
    equal(command[:4], [launch['executables'][actor]['path'] for actor in
           ('pedersen_branch', 'sha256-batch', 'blake2b256-batch', 'residual-native')], 'retained actor roles')
    equal([Path(command[4]).name, *command[5:]], ['initialize.jsonl',
           'local', '--local-sapling', '--local-recovery-keys'], 'retained route invocation')
    require(Path(command[3]).parent == Path(command[4]).parent, 'same session initialization and provider policy')
    equal(launch['executables']['residual-native']['sha256'], digest(output / 'residual-native'), 'provider gate identity')
    require(launch['wrongRoot'] != 0 and not (output / 'wrong-root.stdout').read_bytes() and
            b'initialize: sapling-empty-tree' in (output / 'wrong-root.stderr').read_bytes(), 'wrong root refusal')
    equal((output / 'residual-native').read_text(), NATIVE_GATE, 'residual provider gate implementation')
    equal(sha256(profile).hexdigest(), init['profileSha256'], 'selected profile identity')
    launches = (output / 'native-operations.txt').read_text().splitlines()
    require(launches[0] == '--primitives' and set(launches[1:]) <= {'--note-tree-lines', '--script-primitive-lines'},
            'non-residual provider invocation')
    observed = check_states(session, primary, output)
    check_trace(session, init, profile, output)
    equal(json.loads((output / 'private-fixture-witness.json').read_text()), fixture_witnesses(primary, alt),
          'same original fixture witness, not extracted by actor')
    summary = {k: {n: v[n] for n in ('status', 'generation', 'height', 'tip', 'progress', 'code', 'head',
                                    'revision', 'rank') if n in v} for k, v in observed.items()}
    sibling = observed[SIBLING]['state']
    summary[SIBLING]['state'] = {
        **sibling['snapshot'][0]['state'],
        'storedNsmValueBalance': sibling['nsmRaw'],
        'counts': sibling['snapshot'][-1]['counts'],
        'saplingAnchors': _snapshot_entries(sibling, 'saplingAnchors'),
        'saplingNullifiers': _snapshot_entries(sibling, 'saplingNullifiers'),
    }
    return dict(status='ok', commands=len(session.commands), nativeOperations=dict(Counter(launches[1:])),
                actorExecuted=True, observed=summary)


def check(root, packet, source):
    """Detached delivery readback: consume sealed artifacts; never run an actor."""
    from delivery_read import identity, load as metadata, selection
    from delivery_historical import linked
    shared = root / selection(root)['checkpoint']['main']['packet']
    runtime = metadata(shared / 'runtime.json')
    actors = metadata(packet / 'launch.json')['executables']
    for key, name in [('sha', 'sha256-batch'), ('blake', 'blake2b256-batch'), ('note', 'historical-canopy-reference')]:
        equal(actors[name]['sha256'], runtime['providers'][key]['sha256'], 'different branch backend: ' + key)
    branch = linked(packet, source, {'actor': {'sha256': actors['pedersen_branch']['sha256']}}, identity,
                    target='pedersen_branch', lanes=())
    init, primary, alt, bad = load(packet / 'inputs')
    profile = (source / 'profiles/configured-regtest-nu7.json').read_bytes()
    result = readback(packet, init, primary, alt, bad, profile)
    equal(json.loads((packet / 'observed.json').read_text()), result, 'retained observation readback')
    return dict(history=result, actor=branch)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('evidence', 'output', 'branch', 'sha', 'blake', 'native'):
        parser.add_argument('--' + flag, type=Path, required=flag in ('evidence', 'output'))
    parser.add_argument('--stage-only', action='store_true', help='Check selected original bytes and stage inputs without running any actor')
    parser.add_argument('--timeout', type=int, default=600)
    args = parser.parse_args()
    for flag in ('evidence', 'output', 'branch', 'sha', 'blake', 'native'):
        path = getattr(args, flag)
        if path is not None:
            setattr(args, flag, path.resolve())
        elif not args.stage_only:
            parser.error('--' + flag + ' is required for live execution')
    init, primary, alt, bad = load(args.evidence)
    session = schedule(init, primary, alt, bad)
    witness = fixture_witnesses(primary, alt)
    out = args.output
    out.mkdir(parents=True)
    for name in FILES:
        target = out / 'inputs' / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(args.evidence / name, target)
    (out / 'initialize.jsonl').write_text(wire(init))
    (out / 'private-fixture-witness.json').write_text(wire(witness))
    if args.stage_only:
        with (out / 'branch.stdin.jsonl').open('w') as stream:
            stream.writelines(map(wire, session.commands))
        print(wire(dict(status='staged', commands=len(session.commands), actorExecuted=False)), end='')
        return
    profile = (Path(__file__).resolve().parents[1] / 'profiles/configured-regtest-nu7.json').read_bytes()
    execute(args, init, session, out)
    summary = readback(out, init, primary, alt, bad, profile)
    (out / 'observed.json').write_text(wire(summary))
    print(wire(summary), end='')


if __name__ == '__main__':
    main()
