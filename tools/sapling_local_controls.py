#!/usr/bin/env python3
"""Run the selected original-byte Sapling branch controls against pedersen_branch.

The residual receipt provider is a bounded replay, not a fresh native verdict.
The actor prepares original bytes, computes Sapling authorization and publishes
(or retains) actual branch state. Private witnesses below are fixture inputs
for an independent opening/path/accounting check; the actor never sees them.
"""

import argparse
from collections import Counter
from copy import deepcopy
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from threading import Timer

from sapling_lifecycle_witness import (
    add, compress, enc, fixture_draws, fixture_key, incoming, le, nfp,
    output_equations, path_for, point, raw_node, require, scale, value_commit, walk,
    _find_group_hash,
)
from sapling_provenance_reference import source_events
from sapling_reference import read_block as modern_plans
from sapling_tree_reference import PerfectTree
from v4_sapling_reference import plans as v4_plans
from v6_reference import _block


SAPLING = 6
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
    require(wire(actual) == wire(expected), label)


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
        self.spends, self.outputs, delta, self.transactions, span = source_events(data, height, n)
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


def fixture_witness(creator, spender):
    # These are published deterministic fixture inputs, not extracted witnesses
    # or generic security claims. A single opening supplies path, nf and debit.
    ak, nsk, nk, ivk = fixture_key(b'\xea' * 32)
    created = [o for o in creator.outputs if o['transaction'] == 1]
    raw_create = raw(creator.frame)
    wire_outputs = [raw_create[slice(*o['span'])] for o in created]
    (slot, opening), = [(i, o) for i, payload in enumerate(wire_outputs) if (o := incoming(payload, ivk)) is not None]
    note = created[slot]
    value, position = opening['value'], note['position']
    equal([slot, position, value], [1, 119, 50_000], 'nonzero original creator occurrence')
    gd, pkd = point(bytes.fromhex(opening['gd'])), bytes.fromhex(opening['pkd'])
    equal(enc(scale(gd, ivk)).hex(), pkd.hex(), 'same note address')
    producer_outputs = output_equations(wire_outputs, fixture_draws(0xea, (gd, pkd))[2], slot, value)
    equal({k: producer_outputs[slot][k] for k in ('rseed', 'cm', 'rcm', 'esk')},
          {k: opening[k] for k in ('rseed', 'cm', 'rcm', 'esk')}, 'same creator opening')
    parent = spender.parent
    previous = parent.leaves()
    equal(previous[position], note, 'retained branch creator at exact position')
    anchor, siblings = path_for(tuple(le(bytes.fromhex(o['cmu'])) for o in previous), position)
    cm = point(bytes.fromhex(opening['cm']))
    equal(cm[0], le(bytes.fromhex(note['cmu'])), 'original creator commitment')
    walked, _ = walk(cm[0], position, siblings)
    equal(walked, anchor, 'original retained path')
    old_anchor, _ = path_for(tuple(le(bytes.fromhex(o['cmu'])) for o in creator.leaves()), position)
    require(old_anchor != anchor, 'parent path did not distinguish the Sapling cuts')
    _, nf = nfp(cm, position, nk)
    nf_display = nf[::-1].hex()
    require(nf_display not in parent.nullifiers and nf_display in spender.nullifiers, 'fresh nullifier effect')
    occurrence, = spender.spends
    equal([occurrence['transaction'], occurrence['spend'], occurrence['anchor'], occurrence['nullifier']],
          [1, 0, raw_node(anchor)[::-1].hex(), nf_display], 'Spend belongs to this branch and source occurrence')
    auth = batch(spender.frame, 1)
    spend, = auth['spends']
    equal([auth['format'], auth['anchor'], spend['nullifier']], [6, raw_node(anchor).hex(), nf.hex()], 'selected public inputs')
    rcv, alpha, draws = fixture_draws(0xf5)
    equal(value_commit(value, rcv).hex(), spend['cv'], 'same Spend opening')
    equal(enc(add(ak, scale(_find_group_hash(b'', b'Zcash_G_'), alpha))).hex(), spend['rk'], 'randomized key of same Spend')
    raw_spend = raw(spender.frame)
    outputs = output_equations([raw_spend[slice(*o['span'])] for o in spender.outputs], draws)
    equal([auth['balance'], parent.balance - spender.balance], [value - sum(o['value'] for o in outputs)] * 2,
          'same occurrence hidden values and accounting effect')
    return dict(creator=note, opening=opening, createdOutputs=producer_outputs, spend=occurrence, parent=parent.tip,
                fork=spender.tip, anchor=raw_node(anchor).hex(), siblings=siblings, ak=enc(ak).hex(), nsk=nsk,
                nk=enc(nk).hex(), ivk=ivk, value=value, rcv=rcv, alpha=alpha, outputs=outputs,
                balanceBefore=parent.balance, balanceAfter=spender.balance)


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
    data = data[:start] + bytes.fromhex(second['wireHex']) + data[end:]
    altered['request']['sourceHex'] = data.hex()
    for r in rows(altered):
        r['job']['rawSha256'] = sha256(data).hexdigest()
    return altered


def foreign_recovery(source):
    frame = deepcopy(residual(source.frame, [j for j in job_list(source.frame) if j['kind'] != SAPLING]))
    receipt, = [r for r in rows(frame) if r['job']['kind'] == 10]
    trace, = receipt['saplingRecovery']
    equal(trace['rawSha256'], source.sha, 'bound recovery trace authority')
    trace['rawSha256'] = source.parent.sha
    return frame


class Schedule:
    def __init__(self, genesis):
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


def schedule(primary, alt, bad):
    s = Schedule(primary[0])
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
    s.do('select-genuine-v6-sibling', alt, [alt], undo=undo)
    s.do('reapply-original-branch', h432, primary[429:], undo=[s.head], same_as='healthy-h432')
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
            def read_reply(label):
                line = actor.stdout.readline()
                require(bool(line), f'{label}: retained actor terminated without a reply')
                replies.write(line)
                return json.loads(line)

            read_reply('initialize')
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
                row = read_reply(request['op'])
                prepared = row['jobs'] if request['op'] == 'prepare' else None
            actor.stdin.close()
            require(not actor.stdout.read(1), 'surplus retained reply')
            return actor.wait()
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
    launch['exit'] = with_actors(command, env, schedule.commands, output, args.timeout)
    (output / 'launch.json').write_text(wire(launch))


def check_states(schedule, primary, output):
    result = iter(records(output / 'branch.stdout.jsonl'))
    initial = next(result)
    equal([initial[k] for k in ('status', 'height', 'tip', 'head', 'generation')],
          ['initialized', 0, primary[0].tip, None, 0], 'actual local initialization')
    primary[0].observe(initial['state'])
    observed = {}
    for (label, expected, source, same_as), row in zip(schedule.expected, result, strict=True):
        equal({k: row[k] for k in expected}, expected, label + ': retained transaction outcome')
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
                source.observe(row['state'])
        else:
            equal(row['state'], None, label + ': no snapshot requested')
    return observed


def expected_authorization(source, init, profile):
    data = raw(source.frame)
    old = v4_plans(data, init['profileSha256'], init['consensus'], source.height)
    previous = {j['txIndex']: j['previousOutputs'] for j in job_list(source.frame) if j['kind'] == SAPLING}
    modern = modern_plans(data, profile_bytes=profile, height=source.height, previous_outputs=previous)
    by_tx = {
        p.job['txIndex']: (p.observation, 'legacy' if source.height < init['consensus']['activations']['nu5'] else 'canonical',
                          [s['fields']['proof'] for s in p.spans['spendSpans']],
                          [o['fields']['proof'] for o in p.spans['saplingOutputSpans']]) for p in old
    }
    by_tx.update({p.job['txIndex']: (p.observation, 'canonical', [s['proof'] for s in p.source_spans['spends']],
                                    [o['proof'] for o in p.source_spans['outputs']]) for p in modern})
    expected = []
    for job in job_list(source.frame):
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
    for row in records(output / 'branch.stderr.jsonl'):
        # The Pedersen stage emits its existing tree/recovery rows separately.
        if 'issued' not in row:
            continue
        issued = row['issued']
        require(issued in schedule.accepted and issued not in seen, 'unassociated successful private edge')
        seen.add(issued)
        source = schedule.accepted[issued]
        equal(row['height'], source.height, 'private edge height')
        equal(row['receiptJobs'], [j for j in job_list(source.frame) if j['kind'] != SAPLING], 'private edge residual jobs')
        equal([r['job'] for r in row['localSapling']], [j for j in job_list(source.frame) if j['kind'] == SAPLING],
              'ordered locally checked jobs (not receipt inventory)')
        if source.height in OBSERVE:
            equal(row['localSapling'], expected_authorization(source, init, profile),
                  f'H{source.height} independently computed policy, source, digest, proofs and inputs')
    equal(sorted(seen), sorted(schedule.accepted), 'every successful private edge must have a trace')


def readback(output, init, primary, alt, bad, profile):
    session = schedule(primary, alt, bad)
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
    command = launch['command']
    equal(command[:4], [launch['executables'][actor]['path'] for actor in
           ('pedersen_branch', 'sha256-batch', 'blake2b256-batch', 'residual-native')], 'retained actor roles')
    equal([Path(command[4]).name, *command[5:]], ['initialize.jsonl',
           'local', '--local-sapling', '--local-recovery-keys'], 'retained route invocation')
    equal(Path(command[3]).parent, Path(command[4]).parent, 'same session initialization and provider policy')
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
    equal(json.loads((output / 'private-fixture-witness.json').read_text()), fixture_witness(primary[425], alt),
          'same original fixture witness, not extracted by actor')
    return dict(status='ok', commands=len(session.commands), nativeOperations=dict(Counter(launches[1:])),
                actorExecuted=True, observed={k: {n: v[n] for n in ('status', 'generation', 'height', 'tip',
                'progress', 'code', 'head')} for k, v in observed.items()})


def check(root, packet, source):
    """Detached delivery readback: consume sealed artifacts; never run an actor."""
    del root
    init, primary, alt, bad = load(packet / 'inputs')
    profile = (source / 'profiles/configured-regtest-nu7.json').read_bytes()
    result = readback(packet, init, primary, alt, bad, profile)
    equal(json.loads((packet / 'observed.json').read_text()), result, 'retained observation readback')
    return result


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
    session = schedule(primary, alt, bad)
    witness = fixture_witness(primary[425], alt)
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
