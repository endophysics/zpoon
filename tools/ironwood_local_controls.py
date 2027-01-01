#!/usr/bin/env python3
"""Exercise the post-NU6.3 local proof gate with original configured history.

H1–419 are the pinned causal prefix; H420–428 are original candidates with
fresh residual provider replies. Proof poisons keep the original header to
test the local proof gate. Signature controls use separately mined
headers committing to the poisoned authorization, so only the exact residual
signature job fails. The published H429 sibling is separately mined original input.
"""

import argparse
from contextlib import contextmanager
from hashlib import sha256
from itertools import chain, islice
import json
from os import environ
from pathlib import Path
import shutil
import subprocess
import sys
from threading import Timer

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from branch_reference import normalized
from branch_sessions import HistoricalTranscript, iter_reports, iter_rows
from historical_reports import checked_attempts
from report_transport import iter_wire, logical_file
from historical_difficulty_vectors import Header, Selector, Vector, encode_compact, source_bits
from historical_nu63_evidence import BRANCH, HistoryEpoch, HistoryFrontier, history_source
from mixed_block_reference import evaluate as block_commitments
from sapling_local_controls import FILES, digest, equal, raw, records, require, rows, wire
from sapling_provenance_reference import source_events
from sprout_cases import _compact
from utxo_provenance_reference import read_original
from v5_cases import parse_v5
from v6_reference import _block
from work_reference import total_work

ATTEMPTS = '04-history/packet/v4/checked/attempts.jsonl'
FIXTURES = '02-route/packet/fixtures'
PROFILE = 'profiles/configured-regtest-nu7.json'
INDEX_SHA = 'c23ca317e74a2c89a7c18a4d1f7ba6686249671ba8565fbd4cb8b97e9021d74c'
EMPTY_ACTION_ROOT = '2fd8e51a03d9bbe2dd809831b1497aeb68a6e37ddf707ced4aa2d8dff13529ae'
SELECTED = (415, *range(420, 429))
BOUNDARY = 420
FORK = tuple(range(BOUNDARY, 428))
FULL = {11: ('orchard', 18), 15: ('ironwood', 19)}
NEW = {tag: pool for pool, tag in FULL.values()}
SIGNATURE_CONTROLS = {
    'binding-auth': (420, 0, 19, '480aef51cd8c52539ca9b97ccb36bd43a41b8df3a127ebb6e437b4d43875721a'),
    'spend-auth': (424, 1, 18, 'a3b82a8774b7b11cbd725d12f0acf112024f310cb1063ba923d6746cdf04cb4d'),
}
SIGNATURE_FOLDER = 'signature-controls'
GUARD = '--fail-covered-action-proof'
ACTION_DISABLED = 'covered_action_proof_disabled'
ACTION_INVALID = 'local-ironwood-invalid'
RUN_FLAGS = ['--local-sapling', '--local-ironwood', '--local-pedersen', '--concrete-blake-history']
GATE = '''#!/bin/sh
printf '%s\n' "$1" >> "$ZPOON_ACTION_GATE_LOG"
case "$#:$1" in
  1:--note-tree-lines|1:--sapling-tree-lines|1:--script-primitive-lines) exec "$ZPOON_ACTION_NATIVE" "$@" ;;
  *) printf 'unexpected native operation in historical actor\n' >&2; exit 64 ;;
esac
'''


def load_prefix(inputs, last):
    for name in (ATTEMPTS, f'{FIXTURES}/initialize.jsonl'):
        equal(digest(inputs / name), FILES[name], 'pinned original: ' + name)
    init, = records(inputs / FIXTURES / 'initialize.jsonl')
    with (inputs / ATTEMPTS).open() as stream:
        frames = {f'h{h}': json.loads(line) for h, line in enumerate(islice(stream, last), 1)}
    equal(len(frames), last, 'complete original prefix')
    previous = init['block']['hash']
    for height, (label, frame) in enumerate(frames.items(), 1):
        data = raw(frame)
        checked = rows(frame)
        equal(frame['request']['id'], label, 'pinned order')
        require(bool(checked), label + ': missing original jobs')
        job = checked[0]['job']
        equal([job['height'], job['parentHash'], job['rawSha256']],
              [height, previous, sha256(data).hexdigest()], label + ': exact ancestry')
        require(all(r['ok'] and all(r['job'][k] == job[k] for k in
                    ('height', 'parentHash', 'blockHash', 'profileSha256', 'rawSha256')) for r in checked),
                label + ': original receipt identities')
        previous = job['blockHash']
    equal(init['consensus']['activations']['nu6_3'], BOUNDARY, 'original deployment transition')
    return init, frames


def load(inputs):
    init, frames = load_prefix(inputs, 430)
    sibling_file = f'{FIXTURES}/h429.accepted.json'
    equal(digest(inputs / sibling_file), FILES[sibling_file], 'pinned original: ' + sibling_file)
    sibling = json.loads((inputs / sibling_file).read_text())
    frames['alt429'] = sibling['retainedAttempt']
    parent = tip(frames['h428'])
    alternate = read_original(raw(frames['alt429']))
    equal([alternate.parent_hash, alternate.block_hash, alternate.raw_sha256],
          [parent, sibling['acceptance']['selected']['blockHash'], sibling['acceptance']['selected']['rawSha256']],
          'original separately mined sibling')
    require(alternate.block_hash != tip(frames['h429']), 'non-distinguishing sibling')
    return init, frames


def tip(frame):
    return rows(frame)[0]['job']['blockHash']


def source(frame):
    data = raw(frame)
    block, stop = _block(data, 0, len(data))
    equal(stop, len(data), 'source block end')
    found = {}
    for index, tx in enumerate(block['transactions']):
        if tx['v6'] is not None:
            view = tx['v6']
        elif tx['classification'] == 'v5':
            lo, hi = tx['location']
            view = parse_v5(data, lo, hi)
        else:
            continue
        for pool in ('orchard', 'ironwood'):
            bundle = view.get(pool)
            if bundle and bundle['actions']:
                found[index, pool] = bundle
    return found


def mutation(frames, height, index, pool, field, label, *, replace=None, delta=0, action=1):
    original = frames[f'h{height}']
    data = raw(original)
    bundle = source(original)[index, pool]
    target = bundle['actions'][action]['spendAuthSig'] if field == 'spend' else bundle[field]
    start, stop = target['location']
    old = data[start:stop]
    if delta:
        lo, hi = bundle['proofLength']['location']
        equal(hi, start, label + ': proof framing')
        proof = old[:-1] if delta < 0 else old + b'\x00'
        changed = data[:lo] + _compact(len(proof)) + proof + data[stop:]
    else:
        if replace is None:
            offset = 32 if field != 'proof' else 0
            replace = old[:offset] + bytes([old[offset] ^ 1]) + old[offset + 1:]
        require(len(replace) == len(old) and replace != old, label + ': distinguishing replacement')
        changed = data[:start] + replace + data[stop:]
        before, after = map(read_original, (data, changed))
        equal([after.block_hash, after.parent_hash, [t.txid for t in after.transactions]],
              [before.block_hash, before.parent_hash, [t.txid for t in before.transactions]],
              label + ': only authorization bytes changed')
    request = original['request'] | dict(id=label, limit=len(changed), sourceHex=changed.hex())
    # These are request templates, not receipts created by rebinding old results.
    return original | {'request': request}


def mined_signature_controls(frames, signatures):
    bad = {
        'spend-auth': (424, mutation(frames, 424, 1, 'orchard', 'spend', 'spend-auth')),
        'binding-auth': (420, mutation(frames, 420, 0, 'ironwood', 'bindingSig', 'binding-auth')),
    }
    equal(signature_identities(signatures), {label + '.raw': fixture[-1] for label, fixture in SIGNATURE_CONTROLS.items()},
          'immutable mined signature controls')
    for label in SIGNATURE_CONTROLS:
        height, template = bad[label]
        original = frames[f'h{height}']
        data = (signatures / (label + '.raw')).read_bytes()
        healthy = raw(original)
        require(data[:68] == healthy[:68], label + ': original version, parent and transaction Merkle root')
        require(header(data) == header(healthy), label + ': original timestamp and difficulty')
        require(body(data) == body(raw(template)), label + ': exactly one targeted signature byte changed in the body')
        bad[label] = height, template | {'request': template['request'] | dict(sourceHex=data.hex(), limit=len(data))}
    return bad


def poisons(frames, signatures):
    fixed = source(frames['h415'])[1, 'orchard']['proof']['wireHex']
    foreign = source(frames['h426'])[1, 'ironwood']['proof']['wireHex']
    bad = mined_signature_controls(frames, signatures)
    # Preserve the original live and detached transcript order.
    return {
        'wrong-revision-orchard': (422, mutation(frames, 422, 1, 'orchard', 'proof', 'wrong-revision-orchard', replace=bytes.fromhex(fixed))),
        **bad,
        'bad-mixed-proof': (426, mutation(frames, 426, 1, 'ironwood', 'proof', 'bad-mixed-proof')),
        'foreign-ironwood-proof': (428, mutation(frames, 428, 1, 'ironwood', 'proof', 'foreign-ironwood-proof', replace=bytes.fromhex(foreign))),
        'short-ironwood-proof': (420, mutation(frames, 420, 0, 'ironwood', 'proof', 'short-ironwood-proof', delta=-1)),
        'long-ironwood-proof': (420, mutation(frames, 420, 0, 'ironwood', 'proof', 'long-ironwood-proof', delta=1)),
    }


def jobs(original, frame, *, local=True, identity=None, history=None):
    height = rows(original)[0]['job']['height']
    sha = sha256(raw(frame)).hexdigest()
    plan = [j | {'rawSha256': sha, 'kind': FULL[j['kind']][1] if local and height >= BOUNDARY
                 and j['kind'] in FULL else j['kind']}
            for r in rows(original) if (j := r['job'])['kind'] != 6]
    if identity is not None:
        for j in plan:
            j.update(blockHash=identity.block_hash, parentHash=identity.parent_hash)
            if j['history'] is not None and history is not None:
                j['history'] = history
    return plan


def frame_with(frame, receipts):
    return frame | {'finalize': frame['finalize'] | {'receipts': receipts}}


class Transcript:
    """One recv/send surface for live execution and strict detached readback."""
    def __init__(self, path, command=None, *, env=None, timeout=None):
        self.path, self.command, self.env, self.timeout = path, command, env, timeout

    @contextmanager
    def open(self):
        send, receive = (self.path / f'{label}.jsonl' for label in ('stdin', 'stdout'))
        if self.command is None:
            with send.open() as inp, receive.open() as out:
                self.read = out.readline
                self.send = lambda line: equal(json.loads(inp.readline()), json.loads(line), self.path.name + ': transmitted request')
                yield self
                equal([inp.readline(), out.readline()], ['', ''], self.path.name + ': surplus transcript')
            return
        self.path.mkdir()
        (self.path / 'argv.json').write_text(wire([str(p) for p in self.command]))
        with send.open('w') as inp, receive.open('w') as out, (self.path / 'stderr').open('w') as err, \
             subprocess.Popen(self.command, env=self.env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=err, encoding='utf-8') as child:
            timer = Timer(self.timeout, child.kill)
            timer.start()
            try:
                def send_line(line):
                    inp.write(line)
                    child.stdin.write(line)
                    child.stdin.flush()

                def read_line():
                    line = child.stdout.readline()
                    out.write(line)
                    return line

                self.read, self.send = read_line, send_line
                yield self
                child.stdin.close()
                equal(child.stdout.read(1), '', self.path.name + ': surplus live response')
                equal(child.wait(), 0, self.path.name + ': exit status')
            finally:
                timer.cancel()
                if child.poll() is None:
                    child.kill()

    def ask(self, row=None):
        if row is not None:
            self.send(wire(row))
        line = self.read()
        require(bool(line), self.path.name + ': missing response')
        return json.loads(line)


def native(transport, profile, frames, bad, init, fork, miner=None):
    covered_calls = None

    def ask(command, **fields):
        nonlocal covered_calls
        reply = transport.ask(dict(schemaVersion=2, command=command, **fields))
        # The provider samples the counter at Zebra's verifier, not at
        # dispatch. Check every frame, including refused schedules and close.
        covered_calls = reply.pop('coveredProofCalls')
        require(type(covered_calls) is int and covered_calls == 0, 'covered native verifier entered: ' + command)
        return reply

    def project(frame):
        return ask('project', rawBlock=raw(frame).hex())

    def execute(plan):
        return ask('execute', jobs=plan)

    def response(frame, want, *, failure=None):
        stop = (want.index(failure) + 1) if failure is not None else len(want)
        got = execute(want)
        equal(got['outcome'], 'ok', 'native residual disposition')
        receipts = got['receipts']
        equal([r['job'] for r in receipts], want[:stop], 'exact residual provider inventory and order')
        # The provider stops on the first invalid primitive. Obtain the tail
        # independently so the worker must reject the attached invalid signature,
        # not just an incomplete receipt schedule.
        if stop < len(want):
            tail = execute(want[stop:])
            equal(tail['outcome'], 'ok', 'native residual tail disposition')
            equal([r['job'] for r in tail['receipts']], want[stop:], 'exact residual tail inventory')
            receipts += tail['receipts']
        selected = source(frame)
        for r in receipts:
            job = r['job']
            equal(r['ok'], job != failure, 'signature/refusal stage')
            if job['kind'] in NEW:
                pool = NEW[job['kind']]
                bundle = selected[job['txIndex'], pool]
                count = len(bundle['actions']) if r['ok'] else 0
                equal([r['code'], r['proofs'], r['spendSignatures'], r['bindingSignatures'], 'actionAuthorization' in r],
                      ['ok' if r['ok'] else pool, 0, count, int(r['ok']), False],
                      'signature-only wire meaning')
        return frame_with(frame, receipts)

    hello = ask('hello')
    equal([hello['outcome'], hello['profileId'], hello['profileSha256'], hello['sourcePin'], hello['emptyOrchardRoot']],
          ['ok', init['profileId'], digest(profile), '534549fe6b4c851b4785515fd03380cbea9e1a23', EMPTY_ACTION_ROOT],
          'provider identity and Action-tree origin')
    output = {}
    for height in SELECTED:
        label = f'h{height}'
        frame = frames[label]
        projected = project(frame)
        equal([projected['outcome'], projected['block']['hash'], projected['block']['rawSha256']],
              ['ok', tip(frame), sha256(raw(frame)).hexdigest()], label + ': actual projected source')
        plan = jobs(frame, frame)
        expected = {(j['txIndex'], NEW[j['kind']]) for j in plan if j['kind'] in NEW}
        parsed = source(frame)
        if height >= BOUNDARY:
            require(expected == set(parsed), label + ': proof family dispatch from independently parsed source')
        output[label] = response(frame, plan)
        if height == 415:
            full, = [r for r in rows(output[label]) if r['job']['kind'] == 11]
            equal([full['proofs'], full['actionAuthorization']['revision']], [1, 'fixedPostNu62'], 'older native proof still works')
            refused = execute([full['job'] | {'kind': 18}])
            equal([refused['outcome'], refused['stage'], refused['code']], ['operational', 'execute',
                  'Action signature-only verification is outside the post-NU6.3 deployment'], 'no older residual substitution')
        if height in (420, 421, 424):
            for job in jobs(frame, frame, local=False):
                if job['kind'] not in FULL:
                    continue
                equal(execute([job]), dict(schemaVersion=2, outcome='operational', stage='execute', code=ACTION_DISABLED),
                      label + ': fail on covered full operation')
    for label, (height, frame) in bad.items():
        projected = project(frame)
        if label in ('short-ironwood-proof', 'long-ironwood-proof'):
            equal([projected['outcome'], projected['stage']], ['rejected', 'parse'], label + ': strict length framing')
            require('proof' in projected['reason'].lower(), label + ': wrong parse failure')
            continue
        original = frames[f'h{height}']
        signature = SIGNATURE_CONTROLS.get(label)
        identity = read_original(raw(frame)) if signature is not None else None
        equal(projected['block']['rawSha256'], sha256(raw(frame)).hexdigest(), label + ': altered original')
        plan = jobs(original, frame, identity=identity)
        failure = None
        if signature is not None:
            _, tx_index, kind, _ = signature
            failure, = (job for job in plan if (job['kind'], job['txIndex']) == (kind, tx_index))
        checked = response(frame, plan, failure=failure)
        if identity is not None:
            equal([projected['outcome'], projected['block']['hash'], projected['block']['parentHash']],
                  ['ok', identity.block_hash, tip(frames[f'h{height - 1}'])], label + ': mined source and original active parent')
            require(identity.block_hash != tip(original), label + ': distinct re-mined header')
            check_mined_signature(original, checked, failure)
        output[label] = checked
    frame = frames['alt429']
    projected = project(frame)
    equal([projected['outcome'], projected['block']['rawSha256']], ['ok', sha256(raw(frame)).hexdigest()],
          'original separately mined sibling projection')
    output['alt429'] = response(frame, jobs(frame, frame))
    execute_fork(frames, output, init, fork, project, response, miner)
    equal(ask('close')['outcome'], 'closed', 'scoped primitive provider completed')
    # Physical inventory and meaning: post-NU6.3 V5, V6 mixed pools, and
    # distinguishable repeated Ironwood occurrences in the same block.
    for label, expected in {'h420': [(0, 'ironwood', 1)], 'h422': [(1, 'orchard', 2)],
                            'h424': [(1, 'orchard', 2), (1, 'ironwood', 1)],
                            'h428': [(1, 'ironwood', 1), (2, 'ironwood', 2)]}.items():
        equal([(i, pool, len(b['actions'])) for (i, pool), b in source(frames[label]).items()], expected,
              label + ': required original occurrences')
    require(all(r['job']['kind'] not in FULL for frame in output.values() if rows(frame)[0]['job']['height'] >= BOUNDARY
                for r in rows(frame)), 'covered aggregate authorization leaked into residual replies')
    return output | {name: frame_with(bad[name][1], []) for name in ('short-ironwood-proof', 'long-ironwood-proof')}, covered_calls


def only(items, kind):
    item, = (r for r in items if r['job']['kind'] == kind)
    return item


def header(data):
    return Header(int.from_bytes(data[100:104], 'little'), int.from_bytes(data[104:108], 'little'))


def check_mined_signature(original, poisoned, failure):
    commitment = check_signature_source(original, poisoned, failure)
    equal([only(rows(poisoned), 0)['ok'], only(rows(poisoned), 13)['blockCommitment']],
          [True, commitment], poisoned['request']['id'] + ': native PoW, Equihash, Merkle and authorization commitment')


def check_signature_source(original, poisoned, failure):
    label = poisoned['request']['id']
    history = only(rows(original), 13)['job']['history']
    # Independent byte reference: use the accepted parent's history, not a
    # value inferred from the candidate header or the provider's recomputation.
    good, bad = [block_commitments(f['request'] | {'parentHistoryRoot': history['root']})
                 for f in (original, poisoned)]
    equal(bad['transactionRoot'], bad['block']['merkleRoot'], label + ': transaction Merkle commitment')
    equal(bad['transactionRoot'], good['transactionRoot'], label + ': unchanged effects')
    changed = [i for i, (left, right) in enumerate(zip(good['occurrences'], bad['occurrences'], strict=True))
               if left['authorizationLeaf'] != right['authorizationLeaf']]
    equal(changed, [failure['txIndex']], label + ': exact authorization occurrence')
    require(bad['authorizationRoot'] != good['authorizationRoot'], label + ': nontrivial authorization root')
    equal(bad['block']['commitment'], bad['combinedCommitment'], label + ': header commits to poisoned authorization')

    # The pinned originals have an independent successful native aggregate
    # proof verdict. The byte comparison permits only the targeted signature
    # byte to change in the block body, so its public inputs and proof survive.
    kind = failure['kind']
    tx_index = failure['txIndex']
    pool = NEW[kind]
    full, = (r for r in rows(original) if r['job']['txIndex'] == tx_index and FULL.get(r['job']['kind']) == (pool, kind))
    view = source(poisoned)[tx_index, pool]
    proof = full['actionAuthorization']
    revision = 'insecurePreNu62' if failure['height'] < 412 else 'fixedPostNu62' if failure['height'] < BOUNDARY else 'postNu63'
    equal([full['ok'], full['proofs'], proof['pool'], proof['revision'], proof['proof']],
          [True, 1, pool, revision, view['proof']['wireHex']], label + ': native acceptance of the same original proof')
    equal(failure['previousOutputs'], full['job']['previousOutputs'], label + ': original signature-digest UTXO context')
    return bad['combinedCommitment']


def body(data):
    block, stop = _block(data, 0, len(data))
    equal(stop, len(data), 'exact block interval')
    return data[block['header']['location'][1]:]


def execute_fork(frames, selected, init, folder, project, response, miner):
    """Reuse exact transaction bodies, but recompute their branch's header/ZIP 221 chain."""
    if miner is not None:
        folder.mkdir(exist_ok=True)
    selector = Selector('configuredTestnet', nu7_activation=init['consensus']['activations']['nu7'],
                        pow_limit_bits=encode_compact(int(init['consensus']['pow']['powLimit'], 16)))
    headers = [header(raw(frames[f'h{h}'])) for h in range(BOUNDARY - 28, BOUNDARY)]
    parent = tip(frames[f'h{BOUNDARY-1}'])
    history = None
    rebuilt = HistoryFrontier(HistoryEpoch(3, BRANCH))
    for height in FORK:
        label = f'fast{height}'
        original = frames[f'h{height}']
        initial_history = only(rows(original), 13)['job']['history']
        prior = initial_history if history is None else history
        time = sorted(h.time for h in headers[-11:])[5] + 1
        bits = source_bits(Vector(label, selector, height, time, tuple(headers), 'shorter heavier retained branch'))
        path = folder / f'{label}.raw'
        if miner is not None and not path.exists():
            unmined = folder / 'original.raw'
            unmined.write_bytes(raw(original))
            subprocess.run([miner, '--retarget-block', unmined, parent, prior['root'],
                            str(time), f'{bits:08x}', path], check=True, timeout=600)
            unmined.unlink()
        data = path.read_bytes()
        require(body(data) == body(raw(original)), label + ': genuine signed transaction bodies unchanged')
        equal(header(data).as_json(), Header(time, bits).as_json(), label + ': independent branch retarget')
        block = read_original(data)
        equal(block.parent_hash, parent, label + ': branch parent')
        require(block.block_hash != tip(original), label + ': distinct branch header')
        request = original['request'] | dict(id=label, sourceHex=data.hex(), limit=len(data))
        frame = original | {'request': request}
        projected = project(frame)
        equal([projected['outcome'], projected['block']['rawSha256'], projected['block']['hash']],
              ['ok', block.raw_sha256, block.block_hash], label + ': fresh original projection')
        plan = jobs(original, frame, identity=block, history=prior)
        checked = response(frame, plan)
        require(only(rows(checked), 0)['ok'], label + ': mined full native header')
        equal(only(rows(checked), 13)['blockCommitment'], data[68:100][::-1].hex(),
              label + ': block commits to actual branch-local history and original authorization')
        roots = tuple(bytes.fromhex(only(rows(checked), k)[p + 'Root'])[::-1]
                      for k, p in ((7, 'sapling'), (12, 'orchard'), (16, 'ironwood')))
        rebuilt = rebuilt.append(history_source(data).leaf(height, roots, rebuilt.epoch))
        history = only(rows(checked), 9)['history']
        equal(history, rebuilt.cache(), label + ': independently reconstructed epoch and branch')
        headers = [*headers[1:], Header(time, bits)]
        parent = block.block_hash
        selected[label] = frame_with(frame, rows(checked))
    require({p.name for p in folder.iterdir()} == {f'fast{h}.raw' for h in FORK}, 'wrong retained fork body inventory')
    equal([total_work([header(raw(selected[f'fast{h}'])).bits for h in FORK]),
           total_work([header(raw(frames[f'h{h}'])).bits for h in range(BOUNDARY, 429)])],
          [6492, 6219], 'independent shorter-heavier discriminator')


def historical(actor, frames, selected, init):
    initial = actor.ask()
    equal([initial['installed']['height'], initial['installed']['tip'], initial['ironwoodProofMode']],
          [0, init['block']['hash'], 'local-ironwood'], 'historical genesis')
    previous, seen = initial, {}
    for h in range(1, 429):
        label = f'h{h}'
        original = frames[label]
        frame = selected.get(label, frame_with(original, [r for r in rows(original) if r['job']['kind'] != 6]))
        if h == 426:
            before = actor.ask({'command': 'snapshot'})
            bad = actor.ask(selected['bad-mixed-proof'])
            equal([bad['status'], bad['kind'], bad['code'], bad['retained'], bad['installed'], bad['localAction'], bad['detail']],
                  ['refused', 'proof-invalid', ACTION_INVALID, True, previous['installed'], [],
                   dict(txIndex=1, pool='ironwood')], 'historical local-proof noninstallation')
            equal(bad['receiptJobs'], [r['job'] for r in rows(selected['bad-mixed-proof'])],
                  'historical failed local proof reached the correct residual schedule')
            equal(actor.ask({'command': 'snapshot'}), before, 'historical complete failed-proof frame')
        # A refused candidate consumes a transport job, but not a chain height.
        # Keep the original source bytes and bound primitive jobs unchanged.
        if h >= 426:
            frame = frame | {'request': frame['request'] | {'job': h + 1}}
        row = actor.ask(frame)
        equal([row['status'], row['installed']['height'], row['installed']['tip'], row['before']],
              ['ok', h, tip(original), previous['installed']], label + ': historical original install')
        if h == 415:
            equal([row['receiptJobs'], row['localAction']], [[r['job'] for r in rows(frame)], []],
                  'old-circuit native proof remains on ordinary historical route')
        if h >= BOUNDARY:
            equal([row['request'], row['receivedAt'], row['receiptJobs']],
                  [frame['request'], frame['receivedAt'], [r['job'] for r in rows(frame)]],
                  label + ': historical consumed original input and residual job inventory')
            action = local_sites(frame, row['localAction'], original)
            sapling_sites(frame, original, row['localSapling'])
            seen[label] = dict(installed=row['installed'], modern=row['modern'], localAction=action,
                               localSapling=row['localSapling'], receiptJobs=row['receiptJobs'])
        previous = row
    seen['finalState'] = actor.ask({'command': 'snapshot'})
    return seen


def local_sites(frame, observed, originals):
    """Read proof-only sites from their residual signature schedule."""
    inverse = {new: old for old, (_, new) in FULL.items()}
    plans = [j | {'kind': inverse[j['kind']]} for r in rows(frame)
             if (j := r['job'])['kind'] in inverse]
    return check_action_sites(frame, observed, originals, plans)


def check_action_sites(frame, observed, originals, original_jobs, **fields):
    """Check the ordered statements against original bytes and native readback."""
    if not original_jobs:
        equal(observed, [], 'no spurious local Action site')
        return observed
    parsed = source(frame)
    full = {(r['job']['txIndex'], FULL[r['job']['kind']][0]): r['actionAuthorization']
            for r in rows(originals) if r['job']['kind'] in FULL}
    for j, site in zip(original_jobs, observed, strict=True):
        tx, pool = j['txIndex'], FULL[j['kind']][0]
        bundle = parsed[tx, pool]
        original = full[tx, pool]
        revision, arity, policy = {
            'insecurePreNu62': ('InsecurePreNu6_2', 9, 'excluded'),
            'fixedPostNu62': ('FixedPostNu6_2', 9, 'requires-separate-premises'),
            'postNu63': ('PostNu6_3', 10, 'requires-separate-premises'),
        }[original['revision']]
        flags = bundle['flags']['value']
        keys = ('cv', 'nullifier', 'rk', 'cmx')
        expected_rows = [
            {**{k: row[k]['wireHex'] for k in keys}, 'ordinal': i,
             'enableSpends': bool(flags & 1), 'enableOutputs': bool(flags & 2),
             'disableCrossAddress': (pool == 'orchard' or not bool(flags & 4)) if arity == 10 else None}
            for i, row in enumerate(bundle['actions'])]
        proof = bundle['proof']
        expected = dict(job=j, txIndex=tx, pool=pool, revision=revision, instanceArity=arity, extractionPolicy=policy,
                        proofSpan=proof['location'], actionCount=len(expected_rows),
                        proofSha256=sha256(bytes.fromhex(proof['wireHex'])).hexdigest(),
                        anchor=bundle['anchor']['wireHex'], rows=expected_rows,
                        bindingKey=original['bindingKey'], sighash=original['sighash'], **fields)
        equal(site, expected, 'exact Local Action site ' + str((tx, pool)))
    return observed
 
 
def sapling_sites(frame, original, sites):
    want = [r['job'] | {key: rows(frame)[0]['job'][key] for key in ('parentHash', 'blockHash', 'rawSha256')}
            for r in rows(original) if r['job']['kind'] == 6]
    equal([site['job'] for site in sites], want, 'local Sapling original job inventory')
 
 
def check_branch_trace(folder, expected, frames, selected):
    observed = {}
    reports = iter_reports(folder / 'stdout.jsonl', iter_rows(folder / 'stdin.jsonl'))
    for report in reports:
        for row in checked_attempts(report.body):
            issued = row['generation'] + 1
            if issued not in expected:
                require(row['height'] < BOUNDARY, 'foreign or failed Action trace')
                continue
            key = str(issued)
            require(key not in observed, 'duplicate acceptance occurrence by issuance')
            label = expected[issued]
            frame = selected[label]
            original = frames['h' + label[4:]] if label.startswith('fast') else frames[label]
            equal([row['height'], row['sourceHex'], row['receivedAt']],
                  [rows(frame)[0]['job']['height'], frame['request']['sourceHex'], frame['receivedAt']],
                  'exact accepted branch occurrence')
            equal(row['mode']['action'], 'local-ironwood', 'accepted proof-only Action route')
            jobs = [r['job'] for r in row['normalized']]
            equal(jobs, [r['job'] for r in rows(frame)], 'branch residual job inventory')
            local = row['localAuthorization']
            require(local['sapling'] is not None and local['action'] is not None, 'missing branch authorization')
            action = local['action']['sites']
            local_sites(frame, action, original)
            sapling_sites(frame, original, local['sapling'])
            observed[key] = dict(label=label, localAction=action, localSapling=local['sapling'], receiptJobs=jobs)
    require(len(observed) == len(expected), 'not every selected post-activation check was observed')
    return observed
 
 
def branch(actor, frames, selected, init):
    initial = actor.ask()
    equal([initial['status'], initial['height'], initial['tip']], ['initialized', 0, init['block']['hash']], 'branch genesis')
    gen, rev = 0, 0
    head = None
    cuts, observed, heads, trace = {}, {}, {}, {}

    def issue(op, *, frame=None, candidates=(), expected='ok', height=None, unchanged=None, progress=0,
              generated=0, revised=0, rank=None, observe=True, new_head=None, **extra):
        nonlocal gen, rev, head
        action = dict(op=op, generation=gen, observe=observe, **extra)
        work = op.startswith('work')
        if work:
            action['revision'] = rev
            if frame is not None:
                action['block'] = frame
            if op == 'workCheck':
                action['rank'] = rank
        else:
            action['blocks'] = [frame] if frame is not None else list(candidates)
        reply = actor.ask(action)
        gen += generated
        rev += revised
        equal([reply['status'], reply['generation'], reply['progress']], [expected, gen, progress], op + ': disposition')
        if work:
            equal([reply['revision'], reply['rank']], [rev, rank], op + ': retained candidate ownership')
        else:
            if new_head is not None:
                head = new_head
            elif expected == 'ok' and progress:
                head = gen
            equal(reply['head'], head, op + ': publication owner')
        if height is not None:
            label = f'h{height}' if isinstance(height, int) else height
            f = selected[label] if label in selected else frames[label]
            equal([reply['height'], reply['tip']], [rows(f)[0]['job']['height'], tip(f)], op + ': selected original tip')
            if observe:
                if label in cuts:
                    equal(reply['state'], cuts[label], op + ': replayed complete state')
                else:
                    cuts[label] = reply['state']
        if unchanged is not None:
            equal(reply['state'], cuts[unchanged], op + ': complete active state unchanged')
        return reply

    def refusal(label, frame, parent, code):
        res = issue('advance', frame=frame, expected='refused', unchanged=parent, generated=1)
        equal(res['code'], code, label + ': intended refusal')
        observed[label] = res['code']

    def signature_refusal(label, parent):
        frame = selected[label]
        receipts = rows(frame)
        failed, = (i for i, receipt in enumerate(receipts) if not receipt['ok'])
        # Preserve the provider's actual terminal failed prefix. The separately
        # verified tail only confirms no independent primitive also failed.
        terminal = frame_with(frame, receipts[:failed + 1])
        prepared = issue('prepare', frame=frame_with(frame, []), unchanged=parent, height=parent)
        equal(prepared['jobs'], [r['job'] for r in receipts], label + ': real freshly prepared job order and context')
        equal(prepared['pending'], gen, label + ': prepared occurrence ownership')
        res = issue('resume', expected='refused', unchanged=parent, height=parent, generated=1,
                    completion={'owner': gen, 'response': terminal})
        equal(res['code'], 'finish', label + ': signature must fail during finish')
        equal(res['detail'], dict(stage='completion', reason='native_invalid', job=receipts[failed]['job']),
              label + ': exact residual signature failure')
        observed[label] = res['detail']

    for h in range(1, 429):
        label = f'h{h}'
        original = frames[label]
        frame = selected.get(label, frame_with(original, [r for r in rows(original) if r['job']['kind'] != 6]))
        if h == 420:
            refusal('short-ironwood-proof', selected['short-ironwood-proof'], 'h419', 'prepare')
            refusal('long-ironwood-proof', selected['long-ironwood-proof'], 'h419', 'prepare')
            signature_refusal('binding-auth', 'h419')
        if h == 422:
            refusal('wrong-revision-orchard', selected['wrong-revision-orchard'], 'h421', ACTION_INVALID)
        if h == 424:
            signature_refusal('spend-auth', 'h423')
        if h == 426:
            poisoned = selected['bad-mixed-proof']
            prepared = issue('prepare', frame=frame_with(poisoned, []), unchanged='h425')
            equal(prepared['jobs'], [r['job'] for r in rows(poisoned)], 'late proof failure reached prepared residual phase')
            bad = issue('resume', expected='refused', unchanged='h425', generated=1,
                        completion={'owner': gen, 'response': poisoned})
            equal(bad['code'], ACTION_INVALID, 'invalid mixed proof is not an operational failure')
            observed['bad-mixed-proof'] = bad['code']
            observed['after-successful-tentative-edge'] = ACTION_INVALID
            equal(bad['detail'], dict(txIndex=1, pool='ironwood'), 'mixed proof refusal names its original site')
            # Finish a genuine prefix edge in a candidate-local path, then
            # fail the mixed successor. The published path must stay untouched.
            prior = selected['h425']
            failed = issue('switch', candidates=[prior, poisoned], undo=[head], expected='refused',
                           generated=2, progress=1, unchanged='h425')
            equal([failed['code'], failed['detail']], [ACTION_INVALID, bad['detail']],
                  'late mixed proof failure after healthy candidate-local work')
            trace[gen - 1] = 'h425'
        if h == 428:
            refusal('foreign-ironwood-proof', selected['foreign-ironwood-proof'], 'h427', ACTION_INVALID)
            # Authentic residual replies copied across the two occurrences must
            # not satisfy the destination, even when their job labels are patched.
            replies = rows(frame)
            first, second = [i for i, r in enumerate(replies) if r['job']['kind'] == 19]
            wrong = replies.copy()
            wrong[second] = replies[first] | {'job': replies[second]['job']}
            refusal('copied-residual', frame_with(frame, wrong), 'h427', 'receipt')
            wrong = replies.copy()
            wrong[first], wrong[second] = wrong[second], wrong[first]
            refusal('reordered-residuals', frame_with(frame, wrong), 'h427', 'receipt')
            refusal('missing-signatures', frame_with(frame, replies[:first] + replies[first + 1:]), 'h427', 'receipt')
            surplus = [r for r in rows(original) if r['job']['kind'] == 15]
            refusal('surplus-native-proof', frame_with(frame, replies + surplus), 'h427', 'receipt')
        issue('advance', frame=frame, height=h, progress=1, generated=1, observe=h >= 419)
        heads[h] = head
        if h >= BOUNDARY:
            trace[gen] = label
    observed['mixedState'] = cuts['h426']
    issue('detach', undo=[heads[h] for h in range(428, BOUNDARY - 1, -1)], generated=1,
          new_head=heads[BOUNDARY - 1], unchanged='h419')
    issue('workOpen', expected='checked', rank=0, unchanged='h419', profile=init['profileId'],
          digest=init['profileSha256'], genesis=init['block']['hash'],
          policy=dict(anchor='research', retainedFrom=0, maxUndo=None))

    def receive(label, parent, rank):
        frame = selected[label]
        issue('workReceive', expected='pending', rank=rank, revised=1, parent=parent,
              sourceHex=raw(frame).hex(), receivedAt=frame['receivedAt'])
        issue('workCheck', frame=frame, expected='checked', rank=rank, revised=1, generated=1, budget=1)
        trace[gen] = label

    def publish(rank, labels):
        label = labels[-1]
        progress = len(labels)
        plan = issue('workPlan', expected='checked', rank=rank)
        wanted = next(t for t in plan['checked'] if t['rank'] == rank)
        eligible = [t for t in plan['checked'] if t['status'] == 'checked']
        require(int(wanted['work']) == max(int(t['work']) for t in eligible), 'selected greatest eligible work')
        res = issue('workPublish', expected='published', rank=rank, height=label,
                    progress=progress, generated=progress, owner=[gen, rev], budget=progress)
        equal([res['tip'], res['work']], [wanted['tip'], wanted['work']], 'selected path installed')
        for issued, item in enumerate(labels, gen - progress + 1):
            trace[issued] = item
        return wanted, eligible
 
    taller = [f'h{h}' for h in range(BOUNDARY, 429)]
    heavier = [f'fast{h}' for h in FORK]
    for rank, label in enumerate(taller, 1):
        receive(label, rank - 1, rank)
    taller_rank = len(taller)
    publish(taller_rank, taller)
    for rank, label in enumerate(heavier, taller_rank + 1):
        receive(label, 0 if rank == taller_rank + 1 else rank - 1, rank)
    heavier_rank = taller_rank + len(heavier)
    picked, eligible = publish(heavier_rank, heavier)
    abandoned, = (r for r in eligible if r['rank'] == taller_rank)
    equal([picked['height'], abandoned['height'], int(picked['work']) - int(abandoned['work'])],
          [427, 428, 6492 - 6219], 'genuine greatest-work fork despite smaller height')
    # The independently mined H429 Sapling spender belongs to the original
    # H428 branch, not the current H427 candidate. Retained selection redoes
    # every proof in the replacement, including the combined H426 step.
    receive('alt429', taller_rank, heavier_rank + 1)
    publish(heavier_rank + 1, [*taller, 'alt429'])
    common = [frames[f'h{h}'] for h in range(1, BOUNDARY)]
    for label, tail in [('h428', taller), ('fast427', heavier), ('alt429', [*taller, 'alt429'])]:
        observe_original_state(cuts[label], init, [*common, *(selected[x] for x in tail)])
    for pool in ('sapling', 'orchard', 'ironwood'):
        for suffix in ('Anchors', 'Nullifiers'):
            require(cuts['fast427']['maps'][pool + suffix], 'retained mixed branch preserves nonempty ' + pool + suffix)
    old_ironwood = {k for k, _ in cuts['h428']['maps']['ironwoodNullifiers']}
    new_ironwood = {k for k, _ in cuts['fast427']['maps']['ironwoodNullifiers']}
    require(new_ironwood < old_ironwood and len(old_ironwood - new_ironwood) == 3,
            'three abandoned Ironwood nullifiers leaked through retained replacement')
    observed['shorterHeavier'] = cuts['fast427']
    observed['taller'] = cuts['h428']
    observed['replacement'] = cuts['alt429']
    return observed, trace


def observe_original_state(state, init, frames):
    from historical_script_branch import snapshot
    from utxo_provenance_reference import replay_original

    consensus = init['consensus']
    genesis = bytes.fromhex(consensus['genesis']['rawHex'])
    maturity = consensus['subsidy']['coinbaseMaturity']
    lineage = replay_original(chain((genesis,), (raw(f) for f in frames)), genesis=genesis, maturity=maturity,
                              max_money=consensus['subsidy']['maxMoney'])
    profile = {k: init[k] for k in ('profileId', 'profileSha256', 'zebraCompatible', 'consensus')}
    snapshot(state, lineage, len(frames), profile, 'retained original-byte cut', actor=True)
    meta = state['snapshot'][0]['state']
    work = total_work([header(b).bits for b in (genesis, *(raw(f) for f in frames))])
    equal(meta['chainWork'], str(work), 'retained original-header work')
    append = {p: [] for p in ('sapling', 'orchard', 'ironwood')}
    nullifiers = {p: set() for p in append}
    balances = dict.fromkeys(append, 0)
    leaves = dict.fromkeys(append, 0)
    history = HistoryFrontier(HistoryEpoch(3, BRANCH))
 
    def reverse(field):
        return bytes.fromhex(field)[::-1].hex()
 
    for height, frame in enumerate(frames, 1):
        block = raw(frame)
        receipts = rows(frame)
        start_roots = {}
        for pool, kind in (('sapling', 7), ('orchard', 12), ('ironwood', 16)):
            result = next((r for r in receipts if r['job']['kind'] == kind), None)
            if result is not None:
                if append[pool]:
                    equal(result['job'][pool + 'Frontier'], append[pool][-1][1], pool + ': exact parent frontier')
                append[pool].append((result[pool + 'Root'], result[pool + 'Frontier']))
                start_roots[pool] = result[pool + 'Root']
        spends, outputs, change, _, _ = source_events(block, height)
        balances['sapling'] += change
        leaves['sapling'] += len(outputs)
        nullifiers['sapling'].update(s['nullifier'] for s in spends)
        for (_, pool), component in source(frame).items():
            balances[pool] -= component['valueBalance']['value']
            leaves[pool] += len(component['actions'])
            nullifiers[pool].update(reverse(a['nullifier']['wireHex']) for a in component['actions'])
        if height >= BOUNDARY:
            words = tuple(bytes.fromhex(start_roots[pool])[::-1] for pool in append)
            history = history.append(history_source(block).leaf(height, words, history.epoch))
    for pool in append:
        root, frontier = append[pool][-1]
        equal([meta[pool + suffix] for suffix in ('Root', 'Frontier', 'LeafCount', 'ValueBalance')],
              [root, frontier, leaves[pool], balances[pool]], 'exact retained ' + pool + ' state')
        equal(sorted(k for k, _ in state['maps'][pool + 'Nullifiers']), sorted(nullifiers[pool]),
              'original retained ' + pool + ' nullifier set')
        expected_roots = {r for r, _ in append[pool]}
        # Initial active roots are additionally retained (genesis Sapling;
        # empty Orchard-family anchor before any appended history).
        expected_roots.add(consensus['genesis']['emptySaplingRoot'] if pool == 'sapling' else EMPTY_ACTION_ROOT)
        actual_roots = {k for k, _ in state['maps'][pool + 'Anchors']}
        equal(sorted(expected_roots), sorted(actual_roots), pool + ': exact branch-local anchor inventory')
    peaks = [entry for page in state['snapshot'][1:-1] if page['component'] == 'historyPeaks' for entry in page['entries']]
    equal(meta['history'] | {'peaks': peaks}, history.cache(), 'original retained history epoch')


def fork_identities(folder):
    return {f'fast{h}.raw': digest(folder / f'fast{h}.raw') for h in FORK}
 
 
def signature_identities(folder):
    return {p.name: digest(p) for p in sorted(folder.iterdir())}


def provenance(output, actors, profile, miner):
    metadata = dict(profile=digest(profile), prefixIndex=INDEX_SHA, sources={name: FILES[name] for name in
                    (ATTEMPTS, f'{FIXTURES}/initialize.jsonl', f'{FIXTURES}/h429.accepted.json')},
                    fork=fork_identities(output / 'fork'),
                    actors={k: {'path': str(p), 'sha256': digest(p)} for k, p in actors.items()},
                    miner=None if miner is None else {'path': str(miner), 'sha256': digest(miner)})
    signatures = output / SIGNATURE_FOLDER
    metadata['signatureControls'] = signature_identities(signatures)
    return metadata
 
 
def check_invocations(output, metadata, native_only):
    paths = {k: v['path'] for k, v in metadata['actors'].items()}
    roles = {'native', *(() if native_only else ('history', 'branch', 'sha', 'blake'))}
    require(set(paths) == roles, 'unexpected executable identity inventory')
    for exe in metadata['actors'].values():
        require(Path(exe['path']).is_absolute() and len(bytes.fromhex(exe['sha256'])) == 32, 'malformed executable identity')
    original = json.loads((output / 'native/argv.json').read_text())
    actor, mode, profile_option, profile, prefix_option, index, *flags = original
    equal([actor, mode, profile_option, prefix_option, flags],
          [paths['native'], '--primitives', '--profile', '--prefix-index', ['--without-sapling-batch', GUARD]],
          'actual scoped primitive invocation')
    require(Path(profile).is_absolute() and Path(profile).parts[-2:] == tuple(Path(PROFILE).parts)
            and Path(index).is_absolute() and Path(index).name == 'prefix.index.jsonl', 'foreign provider profile/index launch')
    equal(metadata['fork'], fork_identities(output / 'fork'), 'changed mined inputs')
    signatures = output / SIGNATURE_FOLDER
    equal(metadata['signatureControls'], signature_identities(signatures),
          'changed mined signature inputs')
    equal(metadata['prefixIndex'], INDEX_SHA, 'foreign configured prefix identity')
    equal(metadata['sources'], {name: FILES[name] for name in
             (ATTEMPTS, f'{FIXTURES}/initialize.jsonl', f'{FIXTURES}/h429.accepted.json')}, 'foreign original test inputs')
    if not native_only:
        for actor, expected in {
                'history': [paths['history'], paths['sha'], paths['blake'], *RUN_FLAGS, Path(index).with_name('initialize.jsonl').as_posix(),
                            '--note-tree', Path(index).with_name('residual-native').as_posix()],
                'branch': [paths['branch'], paths['sha'], paths['blake'], Path(index).with_name('residual-native').as_posix(),
                           Path(index).with_name('initialize.jsonl').as_posix(), 'local', '--local-sapling', '--local-ironwood']}.items():
            equal(json.loads((output / actor / 'argv.json').read_text()), expected, f'{actor} actual combined path')


def exercise(output, root, actors=None, *, timeout=None, native_only=False, miner=None):
    init, frames = load(output / 'inputs')
    profile = root / PROFILE
    equal(digest(profile), init['profileSha256'], 'selected profile')
    live = actors is not None
    index = output / 'prefix.index.jsonl'
    equal(digest(index), INDEX_SHA, 'pinned configured prefix index')
    initialization = output / 'initialize.jsonl'
    require(initialization.read_text() == wire(init), 'original initialization body')
    native_cli = None if not live else [actors['native'], '--primitives', '--profile', profile, '--prefix-index', index,
                                        '--without-sapling-batch', GUARD]
    signatures = output / SIGNATURE_FOLDER
    with Transcript(output / 'native', native_cli, timeout=timeout).open() as channel:
        replies, covered_calls = native(channel, profile, frames, poisons(frames, signatures), init, output / 'fork', miner)
    proof_poisons = ['wrong-revision-orchard', 'bad-mixed-proof', 'foreign-ironwood-proof']
    result = dict(status='ok', coveredProofCalls=covered_calls, freshResidualCandidates=sum(bool(rows(f)) for f in replies.values()),
                  scope='configured-original-byte-history' if not native_only else 'fresh-native-primitives-only',
                  forkInputs=fork_identities(output / 'fork'),
                  nativeSignatureRefusals=['binding-auth', 'spend-auth'], strictLengthRefusals=['short-ironwood-proof', 'long-ironwood-proof'])
    result['minedSignatureInputs'] = signature_identities(signatures)
    if native_only:
        return result
    gate = output / 'residual-native'
    equal(gate.read_text(), GATE, 'scoped child backend source')
    env = None if not live else {**environ, 'ZPOON_ACTION_GATE_LOG': str(output / 'native-operations.txt'),
                                'ZPOON_ACTION_NATIVE': str(actors['native']), 'LEAN_NUM_THREADS': '1'}
    history_cli = None if not live else [actors['history'], actors['sha'], actors['blake'], *RUN_FLAGS,
                                        initialization, '--note-tree', gate]
    branch_cli = None if not live else [actors['branch'], actors['sha'], actors['blake'], gate, initialization,
                                       'local', '--local-sapling', '--local-ironwood']
    with Transcript(output / 'history', history_cli, timeout=timeout, env=env).open() as channel:
        result['historical'] = historical(channel, frames, replies, init)
    with HistoricalTranscript(output / 'branch', branch_cli, timeout=timeout, env=env).open() as channel:
        cuts, trace = branch(channel, frames, replies, init)
    result['branch'] = {name: normalized(cut) if isinstance(cut, dict) and name not in SIGNATURE_CONTROLS else cut
                        for name, cut in cuts.items()}
    result['branchTrace'] = check_branch_trace(output / 'branch', trace, frames, replies)
    result['rejectedProofCases'] = proof_poisons
    operations = (output / 'native-operations.txt').read_text().splitlines()
    require(bool(operations) and set(operations) <= {'--script-primitive-lines', '--note-tree-lines', '--sapling-tree-lines'}, 'actor launched forbidden provider')
    return result


def check(root, packet, source, *, native_only=False):
    """Reconsume exact recorded requests/replies and all observed state comparisons."""
    del root
    packet, source = Path(packet), Path(source)
    metadata = json.loads((packet / 'identities.json').read_text())
    check_invocations(packet, metadata, native_only)
    equal(metadata['profile'], digest(source / PROFILE), 'foreign deployed original profile')
    result = exercise(packet, source, native_only=native_only)
    equal(logical_file(packet / 'observed.json'), result, 'recorded local Action result')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('inputs', 'prefix-index', 'native', 'output', 'history', 'branch', 'sha', 'blake', 'fork', 'mine'):
        parser.add_argument('--' + name, type=lambda s: Path(s).resolve())
    parser.add_argument('--signature-controls', type=lambda s: Path(s).resolve(),
                        help='directory containing the two pinned, commitment-correct signature controls')
    parser.add_argument('--native-only', action='store_true')
    parser.add_argument('--readback', type=lambda s: Path(s).resolve(),
                        help='check a detached run packet without executing native code')
    parser.add_argument('--timeout', type=int, default=600)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    if args.readback is not None:
        require(not any(getattr(args, name) for name in ('inputs', 'prefix_index', 'native', 'output', 'history',
                                                         'branch', 'sha', 'blake', 'fork', 'mine', 'signature_controls')),
                'readback takes no execution options')
        result = check(root, args.readback, root, native_only=args.native_only)
        print(wire(dict(status='checked', scope=result['scope'])), end='')
        return
    if not all(getattr(args, name) for name in ('inputs', 'prefix_index', 'native', 'output')):
        parser.error('execution requires --inputs, --prefix-index, --native and --output')
    if args.signature_controls is None:
        parser.error('specify --signature-controls with both commitment-correct mined negatives')
    if args.fork is None and args.mine is None:
        parser.error('specify --fork with retained mined inputs, or --mine with historical-nu5-fixture')
    names = ('native',) if args.native_only else ('native', 'history', 'branch', 'sha', 'blake')
    actors = {k: getattr(args, k) for k in names}
    if any(v is None for v in actors.values()):
        parser.error('full execution requires --history, --branch, --sha and --blake')
    out = args.output
    out.mkdir(parents=True)
    for name in (ATTEMPTS, f'{FIXTURES}/initialize.jsonl', f'{FIXTURES}/h429.accepted.json'):
        target = out / 'inputs' / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(args.inputs / name, target)
    init, _ = load(out / 'inputs')
    (out / 'initialize.jsonl').write_text(wire(init))
    shutil.copyfile(args.prefix_index, out / 'prefix.index.jsonl')
    if args.fork is not None:
        shutil.copytree(args.fork, out / 'fork')
    shutil.copytree(args.signature_controls, out / SIGNATURE_FOLDER)
    gate = out / 'residual-native'
    gate.write_text(GATE)
    gate.chmod(0o755)
    result = exercise(out, root, actors, timeout=args.timeout, native_only=args.native_only, miner=args.mine)
    metadata = provenance(out, actors, root / PROFILE, args.mine)
    check_invocations(out, metadata, args.native_only)
    (out / 'identities.json').write_text(wire(metadata))
    with (out / 'observed.json').open('wb') as stream:
        stream.writelines(iter_wire(result))
    print(wire(dict(status='ok', nativeOnly=args.native_only, coveredProofCalls=result['coveredProofCalls'])), end='')


if __name__ == '__main__':
    main()
