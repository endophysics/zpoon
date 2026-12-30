#!/usr/bin/env python3
"""Check historical authorization routes on the captured H420–426 suffix.

The workers accept only checked genesis, so replay the captured H1–419 bootstrap
once per worker session. Reuse both mined signature controls, the mined H421
proof control and the retained sibling; do not mine or build anything here.
"""

import argparse
from os import environ
from pathlib import Path
import subprocess
import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from ironwood_comparison_controls import (FLAGS, PURE_OK, SNAPSHOT, STATES, Wire, bind_mutation,
                                          causal_context, installed, negative_template, route, select, supply)
from ironwood_local_controls import (BOUNDARY, FIXTURES, FULL, GATE, GUARD, INDEX_SHA, NEW, PROFILE,
                                    SIGNATURE_CONTROLS, body, check_action_sites, check_mined_signature,
                                    digest, equal, frame_with, header, load_prefix, local_sites, mined_signature_controls, mutation,
                                    observe_original_state, only, raw, records, require, rows, sapling_sites,
                                    source, tip, wire)
from redpallas.primitive import verify
from utxo_provenance_reference import read_original
from work_reference import total_work

FULL_FLAG = '--local-action-authorization'
PROOF_FLAG = '--local-ironwood'
SIGNATURE_INVALID = 'local-action-signature-invalid'
PROOF_INVALID = 'local-ironwood-invalid'
LAST = 426
HEIGHTS = range(BOUNDARY, LAST + 1)
SAPLING = 6
PROOF_NEGATIVE_SHA = 'a728562d3b51165345ab573bda1541831a83c6f01d1b9f11518910b5943a47ec'


def replace_source(template, data):
    return template | {'request': template['request'] | dict(sourceHex=data.hex(), limit=len(data))}


def original_jobs(frame):
    return [r['job'] for r in rows(frame)]


def signature_substitution(originals):
    # Exercise the adapter with an authentic signature, not just malformed
    # encoding. The source signs H422 under a different key and common
    # message; the destination still requires SpendAuth with spends disabled.
    a, b = originals['h422'], originals['h420']
    left, right = source(a)[1, 'orchard'], source(b)[0, 'ironwood']
    require(not right['flags']['value'] & 1, 'H420 covers SpendAuth with spends disabled')
    origin, destination = (only(rows(f), kind)['actionAuthorization'] for f, kind in ((a, 11), (b, 15)))
    key, wrong_key = (bytes.fromhex(bundle['actions'][0]['rk']['wireHex']) for bundle in (left, right))
    message, wrong_message = (bytes.fromhex(item['sighash']) for item in (origin, destination))
    signature = bytes.fromhex(left['actions'][0]['spendAuthSig']['wireHex'])
    require(key != wrong_key and message != wrong_message, 'distinct original keys and messages')
    checks = [(key, message), (wrong_key, message), (key, wrong_message), (wrong_key, wrong_message)]
    equal([verify('spendAuth', k, m, signature) for k, m in checks] + [verify('binding', key, message, signature)],
          [True, False, False, False, False], 'reference distinguishes the genuine signature from key/message/role mismatches')
    return mutation(originals, 420, 0, 'ironwood', 'spend', 'foreign-key-message', replace=signature, action=0)


def prepare(run, proof_negative, profile, last):
    init, originals = load_prefix(run / 'inputs', last)
    equal(digest(profile), init['profileSha256'], 'original consensus profile')
    equal(digest(run / 'prefix.index.jsonl'), INDEX_SHA, 'original configured prefix index')
    equal(digest(proof_negative), PROOF_NEGATIVE_SHA, 'original mined proof control')
    return init, originals, proof_negative.read_bytes()


def prepare_full(run, originals, proof):
    good = originals['h421']
    proof, _, _ = bind_mutation(good, negative_template(good), proof)
    signed = mined_signature_controls(originals, run / 'signature-controls')
    negatives = {name: frame for name, (_, frame) in signed.items()}
    negatives.update(proof=proof, foreign=signature_substitution(originals))

    for height, wanted in {
        420: [(0, 'ironwood', 6, 1)],
        422: [(1, 'orchard', 5, 2)],
        424: [(1, 'orchard', 6, 2), (1, 'ironwood', 6, 1)],
        426: [(1, 'ironwood', 6, 1)],
    }.items():
        frame = originals[f'h{height}']
        bundles = source(frame)
        sites = [(j['txIndex'], FULL[j['kind']][0], r['actionAuthorization']['format'])
                 for r in rows(frame) if (j := r['job'])['kind'] in FULL]
        equal([(tx, pool, version, len(bundles[tx, pool]['actions'])) for tx, pool, version in sites],
              wanted, f'H{height} original wire version, pool, and ordered row coverage')
    require(any(j['kind'] == SAPLING for j in original_jobs(originals['h426'])), 'joint H426 Sapling scope')

    parents = tip(originals['h419'])
    fork = {}
    for h in HEIGHTS:
        f = originals[f'h{h}']
        data = (run / 'fork' / f'fast{h}.raw').read_bytes()
        block = read_original(data)
        equal(block.parent_hash, parents, f'fast{h} original fork ancestry')
        require(body(data) == body(raw(f)), f'fast{h} genuine signed transaction bodies')
        require(block.block_hash != tip(f), f'fast{h} must be a distinct occurrence')
        fork[h] = replace_source(f | {'request': f['request'] | {'id': f'fast{h}'}}, data)
        parents = block.block_hash
    return negatives, fork


def bound_jobs(original, frame, history=None):
    ident = read_original(raw(frame))
    jobs = [job | dict(parentHash=ident.parent_hash, blockHash=ident.block_hash, rawSha256=ident.raw_sha256)
            for job in original_jobs(original)]
    if history is not None:
        for job in jobs:
            if job['history'] is not None:
                job['history'] = history
    return jobs


def removed(job):
    return job['kind'] == SAPLING or (job['height'] >= BOUNDARY and job['kind'] in FULL)


def forbid_authorization(jobs):
    require(not any(removed(j) or j['kind'] in NEW for j in jobs),
            'disabled native Action proof/signature or Sapling batch job requested in full-local session')


def native_residual(channel, init, originals, negatives, fork, reference):
    def ask(command, **fields):
        if command == 'execute':
            forbid_authorization(fields['jobs'])
        reply = channel.ask(dict(schemaVersion=2, command=command, **fields))
        equal(reply['coveredProofCalls'], 0, 'guarded provider did not enter the covered proof verifier')
        equal(reply['schemaVersion'], 2, 'selected native transport schema')
        return reply

    def deliver(frame, jobs):
        residual = [job for job in jobs if not removed(job)]
        block = read_original(raw(frame))
        projected = ask('project', rawBlock=raw(frame).hex())
        equal([projected['outcome'], projected['block']['hash'], projected['block']['rawSha256']],
              ['ok', block.block_hash, block.raw_sha256], 'provider projected the same original candidate')
        reply = ask('execute', jobs=residual)
        equal(reply['outcome'], 'ok', 'guarded primitive execution')
        receipts = reply['receipts']
        equal([r['job'] for r in receipts], residual, 'unaltered residual order and source identity')
        require(all(r['ok'] for r in receipts), 'independent primitive refused the selected control')
        return frame_with(frame, receipts)

    hello = ask('hello')
    equal([hello['outcome'], hello['profileId'], hello['profileSha256']],
          ['ok', init['profileId'], init['profileSha256']], 'guarded native provider profile')
    healthy, alternative, bad = {}, {}, {}
    older = originals['h415']
    old = only(rows(deliver(older, original_jobs(older))), 11)
    equal([old['proofs'], old['actionAuthorization']['revision']], [1, 'fixedPostNu62'],
          'older original Orchard remains natively verified')
    history = None
    for h in HEIGHTS:
        original = originals[f'h{h}']
        healthy[h] = deliver(original, original_jobs(original))
        if h in (420, 421):
            equal(rows(healthy[h]), [r for r in rows(reference[h - BOUNDARY]) if not removed(r['job'])],
                  f'H{h} independent provider agrees on every remaining verdict')
        f = fork[h]
        alternative[h] = deliver(f, bound_jobs(original, f, history))
        history = only(rows(alternative[h]), 9)['history']
    for label, h in [('binding-auth', 420), ('foreign', 420), ('proof', 421), ('spend-auth', 424)]:
        original, candidate = originals[f'h{h}'], negatives[label]
        plans = bound_jobs(original, candidate)
        checked = deliver(candidate, plans)
        if label in SIGNATURE_CONTROLS:
            _, tx, kind, _ = SIGNATURE_CONTROLS[label]
            combined = next(j for j in plans if j['txIndex'] == tx and FULL.get(j['kind'], (None, None))[1] == kind)
            check_mined_signature(original, checked, combined | {'kind': kind})
        bad[label] = checked
    equal(ask('close')['outcome'], 'closed', 'remaining provider closed')
    return healthy, alternative, bad


def exact_full_sites(original, frame, jobs, reply):
    equal(reply['ironwoodProofMode'], FULL_FLAG[2:], 'full Action authorization selected')
    equal(reply['saplingProofMode'], 'local-sapling', 'joint local Sapling selected')
    residual = [j for j in jobs if not removed(j)]
    forbid_authorization(reply['receiptJobs'])
    equal(reply['receiptJobs'], residual, 'worker requested every remaining job in original order')
    action = [j for j in jobs if j['height'] >= BOUNDARY and j['kind'] in FULL]
    check_action_sites(frame, reply['localAction'], original, action, signaturePolicy='local-redpallas')
    sapling_sites(frame, original, reply['localSapling'])


def historical(channel, init, originals, healthy, bad):
    first = channel.ask()
    equal(first['initialization']['outcome'], 'initialized', 'historical checked genesis')
    equal(first['installed']['tip'], init['block']['hash'], 'historical original genesis identity')
    previous, seen = first, {}
    issuance = 0

    def submit(frame, trace=True):
        nonlocal issuance
        issuance += 1
        request = frame['request'] | {'job': issuance}
        reply = channel.ask(frame | {'request': request}, retain=trace)
        equal([reply['request'], reply['receivedAt'], reply['before']],
              [request, frame['receivedAt'], previous['installed']], 'historical original and parent ownership')
        return reply

    for h in range(1, BOUNDARY):
        original = originals[f'h{h}']
        frame = frame_with(original, [r for r in rows(original) if not removed(r['job'])])
        reply = submit(frame, trace=h == 415)
        equal(reply['status'], 'ok', f'captured historical bootstrap H{h}')
        installed(reply, frame)
        if h == 415:
            exact_full_sites(original, frame, original_jobs(original), reply)
        previous = reply

    controls = {
        420: [('binding-auth', 'signature-invalid', SIGNATURE_INVALID,
               dict(txIndex=0, pool='ironwood', role='binding', ordinal=None)),
              ('foreign', 'signature-invalid', SIGNATURE_INVALID,
               dict(txIndex=0, pool='ironwood', role='spend-auth', ordinal=0))],
        421: [('proof', 'proof-invalid', PROOF_INVALID, dict(txIndex=1, pool='ironwood'))],
        424: [('spend-auth', 'signature-invalid', SIGNATURE_INVALID,
               dict(txIndex=1, pool='orchard', role='spend-auth', ordinal=1))],
    }
    for h in HEIGHTS:
        original = originals[f'h{h}']
        if h in controls:
            before = channel.ask(SNAPSHOT)
            for label, kind, code, detail in controls[h]:
                # The mined negative has a correct commitment. The additional
                # cross-key/message substitution is not re-mined: demand the
                # precise *authorization* refusal, not a later commitment error.
                frame = bad[label]
                reply = submit(frame)
                equal([reply['status'], reply['kind'], reply['code'], reply['detail'], reply['retained'], reply['localAction']],
                      ['refused', kind, code, detail, True, []], label + ': exact local refusal')
                equal(reply['receiptJobs'], original_jobs(frame), label + ': refusal on the residual schedule')
                equal(channel.ask(SNAPSHOT), before, label + ': complete installed state unchanged')
        frame = healthy[h]
        reply = submit(frame)
        equal([reply['status'], reply['preparedJobs'], reply['pureFinish']],
              ['ok', original_jobs(original), PURE_OK], f'H{h} staged/pure healthy continuation')
        installed(reply, original)
        exact_full_sites(original, frame, original_jobs(original), reply)
        seen[h] = {k: reply[k] for k in ('installed', 'modern')}
        previous = reply
    return seen


def native_signature_receipt(channel, frame):
    block = causal_context('h420', frame)
    projected = channel.ask(dict(schemaVersion=2, command='project', rawBlock=raw(frame).hex()))
    equal([projected['schemaVersion'], projected['outcome'],
           select(projected['block'], ('hash', 'parentHash', 'rawSha256'))],
          [2, 'ok', dict(hash=block.block_hash, parentHash=block.parent_hash, rawSha256=block.raw_sha256)],
          'native signature request uses the exact original H420')
    job = only(rows(frame), 15)['job'] | {'kind': FULL[15][1]}
    reply = channel.ask(dict(schemaVersion=2, command='execute', jobs=[job]))
    equal([reply['schemaVersion'], reply['outcome']], [2, 'ok'], 'native signature-only execution')
    receipt, = reply['receipts']
    equal(select(receipt, ('job', 'ok', 'code', 'proofs', 'spendSignatures', 'bindingSignatures')),
          dict(job=job, ok=True, code='ok', proofs=0, spendSignatures=1, bindingSignatures=1),
          'H420 genuine native SpendAuth and Binding receipt without a proof verdict')
    require('actionAuthorization' not in receipt, 'signature-only reply carried combined authorization')
    return receipt


def reference_step(channel, frame, parent, status='ok', *, retain=True):
    reply = channel.ask(frame, retain=retain)
    equal(select(reply, ('provider', 'request', 'receivedAt', 'status', 'before')),
          dict(provider='lean-staged', request=frame['request'], receivedAt=frame['receivedAt'],
               status=status, before=parent['installed']), 'causal reply to original worker request')
    if status == 'ok':
        installed(reply, frame)
    return reply


def reference_prefix(channel, init, originals, mode):
    start = channel.ask()
    if mode == PROOF_FLAG[2:]:
        equal(start['ironwoodProofMode'], mode, 'proof-only authorization selected')
        route({k: v for k, v in start.items() if k != 'ironwoodProofMode'}, 'default')
    else:
        route(start, mode)
    equal([start['initialization']['outcome'], start['installed']['height'], start['installed']['tip']],
          ['initialized', 0, init['block']['hash']], 'checked original genesis')
    previous = start
    for h in range(1, BOUNDARY):
        frame = originals[f'h{h}']
        reply = reference_step(channel, frame, previous, retain=False)
        if mode != 'default':
            equal([reply['receiptJobs'], reply['localAction']], [original_jobs(frame), []],
                  f'{mode} preserves native authorization in the captured bootstrap H{h}')
        previous = reply
    return previous


def native_default(channel, init, originals, reference):
    parent = reference_prefix(channel, init, originals, 'default')
    first, healthy, refused, _ = reference
    at420 = reference_step(channel, first, parent)
    route(at420, 'default')
    equal([at420['preparedJobs'], at420['pureFinish']], [original_jobs(first), PURE_OK],
          'default H420 consumed the genuine combined native schedule')
    cut = channel.ask(SNAPSHOT)
    equal(cut['modern'], at420['modern'], 'published H420 parent')

    rejection = reference_step(channel, refused, at420, 'refused')
    route(rejection, 'default')
    equal(rejection['preparedJobs'], bound_jobs(originals['h421'], refused), 'exact H421 native refusal schedule')
    equal(select(rejection, ('kind', 'code', 'retained', 'pureFinish')),
          dict(kind='complete', code='historical-receipts', retained=True, pureFinish=dict(status='staged-refused')),
          'real H421 native refusal')
    equal([select(rejection, STATES), channel.ask(SNAPSHOT)], [select(at420, STATES), cut],
          'native refusal retained the complete H420 parent')

    # A refused candidate consumes a transport job, not a chain height.
    healthy = healthy | {'request': healthy['request'] | {'job': BOUNDARY + 2}}
    continued = reference_step(channel, healthy, at420)
    route(continued, 'default')
    equal([continued['preparedJobs'], continued['pureFinish']], [original_jobs(healthy), PURE_OK],
          'default H421 healthy continuation consumed the genuine native schedule')
    equal(channel.ask(SNAPSHOT)['modern'], continued['modern'], 'published healthy continuation')
    return at420, continued['modern']['tip']


def proof_only(channel, init, originals, first, signature, at420):
    parent = reference_prefix(channel, init, originals, PROOF_FLAG[2:])
    frame = frame_with(first, [signature if r['job']['kind'] == 15 else r for r in rows(first)])
    reply = reference_step(channel, frame, parent)
    equal([reply['ironwoodProofMode'], reply['preparedJobs'], reply['receiptJobs'], reply['pureFinish']],
          [PROOF_FLAG[2:], original_jobs(first), original_jobs(frame), PURE_OK],
          'proof-only H420 computed the local proof and retained the genuine native signatures')
    local_sites(frame, reply['localAction'], first)
    equal(select(reply, STATES), select(at420, STATES), 'proof-only and native authorization installed the same H420')
    return reply['modern']['tip']


def comparison(channel, init, originals, reference, full):
    reference_prefix(channel, init, originals, 'compare')

    def submit(frame, job, status):
        reply = channel.ask(frame | {'request': frame['request'] | {'job': job}})
        route(reply, 'compare')
        equal([reply['status'], reply['receiptJobs']], [status, reply['preparedJobs']],
              'comparison still requires the original native schedule')
        return reply

    first, healthy, native_refusal, deliberate_disagreement = reference
    for h, candidate, job in [(420, first, 420), (421, healthy, 423)]:
        if h == 421:
            before = channel.ask(SNAPSHOT)
            real = submit(native_refusal, 421, 'refused')
            equal([real['kind'], real['code']], ['complete', 'historical-receipts'], 'real native negative')
            equal(channel.ask(SNAPSHOT), before, 'native refusal keeps the installed cut')
            # This existing negative control attaches the genuine positive reply
            # under the negative candidate's outer job identity only. It must
            # disagree, not produce a preferred or accepted result.
            fault = submit(deliberate_disagreement, 422, 'refused')
            equal([fault['kind'], fault['code'], fault['detail'], fault['retained'], fault['localAction']],
                  ['disagreement', 'compare-ironwood-disagreement', dict(txIndex=1, pool='ironwood'), True, []],
                  'comparison fault did not bypass the rejecting local proof')
            equal(channel.ask(SNAPSHOT), before, 'comparison disagreement keeps the installed cut')
        reply = submit(candidate, job, 'ok')
        equal([reply['pureFinish'], {k: reply[k] for k in ('installed', 'modern')}],
              [PURE_OK, full[h]], 'comparison continuation agrees with full-local installed state')
        originals_at_h = originals[f'h{h}']
        check_action_sites(candidate, reply['localAction'], originals_at_h,
                           [j for j in original_jobs(candidate) if j['kind'] in FULL],
                           nativeComparison='matched-postnu63-action-proof')


def retained(channel, init, originals, healthy, alternative, bad):
    state = channel.ask()
    equal([state['status'], state['height'], state['tip']], ['initialized', 0, init['block']['hash']], 'branch genesis')
    trace = {}
    for h in range(1, BOUNDARY):
        f = originals[f'h{h}']
        frame = frame_with(f, [r for r in rows(f) if not removed(r['job'])])
        state = channel.ask(dict(op='advance', generation=state['generation'], observe=False, blocks=[frame]), retain=h == 415)
        equal([state['status'], state['height'], state['tip']], ['ok', h, tip(f)], f'retained original bootstrap H{h}')
        if h == 415:
            trace[state['generation']] = f, frame, original_jobs(f)

    state = state | {'revision': 0}

    def issue(op, status, *, observe=False, **fields):
        nonlocal state
        state = channel.ask(dict(op=op, generation=state['generation'], revision=state['revision'],
                                 observe=observe, **fields))
        equal(state['status'], status, op + ': retained lifecycle disposition')
        return state

    issue('workOpen', 'checked', profile=init['profileId'], digest=init['profileSha256'], genesis=init['block']['hash'],
          policy=dict(anchor='research', retainedFrom=0, maxUndo=None))

    def receive(frame, parent, status='checked'):
        pending = issue('workReceive', 'pending', parent=parent, sourceHex=frame['request']['sourceHex'],
                        receivedAt=frame['receivedAt'])
        rank = pending['rank']
        return rank, issue('workCheck', status, rank=rank, block=frame, budget=1, observe=status != 'checked')

    def select(rank):
        picked = issue('workPlan', 'checked', observe=True)
        equal(picked['rank'], rank, 'greatest work selected the competing original occurrence')
        equal(picked['progress'], 0, 'planning did not publish')
        best = next(t for t in picked['checked'] if t['rank'] == rank)
        equal(best['cut'], BOUNDARY - 1, 'common native prefix kept rather than relabelled')
        expected = max(int(t['work']) for t in picked['checked'] if t['status'] == 'checked')
        equal(int(best['work']), expected, 'greatest eligible retained work')
        return picked, best

    def publish(rank, path):
        picked, best = select(rank)
        out = issue('workPublish', 'published', owner=[picked['generation'], picked['revision']],
                    budget=len(path), observe=True)
        equal([out['progress'], out['tip'], out['work']], [len(path), tip(path[-1][1]), best['work']],
              'actual returned publication from the complete fresh recheck')
        for ordinal, item in enumerate(path, out['generation'] - len(path) + 1):
            trace[ordinal] = item
        return out

    good = healthy[420]
    old = originals['h420']
    rank, checked = receive(good, 0)
    ref = old, good, original_jobs(old)
    trace[checked['generation']] = ref
    active = publish(rank, [ref])
    for name, parent, reason in [('proof', rank, PROOF_INVALID), ('binding-auth', 0, SIGNATURE_INVALID)]:
        _, refusal = receive(bad[name], parent, status='rejected')
        equal([refusal['failure'], refusal['tip'], refusal['state']],
              [dict(stage='finish', reason=reason), active['tip'], active['state']],
              f'{name} refusal retains the installed branch and its complete state')

    path, parent, history = [], 0, None
    for h in HEIGHTS:
        old, nxt = originals[f'h{h}'], alternative[h]
        jobs = bound_jobs(old, nxt, history)
        parent, checked = receive(nxt, parent)
        item = old, nxt, jobs
        path.append(item)
        trace[checked['generation']] = item
        history = only(rows(nxt), 9)['history']
    picked, _ = select(parent)
    stopped = issue('workPublish', 'blocked', owner=[picked['generation'], picked['revision']],
                    budget=1, observe=True)
    equal([stopped['progress'], stopped['tip'], stopped['state']], [1, active['tip'], active['state']],
          'incomplete fresh replacement cannot publish even its successfully rechecked first edge')
    trace[picked['generation'] + 1] = path[0]
    replaced = publish(parent, path)
    expected = total_work([header(raw(f)).bits for _, f, _ in path]) - total_work([header(raw(good)).bits])
    equal(int(replaced['work']) - int(active['work']), expected, 'independent source header work delta')
    equal(replaced['height'], LAST, 'selected joint-local tip height')
    observe_original_state(replaced['state'], init,
                           [*(originals[f'h{h}'] for h in range(1, BOUNDARY)), *(f for _, f, _ in path)])
    for pool in ('sapling', 'orchard', 'ironwood'):
        require(replaced['state']['maps'][pool + 'Nullifiers'], f'nonempty installed {pool} state')
    return trace, replaced['tip']


def check_trace(path, expected):
    seen = set()
    for row in records(path):
        issuance = row.get('issued')
        if issuance not in expected:
            require(issuance is None or row['height'] < BOUNDARY, 'unexpected successful retained authorization')
            continue
        require(issuance not in seen, 'duplicate retained authorization occurrence')
        seen.add(issuance)
        original, frame, jobs = expected[issuance]
        equal([row['height'], row['finished']], [jobs[0]['height'], True], 'retained authorization trace owner')
        exact_full_sites(original, frame, jobs, row)
    equal(sorted(seen), sorted(expected), 'every checked and freshly rechecked retained occurrence observed')


def exercise(args, init, originals, proof, full_fixtures):
    out = args.output
    out.mkdir(parents=True)
    gate = out / 'residual-native'
    gate.write_text(GATE)
    gate.chmod(0o755)
    operations = out / 'native-operations.txt'
    env = {**environ, 'ZPOON_ACTION_NATIVE': str(args.native), 'ZPOON_ACTION_GATE_LOG': str(operations),
           'LEAN_NUM_THREADS': '1'}
    initialization = args.local_action_run / 'inputs' / FIXTURES / 'initialize.jsonl'
    native = [str(x) for x in (args.native, '--primitives', '--profile', args.profile,
                              '--prefix-index', args.local_action_run / 'prefix.index.jsonl')]
    history = [str(x) for x in (args.history, args.sha, args.blake)]
    tail = [*FLAGS, str(initialization), '--note-tree', str(gate)]

    def wire_session(label, command):
        return Wire(out / label, command, env=env, timeout=args.timeout).open()

    if full_fixtures is not None:
        branch = [str(x) for x in (args.branch, args.sha, args.blake, gate, initialization, 'local')]
        missing = str(out / 'must-not-open')
        incompatible = (FULL_FLAG, PROOF_FLAG, '--compare-ironwood')
        for command, extras, rest in [
            ([history[0], missing, missing], (*incompatible, '--redpallas-history'), [*FLAGS, missing, '--note-tree', missing]),
            ([branch[0], missing, missing, missing, missing, 'local'], incompatible, []),
        ]:
            for flag in extras:
                done = subprocess.run([*command, FULL_FLAG, flag, *rest], capture_output=True, input=b'', env=env, timeout=10)
                equal([done.returncode, len(done.stdout)], [2, 0], flag + ': conflicting selection refused before dispatch')
        require(not operations.exists(), 'a conflicting selection dispatched a native operation')

    with wire_session('native-reference', native) as channel:
        signature = native_signature_receipt(channel, originals['h420'])
        reference = supply(channel, None, init, originals['h420'], originals['h421'], lambda *_: proof)
    with wire_session('historical-default', [*history, *tail]) as channel:
        at420, default_tip = native_default(channel, init, originals, reference)
    with wire_session('historical-proof-only', [*history, PROOF_FLAG, *tail]) as channel:
        proof_only_tip = proof_only(channel, init, originals, reference[0], signature, at420)
    result = dict(status='ok', defaultTip=default_tip, proofOnlyTip=proof_only_tip)

    if full_fixtures is not None:
        negatives, fork = full_fixtures
        with wire_session('native-residual', [*native, '--without-sapling-batch', GUARD]) as channel:
            healthy, alternative, bad = native_residual(channel, init, originals, negatives, fork, reference)
        with wire_session('historical-full', [*history, '--local-sapling', FULL_FLAG, *tail]) as channel:
            full = historical(channel, init, originals, healthy, bad)
        with wire_session('historical-compare', [*history, '--compare-ironwood', *tail]) as channel:
            comparison(channel, init, originals, reference, full)
        with wire_session('retained-full', [*branch, '--local-sapling', FULL_FLAG]) as channel:
            trace, retained_tip = retained(channel, init, originals, healthy, alternative, bad)
        check_trace(out / 'retained-full' / 'stderr', trace)
        result.update(historicalTip=full[LAST]['modern']['tip'], retainedTip=retained_tip)
    ops = set(operations.read_text().splitlines())
    require(ops and ops <= {'--script-primitive-lines', '--note-tree-lines', '--sapling-tree-lines'},
            'worker child provider made an out-of-scope request')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('history', 'branch', 'sha', 'blake', 'native', 'output', 'profile'):
        parser.add_argument('--' + name, type=lambda s: Path(s).resolve())
    for name in ('local-action-run', 'proof-negative'):
        parser.add_argument('--' + name, required=True, type=lambda s: Path(s).resolve())
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument('--prepare-only', action='store_true', help='check the captured original-byte inputs without launching any actors')
    scope.add_argument('--default-and-proof-only', action='store_true',
                       help='run only the default/native H420–421 and --local-ironwood H420 scenarios')
    parser.add_argument('--timeout', type=int, default=900, help='per-process bound in seconds')
    args = parser.parse_args()
    args.profile = args.profile or Path(__file__).resolve().parents[1] / PROFILE
    if not args.prepare_only:
        if not all((args.history, args.sha, args.blake, args.native, args.output)):
            parser.error('execution needs --history --sha --blake --native --output')
        if not args.default_and_proof_only and args.branch is None:
            parser.error('full execution also needs --branch')
    last = BOUNDARY + 1 if args.default_and_proof_only else LAST
    init, originals, proof = prepare(args.local_action_run, args.proof_negative, args.profile, last)
    full_fixtures = None if args.default_and_proof_only else prepare_full(args.local_action_run, originals, proof)
    if args.prepare_only:
        negatives, _ = full_fixtures
        print(wire(dict(status='prepared', prefix=BOUNDARY - 1, last=LAST, negatives=sorted(negatives))), end='')
    else:
        print(wire(exercise(args, init, originals, proof, full_fixtures)), end='')


if __name__ == '__main__':
    main()
