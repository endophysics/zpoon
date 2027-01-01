#!/usr/bin/env python3
"""Stage and exercise compact Orchard V2 controls from the retained v7-local legacy tape.

The component cases are not a new block corpus. The altered candidates only
exercise preparation/recovery: Orchard ciphertext is signed, so neither
changing it nor transplanting an Action preserves block authorization.
The recovery runs stop at H110; the standalone residual control stops at H4.
"""

import argparse
from hashlib import blake2b, sha256
from itertools import islice
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from branch_sessions import HistoricalTranscript, encode, local_validator_candidate, local_validator_init
from historical_nu6_evidence import claim_value, ordinary_fees
from historical_reports import checked_attempts
from ironwood_comparison_controls import Wire
from ironwood_recovery_reference import Q, R, _decrypt, _encode, _mul, _point
from mixed_block_context import _rooted_component, _transparent_end
from mixed_block_reference import evaluate
from monetary_cases import model_block_subsidy, model_funding_obligations, model_match_direct_payments
from report_transport import identical, require
from utxo_provenance_reference import read_original
from v5_cases import parse_v5
from work_reference import work as header_work

ACTIVATION, FIXED, CUTOFF, LAST = 108, 412, 420, 110
WINDOW = 28  # 17-target window plus the older 11-block median at H108/H412/H420.
RECOVERY = 14


def same(got, expected, label):
    require(identical(got, expected), label)


def receipts(frame):
    return frame['finalize']['receipts']


def one(rows, kind, tx=0):
    row, = (r for r in rows if (r['job']['kind'], r['job']['txIndex']) == (kind, tx))
    require(row['ok'] is True and row['code'] == 'ok', 'unsuccessful selected comparison receipt')
    return row


def raw(frame):
    return bytes.fromhex(frame['request']['sourceHex'])


def with_receipts(frame, rows):
    return frame | {'finalize': frame['finalize'] | {'receipts': rows}}


def load_init(archive):
    return json.loads((archive / 'initialize.jsonl').read_text())


def originals(archive, stop):
    with (archive / 'advance.jsonl').open() as stream:
        for h in range(1, stop + 1):
            row = json.loads(next(stream))
            frame, = row['blocks']
            require(row['op'] == 'advance' and row['generation'] == h - 1 and
                    one(receipts(frame), 0)['job']['height'] == h, f'H{h}: unordered original tape')
            yield frame


def original(frame, height, init):
    data = raw(frame)
    source = read_original(data)
    want = dict(height=height, parentHash=source.parent_hash, blockHash=source.block_hash,
                profileSha256=init['profileSha256'], rawSha256=source.raw_sha256)
    require(all(r['ok'] and all(r['job'][k] == v for k, v in want.items()) for r in receipts(frame)),
            f'H{height}: receipts not bound to original')
    return data, source


def coinbase(data, block):
    tx = block.transactions[0]
    require(tx.coinbase and tx.format == 'v5', 'expected V5 transaction zero coinbase')
    view = parse_v5(data, *tx.interval)
    require(view['stop'] == tx.interval[1], 'nonexact V5 coinbase extent')
    return view


def plaintext(action, index):
    """Independent seed/AEAD readback, not a Sinsemilla commitment oracle."""
    cv, rho, cmx, epk = action[:32], action[32:64], action[96:128], action[128:160]
    require(int.from_bytes(rho, 'little') < Q and int.from_bytes(cmx, 'little') < Q, 'noncanonical field')
    ock = blake2b(bytes(32) + cv + cmx + epk, person=b'Zcash_Orchardock', digest_size=32).digest()
    out = _decrypt(ock, action[740:820])
    pkd, esk = out[:32], int.from_bytes(out[32:], 'little')
    require(0 < esk < R, 'noncanonical outgoing scalar')
    shared = _encode(_mul(esk, _point(pkd)))
    key = blake2b(shared + epk, person=b'Zcash_OrchardKDF', digest_size=32).digest()
    note = _decrypt(key, action[160:740])
    require(len(note) == 564 and note[0] == 2, 'not a complete Orchard V2 plaintext')
    def expand(domain):
        return blake2b(note[20:52] + domain + rho, person=b'Zcash_ExpandSeed', digest_size=64).digest()
    require(int.from_bytes(expand(b'\x04'), 'little') % R == esk, 'mismatched seed-derived ephemeral scalar')
    return dict(outputIndex=index, recipient=(note[1:12] + pkd).hex(),
                value=int.from_bytes(note[12:20], 'little'), plaintextVersion=2), note.hex(), expand(b'\x05').hex()


def source_notes(data, actions):
    rows = []
    for index, action in enumerate(actions):
        lo, hi = action['location']
        output, note, rcm = plaintext(data[lo:hi], index)
        rows.append(dict(output=output, plaintext=note, rcmExpand=rcm, actionSpan=[lo, hi],
                         encryptedSpan=action['encryptedCiphertext']['location'],
                         outgoingSpan=action['outCiphertext']['location']))
    return rows


def components(archive, output):
    output.mkdir(parents=True, exist_ok=True)
    init = load_init(archive)
    same([init['consensus']['activations'][k] for k in ('nu5', 'nu6_2', 'nu6_3')],
         [ACTIVATION, FIXED, CUTOFF], 'unexpected source deployment')
    (output / 'initialize.jsonl').write_bytes(encode(local_validator_init(init)))
    genesis = bytes.fromhex(init['consensus']['genesis']['rawHex'])
    same(sha256(genesis).hexdigest(), init['consensus']['genesis']['rawSha256'], 'original genesis digest')
    (output / 'genesis.raw').write_bytes(genesis)
    selected = (ACTIVATION, FIXED, CUTOFF)
    windows = {h: [] for h in selected}
    frames = {}
    for h, frame in enumerate(originals(archive, CUTOFF), 1):
        for target in selected:
            if target - WINDOW <= h < target:
                rec = one(receipts(frame), 0)['job']
                data = raw(frame)
                windows[target].append(dict(hash=rec['blockHash'], parent=rec['parentHash'],
                                            time=int.from_bytes(data[100:104], 'little'),
                                            bits=int.from_bytes(data[104:108], 'little')))
            elif h == target:
                frames[h] = frame
    cases, donor = [], {}

    def write(label, data, height, expected, **fields):
        path = output / f'{label}.raw'
        path.write_bytes(data)
        lineage = windows[height]
        require(len(lineage) == WINDOW and all(b['parent'] == a['hash'] for a, b in zip(lineage, lineage[1:])),
                f'H{height}: nonconsecutive parent headers')
        same(data[4:36][::-1].hex(), lineage[-1]['hash'], f'H{height}: component parent')
        cases.append(dict(label=label, path=path.name, height=height, headers=lineage,
                          receivedAt=frames[height]['receivedAt'], rawSha256=sha256(data).hexdigest(),
                          expected=expected, **fields))

    for h, label, revision in ((ACTIVATION, 'h108-original', 'insecurePreNu62'),
                                (FIXED, 'h412-fixed', 'fixedPostNu62')):
        data, block = original(frames[h], h, init)
        view = coinbase(data, block)
        bundle = view['orchard']
        require(bundle['flags']['value'] == 2 and len(bundle['actions']) == 1, 'archived output-only Orchard bundle differs')
        notes = source_notes(data, bundle['actions'])
        native = one(receipts(frames[h]), RECOVERY)['recoveredOutputs']
        same([row['output'] for row in notes], native, f'H{h}: AEAD and archived native recovery disagree')
        same(one(receipts(frames[h]), 11)['actionAuthorization']['revision'], revision, f'H{h}: native circuit revision')
        require(native[0]['value'] > 0, f'H{h}: no nonzero recovery')
        write(label, data, h, 'ok', notes=notes, revision=revision)
        donor[h] = data, view

    data, view = donor[ACTIVATION]
    other, other_view = donor[FIXED]
    bundle = view['orchard']
    other_action, = other_view['orchard']['actions']
    action, = bundle['actions']
    begin, stop = action['location']
    count, end = bundle['actionCount']['location']
    same(end, begin, 'Action inventory start')
    sig_start = action['spendAuthSig']['location'][0]
    s, e = other_action['spendAuthSig']['location']
    # The donor Action has a genuine independently authenticated note but is
    # not authorized at H108 by either archived proof. Retain the single-action
    # proof only as opaque pre-NU6.2 framing; never submit it to acceptance.
    a, b = other_action['location']
    joined = (data[:count] + b'\x02' + data[begin:stop] + other[a:b] + data[stop:sig_start + 64]
              + other[s:e] + data[sig_start + 64:])
    parent_root = one(receipts(frames[ACTIVATION]), 13)['job']['history']['root']

    def rooted(label, candidate, root):
        request, _ = _rooted_component(label, candidate, root, job=1)
        return bytes.fromhex(request['sourceHex'])

    joined = rooted('two-actions', joined, parent_root)
    two = coinbase(joined, read_original(joined))['orchard']['actions']
    notes = source_notes(joined, two)
    require(len(notes) == 2 and notes[0]['output']['recipient'] != notes[1]['output']['recipient'],
            'different valid Actions must occupy both source positions')
    write('h108-two-actions.component', joined, ACTIVATION, 'ok', notes=notes, revision='insecurePreNu62')
    bad = bytearray(joined)
    bad[two[1]['outCiphertext']['location'][1] - 1] ^= 1
    write('h108-two-actions-bad.component', rooted('second-outgoing-tag', bytes(bad), parent_root),
          ACTIVATION, 'authenticationFailure', index=1, operation='out', completedCalls=1)

    v6, block = original(frames[CUTOFF], CUTOFF, init)
    tx, = block.transactions
    begin, end = tx.interval
    require(tx.coinbase and tx.format == 'v6', 'H420 genuine Ironwood coinbase missing')
    ironwood = one(receipts(frames[CUTOFF]), 17)
    note, = ironwood['ironwoodRecovery']
    write('h420-ironwood', v6, CUTOFF, 'ironwood', plaintext=note['sdkPlaintext'])
    # Keep the actual H420 height, branch, transparent bytes and parent. A
    # V5 encoding with a nonempty output-only Orchard bundle is forbidden here.
    stop = _transparent_end(v6, begin + 20, end, 'H420 coinbase')
    donor_bundle = other_view['orchard']
    orchard_begin = donor_bundle['actionCount']['location'][0]
    balance_begin, balance_end = donor_bundle['valueBalance']['location']
    # Zero balance passes the separate NU6.3 no-inflow rule; only the
    # unconditional Orchard coinbase prohibition should reject this shape.
    tail = other[orchard_begin:balance_begin] + bytes(8) + other[balance_end:other_view['stop']]
    forbidden = v6[:begin] + other[other_view['start']:other_view['start'] + 8] + v6[begin + 8:stop] + bytes(2) + tail
    root = one(receipts(frames[CUTOFF]), 13)['job']['history']['root']
    write('h420-forbidden-orchard.component', rooted('forbidden-orchard', forbidden, root), CUTOFF, 'coinbase')
    (output / 'components.json').write_bytes(encode(cases))
    return [case['label'] for case in cases]


def accounting(frame, height, consensus):
    block = evaluate(frame['request'])['block']
    txs = block['transactions']
    fees, _ = ordinary_fees(txs, receipts(frame))
    subsidy = consensus['subsidy']
    blossom = consensus['activations']['blossom']
    post, pre, slow = (subsidy['postBlossomHalvingInterval'], subsidy['preBlossomHalvingInterval'],
                       subsidy['slowStartInterval'])
    base = model_block_subsidy(height, max_subsidy=subsidy['maxSubsidy'], slow_start_interval=slow,
                               pre_blossom_interval=pre, post_blossom_interval=post,
                               blossom_active=height >= blossom, blossom_height=blossom)
    require(blossom < pre and slow == 0 and post == 2 * pre, 'configured halving assumptions changed')
    funding = model_funding_obligations(height=height, canopy_active=True, subsidy=base,
                                        first_halving_height=post - blossom, post_blossom_interval=post,
                                        period_length=subsidy['fundingPeriodLength'], streams=subsidy['fundingStreams'])
    outputs = txs[0]['outputs']
    require(funding['directPayments'] and funding['deferredContribution'] == 0 and
            model_match_direct_payments(funding['directPayments'], [], outputs)['outcome'] == 'accepted',
            f'H{height}: missing configured direct funding')
    return dict(totalSubsidy=base, fees=sum(fees), claim=claim_value(txs[0]), deferred=0,
                minerFees=sum(fees)), funding['directPayments']


def exercise(archive, evidence, command=None, *, timeout=None):
    init = load_init(archive)
    frames = iter(originals(archive, LAST))
    results = []

    def compare(attempt, frame, height, *, replay=False):
        data, source = original(frame, height, init)
        same([attempt[k] for k in ('sourceHex', 'height', 'parent', 'profileSha256', 'receivedAt')],
             [frame['request']['sourceHex'], height, source.parent_hash, init['profileSha256'], frame['receivedAt']],
             f'H{height}: checked source occurrence')
        mode = attempt['mode']
        require(all(mode[k] == 'local' for k in ('verdicts', 'orchardRecovery', 'treeOperations', 'coinbaseRecovery')),
                f'H{height}: incomplete local ownership')
        supplied = list(attempt['supplied'])
        normalized = list(attempt['normalized'])
        expected = [r['job'] for r in receipts(frame) if r['job']['kind'] not in (6, 11, 15)]
        same([r['job'] for r in normalized], expected, f'H{height}: exact internal order')
        same([r['job'] for r in supplied], expected if replay else [], f'H{height}: distinct fresh/replay inputs')
        if height == ACTIVATION:
            native = one(receipts(frame), RECOVERY)
            local = one(normalized, RECOVERY)
            same(list(local['recoveredOutputs']), native['recoveredOutputs'], 'H108: native/local Orchard payout')
            original_notes = source_notes(data, coinbase(data, source)['orchard']['actions'])
            same(list(local['orchardPlaintexts']), [r['plaintext'] for r in original_notes],
                 'H108: published full authenticated plaintext including memo')
            tree = one(receipts(frame), 12)
            same([one(normalized, 12)[k] for k in ('orchardRoot', 'orchardFrontier')],
                 [tree[k] for k in ('orchardRoot', 'orchardFrontier')], 'H108: native/local Orchard append')
        elif height == LAST:
            script, = (r for r in normalized if r['job']['kind'] == 1 and r['job']['previousOutputs'])
            trace = script['scriptExecution']
            require(len(trace['inputs']) == 1 and len(trace['inputs'][0]['events']) > 0,
                    'H110: genuine resolved input did not execute local Script')
        sites = list(attempt['localAuthorization']['action']['sites'])
        expected_sites = [(0 if height == ACTIVATION else 1, 'orchard', 'InsecurePreNu6_2', 'local-redpallas')]
        same([(site['txIndex'], site['pool'], site['revision'], site['signaturePolicy']) for site in sites],
             expected_sites, f'H{height}: locally verified original Orchard proof/signature revision')
        for site in sites:
            native = one(receipts(frame), 11, site['txIndex'])['actionAuthorization']
            same(native['revision'], 'insecurePreNu62', f'H{height}: archived native Action proof revision')

    with HistoricalTranscript(evidence, command, timeout=timeout, env=dict(os.environ, PATH='')).open() as actor:
        start = actor.ask()
        selected = start.get('executionProfile') == 'local'
        require(selected or command is None, 'expected a provider-free retained validator')

        def fresh(frame):
            return local_validator_candidate(frame, standalone_signatures=selected, standalone_phgr=selected)
        parent = init['consensus']['genesis']['blockHash']
        same([start['status'], start['height'], start['tip']], ['initialized', 0, parent], 'local genesis')
        generation = 0

        def reject_prefix(frame, height, code):
            nonlocal generation
            before = actor.ask(dict(op='snapshot', observe=True))
            refused = actor.report(dict(op='advance', generation=generation, observe=True, blocks=[frame]))
            generation += 1
            row = refused.body
            same([row[k] for k in ('status', 'code', 'generation', 'progress')] + [refused.commitment],
                 ['refused', code, generation, 0, False], f'H{height}: exact prefix refusal')
            retained = ('height', 'tip', 'head', 'state')
            same([row[k] for k in retained], [before[k] for k in retained], f'H{height}: incumbent changed on refusal')
            attempt, = (item for item in row['attempts'] if item['kind'] == 'attempt')
            same([attempt[k] for k in ('status', 'reason', 'height', 'parent', 'sourceHex', 'receivedAt')],
                 ['refused', code, height, parent, frame['request']['sourceHex'], frame['receivedAt']],
                 f'H{height}: refusal at the original attempted occurrence')
            def inventory(rows):
                return [(r['job'], r['ok'], r['code']) for r in rows]

            same(inventory(attempt['supplied']), inventory(receipts(frame)), f'H{height}: exact refused wire inventory')

        signature_heights = []
        for height, frame in enumerate(islice(frames, ACTIVATION - 1), 1):
            wire = fresh(frame)
            header = one(receipts(frame), 0)['job']
            same(header['parentHash'], parent, f'H{height}: original prefix linkage')
            if height == 1:
                reject_prefix(wire | {'receivedAt': 0}, height, 'local-future')
            signatures = [r for r in receipts(frame) if r['job']['kind'] == 2]
            same(receipts(wire), [] if selected else signatures, f'H{height}: fresh residual schedule')
            if signatures:
                signature, = signatures
                signature_heights.append(height)
                if height == 4:
                    foreign = signature | {'job': signature['job'] | {'rawSha256': '00' * 32}}
                    reject_prefix(with_receipts(wire, [foreign]), height, 'joinsplit-inputs')
            parent = header['blockHash']
            reply = actor.report(dict(op='advance', generation=generation, observe=False, blocks=[wire]))
            generation += 1
            same([reply.body[k] for k in ('status', 'height', 'tip', 'generation')],
                 ['ok', height, parent, generation], f'H{height}: local prefix')
            require(reply.commitment, f'H{height}: prefix not committed')
            if selected and signatures:
                attempt, = checked_attempts(reply.body)
                computed = [r['sproutSignature'] for r in attempt['normalized'] if r['job']['kind'] == 2]
                same(computed, [signature['sproutSignature']], f'H{height}: original local signature call')
        same(signature_heights, [4, 101, 106], 'exact prefix schedule of signatures')
        revision, height, tip = 0, ACTIVATION - 1, parent

        def ask(op, status, *, commit=False, expected_tip=None, expected_height=None, step=(0, 0), **extra):
            nonlocal generation, revision, tip, height
            sent = dict(op=op, generation=generation, revision=revision, observe=True, **extra)
            report = actor.report(sent)
            row = report.body
            generation += step[0]
            revision += step[1]
            tip = tip if expected_tip is None else expected_tip
            height = height if expected_height is None else expected_height
            same([row[k] for k in ('status', 'generation', 'revision', 'height', 'tip')] + [report.commitment],
                 [status, generation, revision, height, tip, commit], op)
            return row

        opened = ask('workOpen', 'checked', profile=init['profileId'], digest=init['profileSha256'],
                     genesis=init['block']['hash'], policy=dict(anchor='research', retainedFrom=0, maxUndo=None))
        root_rank, cut_tip = opened['rank'], tip
        rank, parent_state = root_rank, opened['state']
        for h, frame in enumerate(frames, ACTIVATION):
            wire = fresh(frame)
            require(not receipts(wire), f'H{h}: target unexpectedly has residual receipts')
            noticed = ask('workReceive', 'pending', step=(0, 1), parent=rank, receivedAt=frame['receivedAt'],
                          sourceHex=frame['request']['sourceHex'])
            rank = noticed['rank']
            if h == ACTIVATION:
                blocked = ask('workCheck', 'blocked', step=(1, 1), budget=0, rank=rank, block=wire)
                same(blocked['failure'], dict(stage='operational', reason='resource'), 'budget refusal disposition')
                same(blocked['state'], parent_state, 'failed private H108 check changed active parent')
            checked = ask('workCheck', 'checked', step=(1, 1), budget=1, rank=rank, block=wire)
            attempt, = checked_attempts(checked)
            compare(attempt, frame, h)
            same(checked['state'], parent_state, 'private check published an immature branch')
            planned = ask('workPlan', 'checked')
            same(planned['rank'], rank, 'selected contender rank')
            target = one(receipts(frame), 0)['job']['blockHash']
            contender, = (t for t in planned['checked'] if t['rank'] == rank)
            bits = int.from_bytes(raw(frame)[104:108], 'little')
            cumulative = int(planned['work']) + header_work(bits)
            same(contender, dict(rank=rank, tip=target, height=h, cut=h - 1, status='checked',
                                 work=str(cumulative)), f'H{h}: retained validated work and exact cut')
            if h == ACTIVATION:
                stale = ask('workPublish', 'stale', budget=1, owner=[generation, revision + 1])
                same(stale['state'], parent_state, 'stale owner published a private H108 branch')
            published = ask('workPublish', 'published', commit=True, expected_tip=target, expected_height=h,
                            step=(1, 0), budget=1, owner=[generation, revision])
            attempt, = checked_attempts(published)
            compare(attempt, frame, h, replay=True)
            same(published['work'], str(cumulative), f'H{h}: accumulated original header work')
            state = published['state']
            original_job = one(receipts(frame), 0)['job']
            _, installed = next((k, row) for k, row in state['maps']['prefix'] if k == h)
            same(installed, {k: original_job[k] for k in ('height', 'blockHash', 'rawSha256')},
                 f'H{h}: published original occurrence')
            _, source = original(frame, h, init)
            payout = source.transactions[0]
            actual = [(entry['index'], entry['value'], entry['scriptPubKey'], entry['originVersion'], entry['coinbase'])
                      for _, entry in state['maps']['utxos'] if entry['hash'] == payout.txid]
            same(actual, [(i, n, script.hex(), payout.version, True)
                          for i, (n, script) in enumerate(payout.outputs)], f'H{h}: installed coinbase funding outputs')
            pool = state['modern']['pools']['orchard']
            same(pool['root'], one(receipts(frame), 12)['orchardRoot'], f'H{h}: installed Orchard root')
            if h == ACTIVATION:
                orchard = one(receipts(frame), RECOVERY)['recoveredOutputs'][0]
                same(pool['valueBalance'], orchard['value'], 'H108: installed Orchard balance')
            if h == ACTIVATION + 1:
                spend = parse_v5(raw(frame), *source.transactions[1].interval)['orchard']
                action, = spend['actions']
                nullifier = bytes.fromhex(action['nullifier']['wireHex'])[::-1].hex()
                require(dict(state['maps']['orchardNullifiers']).get(nullifier) == nullifier,
                        'H109: genuine Orchard spend nullifier was not installed')
                balance = parent_state['modern']['pools']['orchard']['valueBalance'] - spend['valueBalance']['value']
                same(pool['valueBalance'], balance, 'H109: installed Orchard spend balance')
            results.append((h, frame))
            parent_state = state
        readback = actor.ask(dict(op='reportStatus'))
        same(readback['latestPublication'], published['publication'], 'same-session selected publication')
        selected_tip = tip
        cut = ACTIVATION - 1
        rewound = ask('workRewind', 'checked', commit=True, expected_tip=cut_tip, expected_height=cut,
                      step=(1, 0), rank=root_rank)
        same([rewound[k] for k in ('state', 'work', 'progress')], [opened['state'], opened['work'], 0],
             'nonempty H110-to-H107 rewind restores the checked incumbent')

        def replan():
            plan = ask('workPlan', 'checked')
            same(plan['rank'], rank, 'greatest-work original suffix remains eligible after rewind')
            contender, = (t for t in plan['checked'] if t['rank'] == rank)
            same(contender, dict(rank=rank, tip=selected_tip, height=LAST, cut=cut, status='checked',
                                 work=published['work']), 'exact retained H108–110 replay cut and score')

        replan()
        failed = ask('workPublish', 'blocked', step=(2, 0), budget=1, owner=[generation, revision])
        same([failed['state'], failed['progress']], [rewound['state'], 1], 'late replay refusal changed the active cut')
        attempt, = checked_attempts(failed)
        compare(attempt, results[0][1], ACTIVATION, replay=True)
        refusal, = (a for a in failed['attempts'] if a['kind'] == 'attempt' and a['status'] == 'refused')
        same([refusal['height'], refusal['reason'], refusal['sourceHex']],
             [ACTIVATION + 1, 'resource', results[1][1]['request']['sourceHex']],
             'budget refusal followed a privately checked original H108')
        readback = actor.ask(dict(op='reportStatus'))
        same(readback['latestPublication'], rewound['publication'], 'failed replay displaced the rewind publication')

        replan()
        count = len(results)
        replayed = ask('workPublish', 'published', commit=True, expected_tip=selected_tip, expected_height=LAST,
                       step=(count, 0), budget=count, owner=[generation, revision])
        for (h, frame), attempt in zip(results, checked_attempts(replayed), strict=True):
            compare(attempt, frame, h, replay=True)
        same([replayed[k] for k in ('state', 'work', 'progress')],
             [published['state'], published['work'], count], 'exact original branch installed after reapplication')
        require(replayed['publication']['head'] != published['publication']['head'],
                'reapplication must issue a new handle for the same selected tip')
        readback = actor.ask(dict(op='reportStatus'))
        same(readback['latestPublication'], replayed['publication'], 'same-session reapplied publication')
        audit = actor.ask(dict(op='seedAudit', checkpoint=cut))
        measurements = {}
        for h, frame in results:
            item, = (entry for entry in audit['entries'] if entry['height'] == h)
            expect, funded = accounting(frame, h, init['consensus'])
            same({k: item[k] for k in expect}, expect, f'H{h}: installed native-source fee and reward arithmetic')
            measurements[h] = expect | {'directFunding': funded}
    return dict(height=LAST, tip=tip, profileSha256=init['profileSha256'], orchard=orchard, accounting=measurements)


def staged_inputs(init, work):
    configuration, genesis = work / 'initialize.jsonl', work / 'genesis.raw'
    same(json.loads(configuration.read_text()), local_validator_init(init), 'staged source deployment')
    same(sha256(genesis.read_bytes()).hexdigest(), init['consensus']['genesis']['rawSha256'], 'staged genesis')
    return configuration, genesis


def run(archive, work, evidence, actor_path, timeout):
    configuration, genesis = staged_inputs(load_init(archive), work)
    command = [actor_path, '--local-validator', genesis, configuration, '--signature-deployment', 'modern']
    # Keep the original file and both claimed digests. Only the deployed
    # rawHex changes, so header checks alone cannot reject this pair.
    with TemporaryDirectory() as directory:
        profile = json.loads(configuration.read_text())
        data = bytearray(genesis.read_bytes())
        data[-1] ^= 1
        profile['consensus']['genesis']['rawHex'] = data.hex()
        bad = Path(directory) / 'mismatched.jsonl'
        bad.write_bytes(encode(profile))
        refusal = subprocess.run([bad if arg == configuration else arg for arg in command],
                                 input=b'', capture_output=True, timeout=timeout)
        require(refusal.returncode != 0 and not refusal.stdout and b'local genesis:' in refusal.stderr,
                'contradictory configured genesis bytes must be refused before initialization')
    return exercise(archive, evidence, command, timeout=timeout)


def checked_history(archive, work, evidence, actor_path, timeout, *, residual=False):
    init = load_init(archive)
    configuration, genesis = staged_inputs(init, work)
    if residual:
        # The positional control explicitly retains the signature verifier.
        command = [actor_path, configuration / 'no-sha', configuration / 'no-blake', '--local-validator',
                   genesis, configuration, '--note-tree', configuration / 'no-native']
    else:
        command = [actor_path, '--local-validator', genesis, configuration, '--signature-deployment', 'modern']
    last = 4 if residual else LAST

    def ownership(reply):
        same([reply[k] for k in ('verdicts', 'orchardRecovery')], ['local', 'local'], 'checked-history ownership')

        if not residual:
            same([reply[k] for k in ('executionProfile', 'shaMode', 'blakeMode', 'sproutPhgrMode',
                                     'joinSplitSignatureMode', 'joinSplitSignatureDeployment')],
                 ['local'] * 5 + ['modern'], 'immutable local history profile')

    with Wire(evidence, list(map(str, command)), timeout=timeout, env=dict(os.environ, PATH='')).open() as channel:
        start = channel.ask()
        ownership(start)
        identity = ('height', 'tip', 'profileSha256')
        same([start['initialization']['outcome'], *[start['installed'][k] for k in identity]],
             ['initialized', 0, init['consensus']['genesis']['blockHash'], init['profileSha256']],
             'checked local genesis')
        installed, modern = start['installed'], start['modern']
        issuance = 0

        def submit(frame, expected_jobs):
            nonlocal issuance
            issuance += 1
            request = frame['request'] | {'job': issuance}
            reply = channel.ask(frame | {'request': request})
            ownership(reply)
            same([reply[k] for k in ('request', 'receivedAt', 'before')],
                 [request, frame['receivedAt'], installed], 'checked request and parent ownership')
            same(reply['receiptJobs'], expected_jobs, 'exact residual schedule without covered verdicts or recovery')
            return reply

        for height, frame in enumerate(originals(archive, last), 1):
            wire = local_validator_candidate(frame, standalone_signatures=not residual, standalone_phgr=not residual)
            residual_jobs = [r['job'] for r in receipts(wire)]
            header = one(receipts(frame), 0)['job']
            same(header['parentHash'], installed['tip'], f'H{height}: checked original linkage')
            if height == 1 and not residual:
                # V1 locktime is the last four bytes. Keep the entire header,
                # including its Equihash solution and committed root, unchanged.
                changed = bytearray(raw(wire))
                changed[-4] ^= 1
                negative = submit(wire | {'request': wire['request'] | {'sourceHex': changed.hex()}}, None)
                same([negative[k] for k in ('status', 'kind', 'code', 'retained', 'installed', 'modern')],
                     ['refused', 'prepare', 'transaction-root', True, installed, modern],
                     'H1: changed transaction bytes must fail root preparation without installing')
            if residual and height == last:
                signature = one(receipts(frame), 2, tx=1)['job']
                same(residual_jobs, [signature], 'H4: original JoinSplit signature is the sole residual')
                missing = submit(with_receipts(wire, []), residual_jobs)
                same([missing[k] for k in ('status', 'kind', 'code', 'retained', 'ordinal', 'detail')],
                     ['refused', 'association', 'local-state-residual', True, signature['txIndex'],
                      dict(expectedJob=signature, receivedJob=None)], 'H4: missing signature refusal')
                same([missing[k] for k in ('installed', 'modern')], [installed, modern],
                     'H4: missing signature changed the incumbent')
            if height == ACTIVATION:
                recovery = one(receipts(frame), RECOVERY)
                poisoned = submit(with_receipts(wire, receipts(wire) + [recovery]), residual_jobs)
                same([poisoned[k] for k in ('status', 'kind', 'code', 'retained', 'ordinal', 'detail')],
                     ['refused', 'association', 'local-state-residual', True, 0,
                      dict(expectedJob=None, receivedJob=recovery['job'])],
                     'H108: exact surplus native Orchard recovery refusal')
                same([poisoned[k] for k in ('installed', 'modern')], [installed, modern],
                     'H108: surplus native recovery changed the incumbent')
                require('scriptTrace' not in poisoned, 'a refusal published a successful Script transcript')

            reply = submit(wire, residual_jobs)
            same(reply['status'], 'ok', f'H{height}: checked original accepted')
            installed, modern = reply['installed'], reply['modern']
            want = [height, header['blockHash'], init['profileSha256']]
            same([installed[k] for k in identity], want, f'H{height}: installed source identity')
            same([modern[k] for k in identity], want, f'H{height}: installed modern state identity')
            if height < ACTIVATION:
                continue

            data, source = original(frame, height, init)
            require(not residual_jobs, f'H{height}: original target should have no external jobs')
            jobs = [r['job'] for r in receipts(frame)]
            same(reply['localStateJobs'], [j for j in jobs if j['kind'] not in (6, 11)],
                 f'H{height}: exact ordered local state jobs, including header, Script and commitment')
            parent_root = one(receipts(frame), 13)['job']['history']['root']
            expected = evaluate(frame['request'] | {'parentHistoryRoot': parent_root})
            block_fields = ('hash', 'parentHash', 'rawSha256', 'merkleRoot', 'commitment')
            same([reply['block'][k] for k in block_fields], [expected['block'][k] for k in block_fields],
                 f'H{height}: original header and block digest')
            fields = ('transactionRoot', 'authorizationRoot', 'legacyTailMutated', 'occurrences')
            same([reply[k] for k in fields], [expected[k] for k in fields], f'H{height}: local Merkle and auth leaves')
            same([reply['combined'], reply['block']['commitment']],
                 [expected['combinedCommitment']] * 2, f'H{height}: exact local history/auth commitment')

            scripts = reply['scriptTrace']
            same([t['job'] for t in scripts], [j for j in jobs if j['kind'] == 1], f'H{height}: original Script jobs')
            for trace in scripts:
                same([row['inputIndex'] for row in trace['inputs']],
                     list(range(len(trace['job']['previousOutputs']))), f'H{height}: resolved Script input order')
            if height == LAST:
                spend, = (t for t in scripts if t['job']['previousOutputs'])
                require(spend['inputs'][0]['events'], 'H110: no transcript from the genuine resolved Script input')
            if height == ACTIVATION:
                notes = source_notes(data, coinbase(data, source)['orchard']['actions'])
                payouts = [r['output'] for r in notes]
                same(payouts, recovery['recoveredOutputs'], 'H108: independent V2 and native recipient/amount')
                same(reply['orchardRecovered'], payouts, 'H108: checked Orchard recipient/amount')
                same([n for n in reply['localCoinbaseNotes'] if n['pool'] == 'orchard'],
                     [dict(pool='orchard', index=n['output']['outputIndex'], version=2, plaintext=n['plaintext'],
                           recipient=n['output']['recipient'], value=n['output']['value']) for n in notes],
                     'H108: source-bound complete Orchard V2 plaintext')
                orchard, = payouts
                require(orchard['value'] > 0, 'H108: no nonzero recovery')
                pool = modern['pools']['orchard']
                tree = one(receipts(frame), 12)
                same([pool[k] for k in ('active', 'valueBalance', 'root', 'frontier')],
                     [True, orchard['value'], tree['orchardRoot'], tree['orchardFrontier']],
                     'H108: installed Orchard root, frontier and recovered value')
    result = dict(height=last, tip=installed['tip'], profileSha256=init['profileSha256'])
    if residual:
        return result | dict(signatureTx=signature['txIndex'])
    return result | dict(orchard=orchard)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest='operation', required=True)
    stage = sub.add_parser('stage', help='extract existing inputs and frame the recovery-only variants')
    actor = sub.add_parser('run', help='exercise the genuine retained H108–110 route')
    checked = sub.add_parser('checked-history', help='exercise the genuine original-byte checked-history worker')
    residual = sub.add_parser('checked-residual', help='omit then restore the genuine H4 JoinSplit signature')
    readback = sub.add_parser('readback', help='check a completed original actor transcript without validation replay')
    for cmd in (stage, actor, checked, residual, readback):
        cmd.add_argument('archive', type=Path, help='v7-local/inputs/legacy directory')
    for cmd in (stage, actor, checked, residual):
        cmd.add_argument('work', type=Path)
    for cmd in (actor, checked, residual):
        cmd.add_argument('evidence', type=Path, help='new transcript directory')
        cmd.add_argument('--actor', type=Path, required=True)
        cmd.add_argument('--timeout', type=int, default=180)
    readback.add_argument('evidence', type=Path, help='completed transcript directory')
    args = cli.parse_args()
    if args.operation == 'stage':
        result = components(args.archive.resolve(), args.work.resolve())
    elif args.operation == 'readback':
        result = exercise(args.archive.resolve(), args.evidence.resolve())
    else:
        inputs = (args.archive.resolve(), args.work.resolve(), args.evidence.resolve(),
                  args.actor.resolve(), args.timeout)
        if args.operation == 'run':
            result = run(*inputs)
        else:
            result = checked_history(*inputs, residual=args.operation == 'checked-residual')
    print(encode(result).decode(), end='')


if __name__ == '__main__':
    main()
