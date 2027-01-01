#!/usr/bin/env python3
"""Stage and exercise compact Orchard V2 controls from the retained v7-local legacy tape.

The component cases are not a new block corpus. The altered candidates only
exercise preparation/recovery: Orchard ciphertext is signed, so neither
changing it nor transplanting an Action preserves block authorization.
The real actor run stops at H110 and uses the unaltered H108–110 originals.
"""

import argparse
from hashlib import blake2b, sha256
from itertools import islice
import json
from pathlib import Path

from branch_sessions import HistoricalTranscript, encode, local_validator_candidate, local_validator_init
from historical_nu6_evidence import claim_value, ordinary_fees
from historical_reports import checked_attempts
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

    def compare(report, frame, height, *, replay=False):
        attempt, = checked_attempts(report)
        _, source = original(frame, height, init)
        same([attempt[k] for k in ('sourceHex', 'height', 'parent')],
             [frame['request']['sourceHex'], height, source.parent_hash], f'H{height}: checked source occurrence')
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
            original_notes = source_notes(raw(frame), coinbase(raw(frame), source)['orchard']['actions'])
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

    with HistoricalTranscript(evidence, command, timeout=timeout).open() as actor:
        start = actor.ask()
        parent = init['consensus']['genesis']['blockHash']
        same([start['status'], start['height'], start['tip']], ['initialized', 0, parent], 'local genesis')
        for height, frame in enumerate(islice(frames, ACTIVATION - 1), 1):
            wire = local_validator_candidate(frame, standalone_signatures=True)
            require(not receipts(wire), f'H{height}: pre-NU5 prefix unexpectedly needs an external receipt')
            header = one(receipts(frame), 0)['job']
            same(header['parentHash'], parent, f'H{height}: original prefix linkage')
            parent = header['blockHash']
            reply = actor.report(dict(op='advance', generation=height - 1, observe=False, blocks=[wire]))
            same([reply.body[k] for k in ('status', 'height', 'tip', 'generation')],
                 ['ok', height, parent, height], f'H{height}: local prefix')
            require(reply.commitment, f'H{height}: prefix not committed')
        generation, revision, height, tip = ACTIVATION - 1, 0, ACTIVATION - 1, parent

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
        rank = opened['rank']
        parent_state = opened['state']
        for h, frame in enumerate(frames, ACTIVATION):
            wire = local_validator_candidate(frame, standalone_signatures=True)
            require(not receipts(wire), f'H{h}: target unexpectedly has residual receipts')
            noticed = ask('workReceive', 'pending', step=(0, 1), parent=rank, receivedAt=frame['receivedAt'],
                          sourceHex=frame['request']['sourceHex'])
            rank = noticed['rank']
            if h == ACTIVATION:
                blocked = ask('workCheck', 'blocked', step=(1, 1), budget=0, rank=rank, block=wire)
                same(blocked['failure'], dict(stage='operational', reason='resource'), 'budget refusal disposition')
                same(blocked['state'], parent_state, 'failed private H108 check changed active parent')
            checked = ask('workCheck', 'checked', step=(1, 1), budget=1, rank=rank, block=wire)
            compare(checked, frame, h)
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
            compare(published, frame, h, replay=True)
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
        audit = actor.ask(dict(op='seedAudit', checkpoint=ACTIVATION - 1))
        measurements = {}
        for h, frame in results:
            item, = (entry for entry in audit['entries'] if entry['height'] == h)
            expect, funded = accounting(frame, h, init['consensus'])
            same({k: item[k] for k in expect}, expect, f'H{h}: installed native-source fee and reward arithmetic')
            measurements[h] = expect | {'directFunding': funded}
    return dict(height=LAST, tip=tip, profileSha256=init['profileSha256'], orchard=orchard, accounting=measurements)


def run(archive, work, evidence, actor_path, sha, timeout):
    init = load_init(archive)
    configuration, genesis = work / 'initialize.jsonl', work / 'genesis.raw'
    same(json.loads(configuration.read_text()), local_validator_init(init), 'staged source deployment')
    same(sha256(genesis.read_bytes()).hexdigest(), init['consensus']['genesis']['rawSha256'], 'staged genesis')
    # A regular file cannot also contain provider binaries.
    command = [actor_path, sha, configuration / 'no-blake', configuration / 'no-native', configuration, 'local',
               '--local-validator', genesis, '--local-joinsplit-signature', 'modern']
    return exercise(archive, evidence, command, timeout=timeout)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest='operation', required=True)
    stage = sub.add_parser('stage', help='extract existing inputs and frame the recovery-only variants')
    actor = sub.add_parser('run', help='exercise the genuine retained H108–110 route')
    readback = sub.add_parser('readback', help='check a completed original actor transcript without validation replay')
    for cmd in (stage, actor, readback):
        cmd.add_argument('archive', type=Path, help='v7-local/inputs/legacy directory')
    for cmd in (stage, actor):
        cmd.add_argument('work', type=Path)
    actor.add_argument('evidence', type=Path, help='new transcript directory')
    readback.add_argument('evidence', type=Path, help='completed transcript directory')
    actor.add_argument('--actor', type=Path, required=True)
    actor.add_argument('--sha', type=Path, required=True)
    actor.add_argument('--timeout', type=int, default=180)
    args = cli.parse_args()
    if args.operation == 'stage':
        result = components(args.archive.resolve(), args.work.resolve())
    elif args.operation == 'readback':
        result = exercise(args.archive.resolve(), args.evidence.resolve())
    else:
        result = run(args.archive.resolve(), args.work.resolve(), args.evidence.resolve(),
                     args.actor.resolve(), args.sha.resolve(), args.timeout)
    print(encode(result).decode(), end='')


if __name__ == '__main__':
    main()
