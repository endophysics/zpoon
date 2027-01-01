#!/usr/bin/env python3
"""Exercise the two historical workers on the fixed Sprout prefix, with no verifier subprocess."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path

from branch_sessions import HistoricalTranscript, encode, iter_rows, local_validator_init
from historical_reports import checked_attempts
from historical_stream_controls import staged_switch
from ironwood_comparison_controls import Wire
from joinsplit_local import manifest
from joinsplit_qualification import (LEGACY_CONTROL, LEGACY_INDEX, LEGACY_PROFILE, SOURCE_LEGACY, _source,
                                     check_tree, compare_call, equal, expected_calls, frame, identity,
                                     source_frame, state_check, state_steps)
from joinsplit_reference import PHGR_SHA256, require

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / 'fixtures/historical/sprout'
PROFILE = ROOT / 'profiles/zcash-historical-fixed-sprout-regtest-v1.json'
GENESIS = CORPUS / 'blocks/0000000000.raw'
ENV = dict(os.environ, PATH='')


def original(height):
    return (CORPUS / f'blocks/{height:010}.raw').read_bytes()


def expected(site, cases):
    proofs, signatures = [], []
    for i, calls in cases.items():
        signatures.append(dict(txIndex=i, adapter='sodium1015', **without_source(calls['signature'])))
        for j, statement in enumerate(calls['statements']):
            proofs.append(dict(txIndex=i, joinSplitIndex=j, **without_source(statement['observation'])))
    equal(site['sproutPhgrProofs'], proofs, 'different original PHGR proof or public inputs')
    equal(site['joinSplitSignatures'], signatures, 'different legacy authority, signature or message')


def without_source(observation):
    return {k: v for k, v in observation.items() if k != 'source'}


def load_inputs(output):
    equal(identity(PROFILE)['sha256'], LEGACY_PROFILE, 'wrong deployment')
    index = CORPUS / 'prefix.index.jsonl'
    equal(identity(index)['sha256'], LEGACY_INDEX, 'wrong original prefix')
    deployment = json.loads(PROFILE.read_bytes())
    init = frame('initialize', profileId=deployment['profileId'], profileSha256=LEGACY_PROFILE,
                 consensus=deployment['consensus'], zebraCompatible=deployment['network']['zebraCompatible'])
    (output / 'initialize.jsonl').write_bytes(encode(init))
    tips, cases, sources = [], {}, []
    for h, row in enumerate(iter_rows(index)):
        raw = original(h)
        equal([row['height'], row['rawSha256']], [h, sha256(raw).hexdigest()], 'wrong original bytes')
        tips.append(row['blockHash'])
        source = _source(raw)
        if any(tx['joinSplits'] for tx in source['block']['transactions']):
            cases[h] = expected_calls(source, raw, init['consensus']['activations'], h)
        # The pre-JoinSplit prefix leaves the initial empty tree unchanged.
        if h >= 100:
            sources.append(source)
    equal([len(tips), list(cases)], [104, [101, 102]], 'different reached proof sites')
    bad = (CORPUS / 'controls/malformed-phgr.raw').read_bytes()
    equal(sha256(bad).hexdigest(), LEGACY_CONTROL, 'wrong refused original')
    return tips, cases, dict(enumerate(state_steps(sources), 100)), bad


def command(binary, output):
    return [str(binary), '--local-validator', str(GENESIS), str(output / 'initialize.jsonl'),
            '--signature-deployment', 'legacy']


def local_mode(row):
    keys = ('executionProfile', 'shaMode', 'blakeMode', 'sproutPhgrMode', 'sproutGroth16Mode',
            'joinSplitSignatureMode', 'joinSplitSignatureDeployment')
    equal([row[k] for k in keys], ['local'] * 6 + ['legacy'], 'incomplete or changed historical profile')


def block(h, job, bad=None):
    return source_frame(original(h) if bad is None else bad, job,
                        f'original-{h}' if bad is None else 'malformed-phgr', frame('finalize', receipts=[]))


def sequential(binary, output, timeout, tips, cases, states, bad):
    with Wire(output / 'sequential', command(binary, output), env=ENV, timeout=timeout).open() as channel:
        start = channel.ask()
        local_mode(start)
        installed, modern = start['installed'], start['modern']
        equal([installed['height'], installed['tip']], [0, tips[0]], 'wrong installed genesis')
        job = 0
        for h in range(1, 104):
            if h == 101:
                job += 1
                refusal = channel.ask(block(h, job, bad))
                local_mode(refusal)
                equal([refusal[k] for k in ('status', 'kind', 'code', 'retained', 'before', 'installed', 'modern')],
                      ['refused', 'complete', 'sprout-phgr', True, installed, installed, modern],
                      'verifier negative must leave the complete parent installed')
                detail = refusal['detail']
                equal([detail['txIndex'], detail['joinSplitIndex']], [1, 0], 'different failed occurrence')
                require('commitmentA' in detail['checkError'] and 'sproutCompletion' not in refusal,
                        'wrong PHGR equation or published failed completion')
            job += 1
            request = block(h, job)
            row = channel.ask(request)
            local_mode(row)
            equal([row[k] for k in ('request', 'receivedAt', 'before', 'status', 'receiptJobs')],
                  [request['request'], request['receivedAt'], installed, 'ok', []], f'H{h}: sequential owner or result')
            installed, modern = row['installed'], row['modern']
            for observed in (installed, modern):
                equal([observed[k] for k in ('height', 'tip', 'profileSha256')], [h, tips[h], LEGACY_PROFILE],
                      f'H{h}: wrong installed original')
            if h in states:
                expected(row, cases.get(h, {}))
                equal(row['sproutCompletion'], states[h]['tree'] | {'trace': states[h]['trace']},
                      f'H{h}: different local Sprout completion')


def retained(binary, output, timeout, tips, cases, states, bad):
    with HistoricalTranscript(output / 'retained', command(binary, output), env=ENV, timeout=timeout).open() as actor:
        start = actor.ask()
        local_mode(start)
        equal([start['height'], start['tip']], [0, tips[0]], 'wrong retained genesis')

        def accepted(row, h):
            equal([row['height'], row['tip']], [h, tips[h]], 'wrong retained original')
            if h in states:
                state_check(row['state'], states[h], tips[h], LEGACY_PROFILE, h)
            for visit in checked_attempts(row):
                at = visit['height']
                equal(visit['supplied'], [], 'local attempt consumed provider rows')
                if at not in states:
                    continue
                check_tree(visit['normalized'], states[at])
                covered = []
                for receipt in visit['normalized']:
                    owner = receipt['job']
                    if owner['kind'] in (2, 3):
                        compare_call(receipt, cases[at])
                        covered.append((owner['kind'], owner['txIndex'], owner['joinSplitIndex']))
                equal(covered, [(2, 1, 0), (3, 1, 0)] if at in cases else [], 'missing retained proof occurrence')

        handles = []
        for h in range(1, 103):
            reply = actor.report(dict(op='advance', generation=h - 1, blocks=[block(h, h)], observe=h >= 100))
            require(reply.commitment, f'H{h}: did not install')
            accepted(reply.body, h)
            if h >= 100:
                handles.append(reply.body['head'])
        incumbent = reply.body
        switch = dict(op='switch', generation=incumbent['generation'], observe=True, undo=handles[::-1])
        failed = staged_switch(actor, switch | {'blocks': [block(100, 103), block(101, 104, bad)]})
        row = failed.body
        equal([failed.commitment, row['code'], row['progress'], row['generation']],
              [False, 'sprout-phgr', 1, 104], 'failed private suffix classification or debit')
        for key in ('head', 'state', 'height', 'tip'):
            equal(row[key], incumbent[key], 'failed private suffix changed ' + key)
        refusal, = (r for r in row['attempts'] if r['kind'] == 'attempt' and r['status'] == 'refused')
        equal([refusal[k] for k in ('sourceHex', 'height', 'reason', 'supplied')],
              [bad.hex(), 101, 'sprout-phgr', []], 'wrong refused private attempt')
        retry = staged_switch(actor, switch | dict(generation=row['generation'],
                                                   blocks=[block(h, h + 5) for h in range(100, 103)]))
        require(retry.commitment and retry.body['progress'] == 3 and retry.body['head'] != incumbent['head'],
                'healthy replacement did not publish new handles')
        accepted(retry.body, 102)
        equal(retry.body['state'], incumbent['state'], 'same-original replacement changed installed state')
        final = actor.report(dict(op='advance', generation=retry.body['generation'], observe=True, blocks=[block(103, 108)]))
        require(final.commitment, 'healthy H103 continuation did not publish')
        accepted(final.body, 103)


def selection(binary, output, timeout, tips):
    """Use the genuine mined signature negative, not an earlier header failure."""
    bad = (CORPUS / 'controls/bad-joinsplit-signature.raw').read_bytes()
    equal(sha256(bad).hexdigest(), 'e596306a3755fef2aa11d1f820f1d9585777505f9784e6b87c4c9404ef8867d6',
          'wrong signature control')
    init = json.loads((output / 'initialize.jsonl').read_bytes())
    with HistoricalTranscript(output / 'selection', command(binary, output), env=ENV, timeout=timeout).open() as actor:
        local_mode(actor.ask())
        for h in range(1, 101):
            reply = actor.report(dict(op='advance', generation=h - 1, blocks=[block(h, h)], observe=False))
            require(reply.commitment and reply.body['tip'] == tips[h], f'H{h}: wrong installed parent')
        generation, revision = reply.body['generation'], 0

        def ask(op, status, **fields):
            nonlocal generation, revision
            report = actor.report(dict(op=op, generation=generation, revision=revision, observe=True, **fields))
            row = report.body
            equal([row['status'], report.commitment], [status, status == 'published'], op)
            generation, revision = row['generation'], row['revision']
            return row

        opened = ask('workOpen', 'checked', profile=init['profileId'], digest=LEGACY_PROFILE, genesis=tips[0],
                     policy=dict(anchor='research', retainedFrom=0, maxUndo=None))
        for source, status in ((bad, 'rejected'), (original(101), 'checked')):
            wire = source_frame(source, generation + 1, f'signature-{status}', frame('finalize', receipts=[]))
            rank = ask('workReceive', 'pending', parent=0, receivedAt=wire['receivedAt'], sourceHex=source.hex())['rank']
            before = generation
            checked = ask('workCheck', status, rank=rank, block=wire, budget=1)
            equal([generation, checked['state'], checked['tip']], [before + 1, opened['state'], tips[100]],
                  'private check must retire exactly one owner without installing')
            if status == 'rejected':
                failure = checked['failure']
                equal([failure['stage'], failure['reason'], failure['detail']['txIndex'], failure['detail']['adapter']],
                      ['finish', 'joinsplit-signature', 1, 'sodium1015'], 'not the original signature negative')
        equal(ask('workPlan', 'checked')['rank'], rank, 'not the healthy retry')
        published = ask('workPublish', 'published', owner=[generation, revision], budget=1)
        equal([published['tip'], published['height'], published['progress']], [tips[101], 101, 1], 'wrong continuation')


def comparison(binary, output, timeout, tips, cases, states, bad, packet):
    """Consume genuine pinned Strict replies, not the modern SDK skip or reconstructed positives."""
    sealed = manifest(packet, 'sprout')
    archive = packet / 'sprout/evidence/legacy-installed'
    for name in ('initialize.jsonl', 'retained.stdin.jsonl', 'legacy-native/launch.json', 'legacy-native/stdout.jsonl'):
        equal(identity(archive / name), sealed['legacy-installed/' + name], 'foreign reference capture: ' + name)
    launch = json.loads((archive / 'legacy-native/launch.json').read_bytes())
    equal(launch['dependencies'], dict(profile=identity(PROFILE), sourcePin=SOURCE_LEGACY,
                                      verifyingKey=dict(bytes=1449, sha256=PHGR_SHA256)), 'different strict verifier')
    init = archive / 'initialize.jsonl'
    equal(local_validator_init(json.loads(init.read_bytes())), json.loads((output / 'initialize.jsonl').read_bytes()),
          'different reference deployment')
    native = {}
    for reply in iter_rows(archive / 'legacy-native/stdout.jsonl'):
        for receipt in reply.get('receipts', []):
            if receipt['job']['kind'] == 3:
                native[receipt['job']['rawSha256']] = receipt
    negative = native[sha256(bad).hexdigest()]
    equal([negative['ok'], negative['code']], [False, 'phgr'], 'missing genuine strict negative')
    missing = str(init / 'unavailable')
    argv = [str(binary), missing, missing, '--concrete-sha-history', '--local-state-trees', '--local-script',
            '--compare-sprout-phgr',
            str(init), '--note-tree', missing, '--local-joinsplit-signature', 'legacy']
    with Wire(output / 'comparison', argv, env=ENV, timeout=timeout).open() as channel:
        equal(channel.ask()['sproutPhgrMode'], 'compare', 'PHGR comparison not selected')
        job = 0
        for h, cmd in enumerate(iter_rows(archive / 'retained.stdin.jsonl'), 1):
            if h > 102:
                break
            candidate, = cmd['blocks']
            raw = original(h)
            equal(candidate['request']['sourceHex'], raw.hex(), 'different pinned original')
            # Only the historical header, Script and reference proof slots remain external here.
            rows = [r for r in candidate['finalize']['receipts'] if r['job']['kind'] not in (2, 4, 8)]

            def submit(receipts):
                nonlocal job
                job += 1
                return channel.ask(candidate | dict(request=candidate['request'] | dict(job=job),
                                                     finalize=frame('finalize', receipts=receipts)))

            if h in cases:
                proof, = (r for r in rows if r['job']['kind'] == 3)
                equal(proof, native[sha256(raw).hexdigest()], 'different strict verifier positive')
                compare_call(proof, cases[h])
                if h == 101:
                    before = rows[:rows.index(proof)]
                    missing_row = submit(before + rows[len(before) + 1:])
                    require(missing_row['status'] == 'refused' and missing_row['retained'] and
                            missing_row['installed']['tip'] == tips[100], 'comparison skipped its native row')
                    # Control only: project a negative outcome onto the genuine positive's job.
                    disagree = submit(before + [negative | {'job': proof['job']}])
                    equal([disagree[k] for k in ('kind', 'code', 'retained')],
                          ['provider', 'sprout-phgr-disagreement', True], 'disagreement was treated as consensus')
            row = submit(rows)
            equal([row['status'], row['installed']['tip']], ['ok', tips[h]], f'H{h}: strict comparison continuation')
            if h in cases:
                expected(row, cases[h])
                equal(row['receiptJobs'], [r['job'] for r in rows], 'wrong comparison wire inventory')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('route', choices=('sequential', 'retained', 'selection', 'comparison'))
    parser.add_argument('output', type=Path)
    parser.add_argument('--reference', type=Path, help='retained qualification inputs with sprout/manifest.json')
    parser.add_argument('--timeout', type=int, default=180)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(exist_ok=True, parents=True)
    inputs = load_inputs(output)
    binary = ROOT / 'lean/.lake/build/bin'
    if args.route == 'selection':
        selection(binary / 'historical_branch_probe', output, args.timeout, inputs[0])
        print(json.dumps(dict(route=args.route, profileSha256=LEGACY_PROFILE, rejected='joinsplit-signature',
                              verified=[101], finalHeight=101)))
        return
    if args.route == 'comparison':
        if not args.reference:
            parser.error('comparison requires --reference')
        comparison(binary / 'redjubjub_history', output, args.timeout, *inputs, args.reference.resolve())
    elif args.route == 'retained':
        retained(binary / 'historical_branch_probe', output, args.timeout, *inputs)
    else:
        sequential(binary / 'redjubjub_history', output, args.timeout, *inputs)
    print(json.dumps(dict(route=args.route, profileSha256=LEGACY_PROFILE, verified=[101, 102],
                          finalHeight=102 if args.route == 'comparison' else 103)))


if __name__ == '__main__':
    main()
