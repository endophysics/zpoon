from copy import deepcopy
from hashlib import sha256
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))

from branch_sessions import BranchRows, legacy_fixture_rows
from historical_reports import CaptureFailure, HistoricalReader, PROTOCOL, ReportDeliveryFailure, checked_attempts
from historical_stream_controls import staged_switch
from joinsplit_reference import transaction
from report_transport import FRAME_BYTES, IncompleteReport, SpoolArray, WorkerExit


def advance(generation=0):
    return dict(op='advance', generation=generation, observe=False, blocks=[{}])


def work(op, generation=0, revision=0, **extra):
    return dict(op=op, generation=generation, revision=revision, observe=False, **extra)


def physical(invocation, owner, *, operation=None, generation=None, committed=False, terminal=False, stage=None,
             status=None, revision=None, rank=None, code='ok', refusal=None, height=None, progress=None,
             alter_body=None, alter_outcome=None):
    if progress is None:
        progress = int(operation in ('advance', 'resume', 'deliver')
                       or (committed and operation not in ('detach', 'workRewind')))
    if height is None:
        height = progress
    selected_tip = 'é\n\"'
    genesis_tip = '00' * 32
    body = dict(status=status or ('initialized' if invocation == 0 else 'ok'), progress=progress,
                generation=owner[0] if generation is None else generation, height=height,
                head=owner[0] + progress if progress else None, tip=selected_tip if height else genesis_tip,
                stage=stage, unicode=selected_tip, attempts=[], evidence=list(range(70)))
    selection = (operation or '').startswith('work')
    if selection:
        body.update(rank=rank, revision=owner[1] if revision is None else revision)
    else:
        body['code'] = code
    identity = {k: body[k] for k in ('generation', 'height', 'tip', 'head')} | dict(invocation=invocation)
    body['publication'] = identity.copy() if committed else None
    common = dict(protocol=PROTOCOL, invocation=invocation)
    command = dict(invocation=invocation, owner=owner)
    if operation is not None:
        command['operation'] = operation
    outcome = dict(command, protocol=PROTOCOL, status=body['status'], progress=progress, committed=committed)
    parent = genesis_tip
    private = operation == 'workCheck' and status == 'checked'
    for offset in range(progress + (refusal is not None) + private):
        checked = offset < progress or private
        block_height = height - progress + offset + 1 if committed else offset + 1
        tip = selected_tip if private or offset == progress - 1 else '11' * 32
        source = b'\xab'
        job = dict(kind=0, height=block_height, parentHash=parent, blockHash=tip, profileSha256='22' * 32,
                   rawSha256=sha256(source).hexdigest(), txIndex=0)
        header = dict(job=job, ok=True)
        sapling = dict(job=job | dict(kind=6, txIndex=1), spendProofs=[], outputProofs=[dict(ordinal=0)])
        action = dict(job=job | dict(kind=11, txIndex=2), pool='orchard', txIndex=2, signaturePolicy='local-redpallas')
        body['attempts'].append(dict(command, kind='attempt', status='checked' if checked else 'refused',
                                     reason='ok' if checked else refusal, receivedAt=4,
                                     generation=owner[0] + offset, parent=parent, height=block_height,
                                     profileSha256=job['profileSha256'], sourceHex=source.hex(),
                                     mode=dict(localSapling=True, action='local-action-authorization'),
                                     supplied=[header], normalized=[header] if checked else None,
                                     localAuthorization=dict(sapling=[sapling], action=dict(fullCoverage=True, sites=[action]))
                                     if checked else None))
        parent = tip
    if (committed or body['generation'] != owner[0] or operation in ('workOpen', 'workPlan')
            or (selection and body['revision'] != owner[1])):
        decision = dict(command, kind='decision', status=body['status'], progress=progress,
                        committed=committed, selected=identity, reason=body['status'] if selection else code)
        if selection:
            decision.update(rank=rank, revision=body['revision'])
        body['attempts'].append(decision)
    if alter_body:
        alter_body(body)
    if alter_outcome:
        alter_outcome(outcome)
    body['diagnostics'] = dict(retained=len(body['attempts']), dropped=0,
                               retainedBytes=0, spoolBytes=0)

    def wire(value):
        return json.dumps(value, separators=(',', ':')).encode() + b'\n'

    raw = json.dumps(body, separators=(',', ':'), ensure_ascii=False).encode()
    split = raw.index('é'.encode()) + 1
    frames = [wire(dict(outcome, event='outcome')), wire(dict(common, event='chunk', offset=0, hex=raw[:split].hex()))]
    if terminal:
        frames.append(wire(dict(outcome, event='error', message='sink unavailable')))
    else:
        peak = split
        for offset in range(split, len(raw), 4096):
            fragment = raw[offset:offset + 4096]
            peak = max(peak, len(fragment))
            frames.append(wire(dict(common, event='chunk', offset=offset, hex=fragment.hex())))
        frames.append(wire(dict(common, event='complete', bytes=len(raw),
                                highWater=dict(inputFrameBytes=0, outputFrameBytes=max(map(len, frames)),
                                               outputPayloadBytes=peak))))
    return frames


def local_startup(*, modern=False, ironwood=False, activations=None, digest='22' * 32, signatures=None, **selectors):
    if activations is None:
        start = 1 if modern else None
        activations = dict(overwinter=start, sapling=start, blossom=start, heartwood=start, canopy=start,
                           nu5=start, nu6_3=1 if ironwood else None)

    def configure(body):
        profile = dict(profileSha256=digest, consensus=dict(activations=activations))
        body.update(verdicts='local', state=dict(profile=profile), joinSplitSignatureMode=signatures, **selectors)

    return physical(0, [0], alter_body=configure)


def local_reader(**config):
    reader = HistoricalReader()
    reader.read(io.BytesIO(b''.join(local_startup(**config))), None)
    return reader


def local_header(row, source):
    row['mode'].update(hash='local', localSprout=True, treeOperations='local', coinbaseRecovery='local',
                       orchardRecovery='local', script='combined', verdicts='local', sproutGroth16Mode='local')
    row['sourceHex'] = source.hex()
    header = row['normalized'][0]
    header.update(code='ok', merkleRoot=source[36:68][::-1].hex(), mutated=False)
    header['job'].update(rawSha256=sha256(source).hexdigest(), joinSplitIndex=0, previousOutputs=[])
    return header['job']


def script_row(job, version, branch=0, *inputs):
    return dict(job=job, ok=True, code='ok',
                scriptExecution=dict(job=job, version=version, branch=branch, inputs=list(inputs)))


def legacy_attempt(row):
    # One V1 and one effective-V2 occurrence with a single JoinSplit.
    source = bytes(141) + b'\x02\x01' + bytes(9) + b'\x02' + bytes(9) + b'\x01' + bytes(1802 + 96)
    header = local_header(row, source)
    job = header | dict(kind=1)
    second = job | dict(txIndex=1)
    signature, proof = [dict(job=second | dict(kind=k), ok=True, code='ok') for k in (2, 3)]
    row['localAuthorization']['action']['sites'] = []
    row['localAuthorization']['sapling'] = []
    row['normalized'].extend([script_row(job, 1), script_row(second, 2), signature, proof,
                              *(dict(job=header | dict(kind=k), ok=True, code='ok') for k in (8, 4))])
    return [signature, proof]


def candidate(row, receipts):
    return dict(request=dict(sourceHex=row['sourceHex']), receivedAt=row['receivedAt'],
                finalize=dict(receipts=deepcopy(receipts)))


def selection_prefix(prepare):
    receive = work('workReceive', parent=0, receivedAt=3)
    check = work('workCheck', revision=1, rank=1)

    def private(body):
        row = body['attempts'][0]
        row['supplied'] = prepare(row)
        receive.update(sourceHex=row['sourceHex'])
        check.update(block=candidate(row, row['supplied']))

    frames = physical(1, [0, 0], operation='workOpen', status='checked', rank=0)
    frames += physical(2, [0, 0], operation='workReceive', status='pending', revision=1, rank=1)
    frames += physical(3, [0, 1], operation='workCheck', status='checked', revision=2, rank=1, generation=1,
                       alter_body=private)
    frames += physical(4, [1, 2], operation='workPlan', status='checked', rank=1)
    return frames, [work('workOpen'), receive, check, work('workPlan', 1, 2)]


def covered_frames(prepare, replay, alter=None):
    owner = [1, 2] if replay else [0]
    request = work('workPublish', *owner, owner=owner) if replay else advance()

    def amend(body):
        row = body['attempts'][0]
        residual = prepare(row)
        row['supplied'] = row['normalized'] if replay else deepcopy(residual)
        if not replay:
            request['blocks'][0] = candidate(row, residual)
        if alter:
            alter(row, request)

    frames = physical(5 if replay else 1, owner, operation=request['op'], generation=owner[0] + 1,
                      committed=True, alter_body=amend, **(dict(status='published', rank=1) if replay else {}))
    return frames, request


def covered_reply(reader, prepare, replay, alter=None):
    if replay:
        prefix, requests = selection_prefix(prepare)
        stream = io.BytesIO(b''.join(prefix))
        for sent in requests:
            reader.read(stream, sent)
    frames, request = covered_frames(prepare, replay, alter)
    return reader.read(io.BytesIO(b''.join(frames)), request)


class HistoricalReports(unittest.TestCase):
    def test_fragmented_capture_keeps_arrays_after_later_reports(self):
        startup = physical(0, [0])
        next_frames = physical(1, [0], operation='advance', generation=1, committed=True)
        last_frames = physical(2, [1], operation='reportStatus')
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'capture.jsonl'
            path.write_bytes(b''.join(startup + next_frames + last_frames))
            reports = BranchRows(path, [advance(), dict(op='reportStatus')])
            published = reports.report(1)
            self.assertTrue(published.commitment)
            self.assertEqual(published.body['publication']['invocation'], 1)
            checked, = checked_attempts(published.body)
            self.assertEqual(checked['localAuthorization']['sapling'][0]['job']['kind'], 6)
            self.assertEqual(checked['localAuthorization']['action']['sites'][0]['pool'], 'orchard')
            startup, last = reports[::2]
            self.assertEqual(startup['unicode'], 'é\n\"')
            self.assertEqual(last['generation'], 1)
            evidence = published.body['evidence']
            self.assertIsInstance(evidence, SpoolArray)
            del published
            self.assertEqual(list(evidence), list(range(70)))

    def test_wrong_owner_invocation_operation_and_legacy_refused(self):
        for frames, message in [(physical(1, [8], operation='advance'), 'outcome'),
                                (physical(2, [0], operation='advance'), 'invocation'),
                                (physical(1, [0], operation='detach'), 'different operation'),
                                ([b'{}\n'], 'outcome'),
                                ([b' ' * FRAME_BYTES + b'\n'], 'physical frame')]:
            with self.subTest(message=message):
                reader = HistoricalReader()
                reader.read(io.BytesIO(b''.join(physical(0, [0]))), None)
                with self.assertRaisesRegex(IncompleteReport, message) as caught:
                    reader.read(io.BytesIO(b''.join(frames)), advance())
                self.assertIsNone(caught.exception.committed)

    def test_legacy_fixture_requires_explicit_extent_and_never_accepts_envelopes(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'fixture.jsonl'
            path.write_bytes(b'{"status":"ok"}\n')
            self.assertEqual(legacy_fixture_rows(path, rows=1, frame_bytes=28, total_bytes=28), [{'status': 'ok'}])
            with self.assertRaisesRegex(ValueError, 'declared extent'):
                legacy_fixture_rows(path, rows=1, frame_bytes=28, total_bytes=4)
            path.write_bytes(physical(0, [0])[0])
            with self.assertRaisesRegex(ValueError, 'not a legacy fixture'):
                legacy_fixture_rows(path, rows=1, frame_bytes=FRAME_BYTES, total_bytes=FRAME_BYTES)

    def test_late_exact_flush_warning_does_not_shift_capture_index(self):
        start = physical(0, [0])
        sent = [advance(), dict(op='reportStatus')]
        first = physical(1, [0], operation='advance', generation=1, committed=True)
        second = physical(2, [1], operation='reportStatus')
        flush_one = physical(1, [0], operation='advance', generation=1, committed=True, terminal=True)[-1:]
        flush_two = physical(2, [1], operation='reportStatus', terminal=True)[-1:]
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'capture.jsonl'
            path.write_bytes(b''.join(start + first + flush_one + second + flush_two))
            report = BranchRows(path, sent)
            self.assertEqual(report[-1]['generation'], 1)
            self.assertTrue(report.report(1).commitment)
            path.write_bytes(b''.join(start + first + flush_one + flush_one + second))
            with self.assertRaisesRegex(IncompleteReport, 'invocation'):
                BranchRows(path, sent)

    def test_selection_replies_bind_precommand_revision(self):
        reader = HistoricalReader()
        frames = physical(0, [0]) + physical(1, [0, 0], operation='workOpen', status='checked', rank=0)
        frames += physical(2, [0, 0], operation='workReceive', status='pending', revision=1, rank=1)
        frames += physical(3, [0, 0], operation='workPublish', status='published', generation=1,
                           revision=1, committed=True)
        stream = io.BytesIO(b''.join(frames))
        reader.read(stream, None)
        reader.read(stream, work('workOpen'))
        reader.read(stream, work('workReceive'))
        with self.assertRaisesRegex(IncompleteReport, 'selection revision') as caught:
            reader.read(stream, work('workPublish', revision=1, owner=[0, 1]))
        self.assertIsNone(caught.exception.committed)

    def test_truncated_terminal_and_completed_exit_are_distinct(self):
        startup = physical(0, [0]) + physical(1, [0], operation='advance', generation=1, committed=True)
        normal = physical(2, [1], operation='detach', generation=2, committed=True)
        terminal = physical(2, [1], operation='detach', generation=2, committed=True, terminal=True)
        request = dict(op='detach', generation=1, blocks=[], undo=[1], observe=False)

        def started():
            reader = HistoricalReader()
            stream = io.BytesIO(b''.join(startup))
            reader.read(stream, None)
            reader.read(stream, advance())
            return reader
        for frames, error, commitment in [(normal[:-1], IncompleteReport, True),
                                           (terminal, ReportDeliveryFailure, True),
                                           (terminal[-1:], ReportDeliveryFailure, True),
                                           ([], IncompleteReport, None)]:
            with self.subTest(error=error, frames=len(frames)):
                with self.assertRaises(error) as caught:
                    started().read(io.BytesIO(b''.join(frames)), request)
                self.assertIs(type(caught.exception), error)
                self.assertIs(caught.exception.committed, commitment)
        reader = started()
        with self.assertRaises(ReportDeliveryFailure):
            reader.read(io.BytesIO(b''.join(terminal)), request)
        recovered = reader.read(io.BytesIO(b''.join(physical(3, [2], operation='reportStatus'))),
                                dict(op='reportStatus'))
        self.assertEqual(recovered.body['generation'], 2)
        self.assertFalse(recovered.commitment)
        reader = started()
        detached = reader.read(io.BytesIO(b''.join(normal)), request)
        self.assertTrue(detached.commitment)
        self.assertEqual(list(checked_attempts(detached.body)), [])
        with self.assertRaises(WorkerExit) as caught:
            reader.exited(3)
        self.assertIs(caught.exception.committed, True)
        self.assertEqual(caught.exception.invocation, 2)

    def test_selected_publication_and_stale_retry_remain_distinct(self):
        frames = physical(0, [0])
        frames += physical(1, [0, 0], operation='workPublish', generation=2, committed=True,
                           status='published', progress=2, rank=2)
        frames += physical(2, [2, 0], operation='workPublish', status='stale', height=2)
        stream = io.BytesIO(b''.join(frames))
        reader = HistoricalReader()
        reader.read(stream, None)
        publication = reader.read(stream, work('workPublish', owner=[0, 0]))
        self.assertTrue(publication.commitment)
        self.assertEqual(publication.body['publication']['head'], 2)
        self.assertEqual([row['generation'] for row in checked_attempts(publication.body)], [0, 1])
        stale = reader.read(stream, work('workPublish', generation=2, owner=[0, 0]))
        self.assertFalse(stale.commitment)
        self.assertIsNone(stale.body['publication'])

    def test_contradictory_published_outcome_never_gives_rollback_advice(self):
        frames = physical(1, [0, 0], operation='workPublish', generation=2, committed=True,
                          status='published', progress=2, alter_outcome=lambda row: row.update(committed=False))
        reader = HistoricalReader()
        reader.read(io.BytesIO(b''.join(physical(0, [0]))), None)
        with self.assertRaisesRegex(IncompleteReport, 'contradictory historical publication') as caught:
            reader.read(io.BytesIO(frames[0]), work('workPublish', owner=[0, 0]))
        self.assertIsNone(caught.exception.committed)

    def test_publication_requires_its_ordered_checked_attempts_and_decision(self):
        for alter, message in (
            (lambda body: body['attempts'][0].update(invocation=0), 'different command owner'),
            (lambda body: body['attempts'][0].update(owner=[1, 0]), 'different command owner'),
            (lambda body: body['attempts'][0].update(operation='workCheck'), 'different command owner'),
            (lambda body: body['attempts'].pop(), 'missing historical publication decision'),
            (lambda body: body['attempts'].clear(), 'progress does not match'),
            (lambda body: body['attempts'][-1]['selected'].update(head=1), 'different controller'),
            (lambda body: body['attempts'].reverse(), 'misordered historical attempt evidence'),
            (lambda body: body['attempts'][1]['normalized'][0]['job'].update(blockHash='foreign'),
             'different block occurrence'),
        ):
            with self.subTest(message=message):
                reader = HistoricalReader()
                reader.read(io.BytesIO(b''.join(physical(0, [0]))), None)
                frames = physical(1, [0, 0], operation='workPublish', generation=2, committed=True,
                                  status='published', progress=2, rank=2, alter_body=alter)
                with self.assertRaisesRegex(IncompleteReport, message) as caught:
                    reader.read(io.BytesIO(b''.join(frames)), work('workPublish', owner=[0, 0]))
                self.assertIsNone(caught.exception.committed)

    def test_required_authorization_cannot_be_missing_or_from_another_check(self):
        for alter, message in (
            (lambda row: row.pop('localAuthorization'), 'missing historical local authorization'),
            (lambda row: row['localAuthorization'].update(sapling=None), 'missing or unexpected local Sapling'),
            (lambda row: row['localAuthorization'].update(action=None), 'missing or mismatched local Action'),
            (lambda row: row.update(sourceHex='ac'), 'different original bytes'),
            (lambda row: row['localAuthorization']['sapling'][0]['job'].update(rawSha256='foreign'),
             'different block occurrence'),
            (lambda row: row['localAuthorization']['action']['sites'][0].update(signaturePolicy='native'),
             'mismatched local Action authorization site'),
        ):
            with self.subTest(message=message):
                reader = HistoricalReader()
                reader.read(io.BytesIO(b''.join(physical(0, [0]))), None)
                frames = physical(1, [0], operation='advance', generation=1, committed=True,
                                  alter_body=lambda body: alter(body['attempts'][0]))
                with self.assertRaisesRegex(IncompleteReport, message) as caught:
                    reader.read(io.BytesIO(b''.join(frames)), advance())
                self.assertIsNone(caught.exception.committed)

    def test_local_validator_distinguishes_fresh_inputs_from_installed_replay(self):
        for replay, mistake, error in (
                (False, None, None), (True, None, None), (False, 'empty-frontiers', None),
                (False, 'native', 'historical input job'), (False, 'missing', 'historical input job'),
                (True, 'missing', 'historical input job'), (False, 'trace', 'local Script execution'),
                (False, 'no-version', 'local Script execution'), (False, 'extra-script', 'unexpected local evidence'),
                (False, 'extra-note', 'unexpected local evidence'), (True, 'replay-time', 'selected historical candidate'),
                (True, 'replay-payload', 'selected historical candidate'),
                (False, 'negative', 'historical input job'), (False, 'result', 'occurrence or result'),
                (False, 'mode', 'inconsistent local historical profile'), (False, 'root', 'transaction root'),
                (False, 'mutated', 'transaction root'), (False, 'source', 'transmitted candidate'),
                (False, 'time', 'transmitted candidate'), (False, 'receipt', 'transmitted receipts')):
            with self.subTest(replay=replay, mistake=mistake):
                def alter(row, request):
                    if mistake == 'native':
                        row['supplied'].insert(0, row['normalized'][0])
                    elif mistake == 'missing':
                        row['supplied'] = []
                    elif mistake == 'trace':
                        row['normalized'][1]['scriptExecution'].update(job={})
                    elif mistake == 'no-version':
                        row['normalized'][1]['scriptExecution'].pop('version')
                    elif mistake == 'extra-script':
                        row['normalized'][0].update(scriptExecution=row['normalized'][1]['scriptExecution'])
                    elif mistake == 'extra-note':
                        row['normalized'][0].update(orchardPlaintexts=['02' + '00' * 563])
                    elif mistake == 'replay-time':
                        row['receivedAt'] += 1
                    elif mistake == 'replay-payload':
                        row['supplied'][3].update(sigops=3)
                    elif mistake == 'negative':
                        row['supplied'][0].update(ok=False, code='invalid')
                    elif mistake == 'result':
                        row['normalized'][3].update(code='invalid')
                    elif mistake == 'mode':
                        row['mode'].update(joinSplitSignatures='local')
                        row['supplied'].pop(0)
                    elif mistake == 'root':
                        row['normalized'][0].update(merkleRoot='ab' * 32)
                    elif mistake == 'mutated':
                        row['normalized'][0].update(mutated=True)
                    elif mistake == 'source':
                        request['blocks'][0]['request'].update(sourceHex=row['sourceHex'][:-2] + '01')
                    elif mistake == 'time':
                        request['blocks'][0].update(receivedAt=5)
                    elif mistake == 'receipt':
                        request['blocks'][0]['finalize']['receipts'][0].update(sigops=2)
                    elif mistake == 'empty-frontiers':
                        request['blocks'][0]['finalize']['receipts'][0]['job'].update(
                            orchardFrontier='', ironwoodFrontier='')

                reader = local_reader()
                if error:
                    with self.assertRaisesRegex(IncompleteReport, error) as caught:
                        covered_reply(reader, legacy_attempt, replay, alter)
                    self.assertIsNone(caught.exception.committed)
                else:
                    self.assertTrue(covered_reply(reader, legacy_attempt, replay, alter).commitment)

    def test_file_backed_local_deployment_survives_index_slice_and_iteration(self):
        profile = Path(__file__).resolve().parents[1] / 'profiles/configured-regtest-nu61.json'
        active = json.loads(profile.read_text())['consensus']['activations']
        early = {k: v for k, v in active.items() if k != 'nu6_3'}
        fresh, advance_request = covered_frames(legacy_attempt, False)
        prefix, commands = selection_prefix(legacy_attempt)
        replay, publish_request = covered_frames(legacy_attempt, True)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'capture.jsonl'
            for heights in (early, early | {'nu6_3': None}):
                with self.subTest(activations=heights):
                    startup = local_startup(activations=heights)
                    path.write_bytes(b''.join(startup + fresh))
                    rows = BranchRows(path, [advance_request])
                    self.assertEqual(rows[1]['generation'], 1)
                    self.assertTrue(rows.report(1).commitment)
                    self.assertEqual([r['status'] for r in rows[1:]], ['ok'])
                    path.write_bytes(b''.join(startup + prefix + replay))
                    rows = BranchRows(path, [*commands, publish_request])
                    self.assertTrue(rows.report(5).commitment)
                    self.assertEqual(rows[4:][1]['status'], 'published')
                    self.assertEqual([r['generation'] for r in rows], [0, 0, 0, 1, 1, 2])
                    self.assertEqual([r['status'] for r in rows[4:]], ['checked', 'published'])
            path.write_bytes(b''.join(local_startup(activations=early, digest='33' * 32) + fresh))
            with self.assertRaisesRegex(IncompleteReport, 'mismatched local historical deployment'):
                BranchRows(path, [advance_request])
        for key in ('overwinter', 'sapling', 'blossom', 'heartwood', 'canopy', 'nu5'):
            with self.subTest(missing=key), self.assertRaisesRegex(IncompleteReport, key):
                local_reader(activations={k: v for k, v in early.items() if k != key})

    def test_staged_candidates_and_direct_refusals_bind_the_entered_input(self):
        for staged, refused, mistake in (
                (True, False, None), (True, True, None), (False, True, None),
                (True, False, 'source'), (True, True, 'source'), (False, True, 'source'),
                (True, False, 'time'), (True, False, 'order'), (False, True, 'order')):
            with self.subTest(staged=staged, refused=refused, mistake=mistake):
                owner = [0, 1] if staged else [0]
                sent = {}

                def prepare(body):
                    row = body['attempts'][0]
                    if refused:
                        row['normalized'] = [dict(job=dict(kind=0))]
                        row['localAuthorization'] = dict(action=dict(sites=[]), sapling=[])
                    row['supplied'] = legacy_attempt(row)
                    if refused:
                        row.update(normalized=None, localAuthorization=None)
                    sent.update(candidate(row, row['supplied']))
                    if mistake == 'source':
                        sent['request']['sourceHex'] = '01' + row['sourceHex'][2:]
                    elif mistake == 'time':
                        sent['receivedAt'] += 1
                    elif mistake == 'order':
                        sent['finalize']['receipts'].reverse()

                op = 'switchCommit' if staged else 'advance'
                frames = physical(3 if staged else 1, owner, operation=op, generation=1, committed=not refused,
                                  status='refused' if refused else 'ok', code='finish' if refused else 'ok',
                                  refusal='finish' if refused else None, progress=int(not refused), alter_body=prepare)
                reader = local_reader()
                request = advance()
                request['blocks'][0] = sent
                if staged:
                    stage = dict(owner=owner, next=0, blockCount=1, undoCount=0)
                    prefix = physical(1, owner, operation='switchBegin', stage=stage)
                    prefix += physical(2, owner, operation='switchAppend', stage=dict(stage, next=1))
                    stream = io.BytesIO(b''.join(prefix))
                    reader.read(stream, dict(op='switchBegin', generation=0, blockCount=1, undoCount=0))
                    reader.read(stream, dict(op='switchAppend', generation=0, owner=owner, ordinal=0, block=sent))
                    request = dict(op=op, generation=0, owner=owner)
                stream = io.BytesIO(b''.join(frames))
                if mistake:
                    with self.assertRaisesRegex(IncompleteReport, 'staged or selected|transmitted') as caught:
                        reader.read(stream, request)
                    self.assertIsNone(caught.exception.committed)
                else:
                    self.assertIs(reader.read(stream, request).commitment, not refused)

    def test_selected_original_and_receipt_time_are_anchored_at_reception(self):
        for changed in ('time', 'source'):
            with self.subTest(changed=changed):
                frames, requests = selection_prefix(legacy_attempt)
                notice = requests[1]
                if changed == 'time':
                    notice['receivedAt'] = 5
                else:
                    notice['sourceHex'] = 'ff' + notice['sourceHex'][2:]
                reader = local_reader()
                stream = io.BytesIO(b''.join(frames))
                for request in requests[:2]:
                    reader.read(stream, request)
                with self.assertRaisesRegex(IncompleteReport, 'different historical reception') as caught:
                    reader.read(stream, requests[2])
                self.assertIsNone(caught.exception.committed)

    def test_indexed_standalone_signatures_leave_only_phgr_on_the_wire(self):
        def standalone(row):
            row['mode'].update(joinSplitSignatures='local')
            return legacy_attempt(row)[1:]

        frames, request = covered_frames(standalone, False)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'capture.jsonl'
            path.write_bytes(b''.join(local_startup(signatures='local') + frames))
            attempt, = checked_attempts(BranchRows(path, [request])[1])
            self.assertEqual([r['job']['kind'] for r in attempt['supplied']], [3])

    def test_selected_phgr_original_occurrence_and_immutable_owner(self):
        selectors = dict(executionProfile='local', shaMode='local', blakeMode='local', sproutGroth16Mode='local',
                         sproutPhgrMode='local', joinSplitSignatureDeployment='modern')

        def prepare(row):
            row['mode'].update(joinSplitSignatures='local', **selectors)
            signature, proof = legacy_attempt(row)
            calls = transaction(bytes.fromhex(row['sourceHex'])[152:], 2, 0, 'pre-canopy')
            signature.update(proofs=0, sproutSignature=calls['signature'])
            proof.update(proofs=1, sproutProof=calls['statements'][0]['observation'])
            return [] if selectors['executionProfile'] == 'local' else [proof]

        for replay in (False, True):
            with self.subTest(replay=replay):
                reply = covered_reply(local_reader(signatures='local', **selectors), prepare, replay)
                attempt, = checked_attempts(reply.body)
                self.assertEqual(len(attempt['supplied']), len(attempt['normalized']) if replay else 0)
        for alter in (
                lambda row, _: row['mode'].update(joinSplitSignatureDeployment='legacy'),
                lambda row, _: row['mode'].update(shaMode='native'),
                lambda row, _: row['mode'].pop('sproutPhgrMode'),
                lambda row, _: row['normalized'][4]['sproutProof'].update(hSig='ff' * 32),
                lambda row, _: row['normalized'][3]['sproutSignature'].update(branchId=7),
                lambda row, _: row['normalized'][4].update(proofs=0),
                lambda row, _: row['normalized'][0].update(sproutProof=row['normalized'][4]['sproutProof'])):
            with self.assertRaises(IncompleteReport):
                covered_reply(local_reader(signatures='local', **selectors), prepare, False, alter)
        with self.assertRaises(IncompleteReport):
            covered_reply(local_reader(signatures='local', **selectors),
                          lambda row: prepare(row) + [row['normalized'][4]], False)
        selectors.update(executionProfile='hybrid')
        del selectors['sproutPhgrMode']
        reply = covered_reply(local_reader(signatures='local', **selectors), prepare, False)
        attempt, = checked_attempts(reply.body)
        self.assertEqual([r['job']['kind'] for r in attempt['supplied']], [3])
        with self.assertRaises(IncompleteReport):
            covered_reply(local_reader(signatures='local', **selectors), lambda row: prepare(row)[:0], False)

    def test_orchard_coinbase_requires_the_entire_authenticated_inventory(self):
        def prepare(row):
            # Two distinct wire-order Actions, one Sapling output, then a V1 spend.
            words = [bytes(range(128)), bytes(range(128, 256))]
            actions = b''.join(word + bytes(820 - len(word)) for word in words)
            bundle = b'\x02' + actions + b'\x02' + bytes(40 + 1 + 3 * 64)
            version = bytes.fromhex('0600008098b684d8' if ironwood else '050000800a27a726')
            layout, branch = (6, 0x37a5165b) if ironwood else (5, 0xc2d6d0b4)
            prefix = bytes(36) + bytes(range(64)) + bytes(41) + b'\x02' + version + branch.to_bytes(4, 'little')
            prefix += bytes(11) + b'\x01'
            source = (prefix + bytes(756 + 8 + 192 + 64) + (b'\x00' if ironwood else b'') + bundle
                      + b'\x01\x00\x00\x00\x01' + bytes(41 + 5))
            header = local_header(row, source)
            job = header | dict(kind=1)
            site, = row['localAuthorization']['action']['sites']
            fields = ('cv', 'nullifier', 'rk', 'cmx')
            identities = [dict(ordinal=i, **{k: word[j*32:(j+1)*32].hex() for j, k in enumerate(fields)})
                          for i, word in enumerate(words)]
            site.update(job=header | dict(kind=15 if ironwood else 11), txIndex=0, actionCount=2, rows=identities,
                        pool='ironwood' if ironwood else 'orchard')
            row['localAuthorization']['sapling'][0].update(job=header | dict(kind=6))
            note = '02' + 'ab' * 11 + '0100000000000000' + '00' * 544
            output = dict(outputIndex=0, plaintextVersion=2, recipient='ab' * 43, value=1)
            sapling = dict(job=header | dict(kind=10), ok=True, code='ok', recoveredOutputs=[output],
                           saplingRecovery=[dict(rawSha256=header['rawSha256'], outputIndex=0, sdkPlaintext=note,
                                                 branchId=branch, format=layout, start=len(prefix),
                                                 output='00' * 756, calls=[])])
            recovery = dict(job=header | dict(kind=17 if ironwood else 14), ok=True, code='ok',
                            recoveredOutputs=[dict(output, outputIndex=i, plaintextVersion=3 if ironwood else 2)
                                              for i in range(2)])
            if ironwood:
                recovery.update(ironwoodRecovery=[dict(rawSha256=header['rawSha256'], actionIndex=i,
                                                       branchId=branch, calls=[], action=actions[i*820:(i+1)*820].hex(),
                                                       sdkPlaintext='03' + note[2:]) for i in range(2)])
            else:
                recovery.update(orchardPlaintexts=[note, note])
            spend = script_row(job | dict(txIndex=1, previousOutputs=[dict(value=1, scriptPubKey='')]),
                               1, branch, dict(inputIndex=0, events=[], sha256d=[]))
            suffix = (4, 7, 12, 16, 13, 9) if ironwood else (4, 7, 12, 13, 9)
            row['normalized'].extend([script_row(job, layout, branch), sapling, recovery, spend,
                                      *(dict(job=header | dict(kind=k), ok=True, code='ok') for k in suffix)])
            row['normalized'][-2]['blockCommitment'] = source[68:100][::-1].hex()
            return []

        def alter(row, request):
            rows = row['normalized']
            sapling, recovery, spend = rows[2:5]
            sites = row['localAuthorization']['action']['sites']
            site, = sites
            if mistake == 'missing':
                rows.pop(3)
            elif mistake == 'duplicate':
                rows.insert(3, recovery)
            elif mistake == 'last-script':
                rows.pop(4)
            elif mistake == 'spend-input':
                spend['job']['previousOutputs'].clear()
                spend['scriptExecution']['inputs'].clear()
            elif mistake == 'commitment':
                rows.pop(-2)
            elif mistake == 'value':
                rows[-2].update(blockCommitment='00' * 32)
            elif mistake == 'no-value':
                rows[-2].pop('blockCommitment')
            elif mistake == 'orphan':
                sites.clear()
            elif mistake == 'ordinal':
                recovery['job']['txIndex'] = 1
            elif mistake == 'count':
                site.update(actionCount=1, rows=site['rows'][:1])
            elif mistake == 'sapling':
                sapling['recoveredOutputs'].clear()
            elif mistake == 'sapling-trace':
                sapling['saplingRecovery'][0].update(outputIndex=1)
            elif mistake == 'span':
                sapling['saplingRecovery'][0]['start'] += 1
            elif mistake == 'output-bytes':
                sapling['saplingRecovery'][0].update(output='01' * 756)
            elif mistake == 'script-version':
                rows[1]['scriptExecution']['version'] = 5 if ironwood else 6
            elif mistake == 'script-branch':
                rows[1]['scriptExecution']['branch'] += 1
            elif mistake == 'payout':
                recovery['recoveredOutputs'][1].update(value=2)
            elif mistake == 'memo':
                if ironwood:
                    recovery['ironwoodRecovery'][1].update(sdkPlaintext='02' + '00' * 563)
                else:
                    notes = recovery['orchardPlaintexts']
                    notes[1] = notes[1][:-2] + 'zz'
            elif mistake in ('cv', 'nullifier', 'rk', 'cmx'):
                site['rows'][1][mistake] = '00' * 32
            elif mistake in ('swap', 'repeat'):
                a, b = site['rows']
                site.update(rows=[dict(b, ordinal=0) if mistake == 'swap' else a, dict(a, ordinal=1)])

        errors = {None: None, 'missing': 'job schedule', 'duplicate': 'job schedule', 'last-script': 'job schedule',
                  'spend-input': 'local Script execution', 'commitment': 'job schedule', 'value': 'block commitment',
                  'no-value': 'block commitment', 'orphan': 'Action inventory', 'ordinal': 'job schedule',
                  'count': 'Action inventory', 'sapling': 'recovery inventory', 'sapling-trace': 'recovery trace',
                  'payout': 'recovery plaintext', 'memo': 'recovery plaintext',
                  'span': 'Sapling recovery span', 'output-bytes': 'original recovery bytes',
                  'script-version': 'Script execution', 'script-branch': 'Script execution',
                  **dict.fromkeys(('cv', 'nullifier', 'rk', 'cmx', 'swap', 'repeat'), 'original Orchard/Ironwood Action')}
        for ironwood in (False, True):
            for replay in (False, True):
                for mistake, error in errors.items():
                    with self.subTest(ironwood=ironwood, replay=replay, mistake=mistake):
                        reader = local_reader(modern=True, ironwood=ironwood)
                        if error:
                            with self.assertRaisesRegex(IncompleteReport, error):
                                covered_reply(reader, prepare, replay, alter)
                        else:
                            self.assertTrue(covered_reply(reader, prepare, replay, alter).commitment)

    def test_orchard_coinbase_window_does_not_exclude_ordinary_orchard(self):
        def prepare(row):
            # One Orchard Action, either in the coinbase or in transaction 1.
            version = bytes.fromhex('0600008098b684d8' if v6 else '050000800a27a726')
            tx = (version + branch.to_bytes(4, 'little') + bytes(12) + b'\x01' + bytes(820)
                  + b'\x02' + bytes(40 + 1 + 128) + (b'\x00' if v6 else b''))
            source = bytes(141) + (b'\x02\x01' + bytes(9) if ordinary else b'\x01') + tx
            header = local_header(row, source)
            index = int(ordinary)
            site, = row['localAuthorization']['action']['sites']
            site.update(job=header | dict(kind=11, txIndex=index), txIndex=index, actionCount=1,
                        rows=[dict(ordinal=0, cv='00' * 32, nullifier='00' * 32, rk='00' * 32, cmx='00' * 32)])
            row['localAuthorization']['sapling'] = []
            if ordinary:
                row['normalized'].append(script_row(header | dict(kind=1), 1, branch))
            row['normalized'].append(script_row(header | dict(kind=1, txIndex=index), 6 if v6 else 5, branch))
            if not ordinary:
                row['normalized'].append(dict(job=header | dict(kind=14), ok=True, code='ok',
                                              recoveredOutputs=[dict(outputIndex=0, plaintextVersion=2,
                                                                     recipient='00' * 43, value=0)],
                                              orchardPlaintexts=['02' + '00' * 563]))
            suffix = [4, 7] + ([12] if nu5 else []) + ([16] if cutoff else []) + ([13] if nu5 else []) + [9]
            for kind in suffix:
                receipt = dict(job=header | dict(kind=kind), ok=True, code='ok')
                if kind == 13:
                    receipt['blockCommitment'] = '00' * 32
                row['normalized'].append(receipt)
            return []

        for nu5, cutoff, v6, ordinary in ((False, False, False, False), (True, True, False, False),
                                          (True, True, True, False), (True, False, True, False),
                                          (True, True, True, True)):
            with self.subTest(nu5=nu5, cutoff=cutoff, v6=v6, ordinary=ordinary):
                branch = 0x37a5165b if cutoff else 0xc2d6d0b4 if nu5 else 0xe9ff75a6
                reader = local_reader(activations=dict(overwinter=1, sapling=1, blossom=1, heartwood=1, canopy=1,
                                                       nu5=1 if nu5 else None, nu6_3=1 if cutoff else None))
                if ordinary:
                    self.assertTrue(covered_reply(reader, prepare, False).commitment)
                else:
                    with self.assertRaisesRegex(IncompleteReport, 'ineligible local Orchard coinbase'):
                        covered_reply(reader, prepare, False)

    def test_typed_refusal_is_bound_to_attempt_not_diagnostic(self):
        def read_refusal(cause, schema=1):
            def update(body):
                body['causeSchema'] = schema
                body['attempts'][0].update(cause=cause, message='provider renamed its explanation')
            frames = physical(0, [0], alter_body=lambda body: body.update(causeSchema=1))
            frames += physical(1, [0], operation='advance', generation=1, progress=0,
                               status='refused', code='local-sapling-proof', refusal='local-sapling-proof',
                               alter_body=update)
            stream = io.BytesIO(b''.join(frames))
            reader = HistoricalReader()
            reader.read(stream, None).logical.close()
            return reader.read(stream, advance())

        cause = dict(category='rejected', code='sapling-proof', txIndex=2, itemIndex=0)
        report = read_refusal(cause)
        try:
            self.assertEqual(report.body['attempts'][0]['cause'], cause)
            self.assertFalse(report.outcome['committed'])
        finally:
            report.logical.close()
        for bad in (None, dict(cause, code='unknown'), dict(cause, category='quota'), dict(cause, txIndex=True),
                    dict(category='operational', code='provider'), dict(category='rejected', code='sapling-proof')):
            with self.subTest(bad=bad), self.assertRaisesRegex(IncompleteReport, 'cause'):
                read_refusal(bad)
        with self.assertRaisesRegex(IncompleteReport, 'schema'):
            read_refusal(cause, True)

    def test_noncommitting_replay_requires_its_refusal_and_associated_decision(self):
        for alter, message in (
            (None, None),
            (lambda body: body['attempts'][1].pop('reason'), 'missing historical refusal reason'),
            (lambda body: body['attempts'][1].update(reason='provider'), 'wrong historical replay budget refusal'),
            (lambda body: body['attempts'].pop(1), 'missing historical replay refusal'),
            (lambda body: body['attempts'].pop(), 'wrong historical decision count'),
            (lambda body: body['attempts'][-1].update(revision=1), 'different rank or revision'),
            (lambda body: body['attempts'][-1].update(rank=1), 'different rank or revision'),
            (lambda body: body.update(revision=1), 'wrong historical selection revision'),
            (lambda body: (body.update(rank=1), body['attempts'][-1].update(rank=1)), 'wrong historical publication rank'),
        ):
            with self.subTest(case=message):
                reader = HistoricalReader()
                plan = physical(0, [0])
                plan += physical(1, [0, 0], operation='workOpen', status='checked', rank=0)
                plan += physical(2, [0, 0], operation='workPlan', status='checked', rank=2)
                stream = io.BytesIO(b''.join(plan))
                reader.read(stream, None)
                reader.read(stream, work('workOpen'))
                reader.read(stream, work('workPlan'))
                frames = physical(3, [0, 0], operation='workPublish', generation=2, status='blocked',
                                  rank=2, height=0, progress=1, refusal='resource', alter_body=alter)
                reply = io.BytesIO(b''.join(frames))
                request = work('workPublish', owner=[0, 0], budget=1)
                if message is None:
                    report = reader.read(reply, request)
                    self.assertFalse(report.commitment)
                    self.assertEqual(len(report.body['attempts']), 3)
                else:
                    with self.assertRaisesRegex(IncompleteReport, message) as caught:
                        reader.read(reply, request)
                    self.assertIsNone(caught.exception.committed)

    def test_stale_selection_owner_cannot_receive_success_even_if_report_is_truncated(self):
        startup = physical(0, [0]) + physical(1, [0], operation='advance', generation=1, committed=True)
        for truncate in (True, False):
            with self.subTest(truncated=truncate):
                reader = HistoricalReader()
                wire = io.BytesIO(b''.join(startup))
                reader.read(wire, None)
                reader.read(wire, advance())
                frames = physical(2, [1, 0], operation='workPublish', generation=2,
                                  status='published', rank=0, height=1, committed=True, progress=0)
                with self.assertRaisesRegex(IncompleteReport, 'wrong historical request owner') as caught:
                    reader.read(io.BytesIO(b''.join(frames[:1] if truncate else frames)),
                                work('workPublish', generation=1, owner=[0, 0]))
                self.assertIsNone(caught.exception.committed)

    def test_truncated_switch_cannot_claim_no_commit_with_false_zero_progress(self):
        request = dict(op='switch', generation=0, observe=False, undo=[], blocks=[{}])
        for progress, committed in ((0, False), (1, True)):
            with self.subTest(progress=progress):
                reader = HistoricalReader()
                reader.read(io.BytesIO(b''.join(physical(0, [0]))), None)
                frames = physical(1, [0], operation='switch', progress=progress,
                                  generation=1, committed=committed)
                with self.assertRaises(IncompleteReport) as caught:
                    reader.read(io.BytesIO(frames[0]), request)
                if progress == 0:
                    self.assertIn('block count', str(caught.exception))
                    self.assertIsNone(caught.exception.committed)
                else:
                    self.assertIs(caught.exception.committed, True)

    def test_truncated_staged_commit_binds_owner_and_started_block_count(self):
        owner = [0, 1]
        begin = dict(op='switchBegin', generation=0, observe=False, blockCount=1, undoCount=0)
        append = dict(op='switchAppend', generation=0, observe=False, owner=owner, ordinal=0, block={})
        for requested_owner, progress, message in ((owner, 0, 'block count'), ([0, 9], 1, 'request owner')):
            with self.subTest(progress=progress, owner=requested_owner):
                reader = HistoricalReader()
                stage = dict(owner=owner, next=0, blockCount=1, undoCount=0)
                startup = physical(0, [0]) + physical(1, owner, operation='switchBegin', stage=stage)
                startup += physical(2, owner, operation='switchAppend', stage=dict(stage, next=1))
                stream = io.BytesIO(b''.join(startup))
                reader.read(stream, None)
                reader.read(stream, begin)
                reader.read(stream, append)
                frames = physical(3, owner, operation='switchCommit', generation=1,
                                  progress=progress, committed=bool(progress))
                with self.assertRaisesRegex(IncompleteReport, message) as caught:
                    reader.read(io.BytesIO(frames[0]), dict(op='switchCommit', generation=0, observe=False,
                                                          owner=requested_owner))
                self.assertIsNone(caught.exception.committed)

    def test_failed_local_capture_keeps_commitment_and_next_read(self):
        class FailingFlush(io.BytesIO):
            def flush(self):
                raise OSError('capture flush unavailable')

        class FailingWrite(io.BytesIO):
            def write(self, data):
                raise OSError('capture write unavailable')

        for sink in (FailingFlush, FailingWrite):
            with self.subTest(sink=sink):
                replies = physical(0, [0])
                replies += physical(1, [0], operation='advance', generation=1, committed=True)
                replies += physical(2, [1], operation='reportStatus', height=1)
                stream = io.BytesIO(b''.join(replies))
                reader = HistoricalReader()
                reader.read(stream, None)
                with self.assertRaisesRegex(CaptureFailure, 'local capture failed') as caught:
                    reader.read(stream, advance(), capture=sink())
                failure = caught.exception
                self.assertTrue(failure.committed)
                self.assertEqual(failure.report.body['publication']['head'], 1)
                self.assertEqual(failure.owner, (0,))
                next_report = reader.read(stream, dict(op='reportStatus'), capture=io.BytesIO())
                self.assertEqual(next_report.outcome['invocation'], 2)
                self.assertEqual(next_report.body['generation'], 1)

    def test_staged_command_binds_undo_and_blocks_to_one_generation_and_owner(self):
        requests = [dict(op='switchBegin', generation=1, observe=False, blockCount=2, undoCount=1, budget=3),
                    dict(op='switchAppend', generation=1, observe=False, owner=[1, 2], ordinal=0, undo=1),
                    dict(op='switchAppend', generation=1, observe=False, owner=[1, 2], ordinal=1, block={'raw': '01'}),
                    dict(op='switchAppend', generation=1, observe=False, owner=[1, 2], ordinal=2, block={'raw': 'ab'}),
                    dict(op='switchCommit', generation=1, observe=False, owner=[1, 2])]

        class Actor:
            def report(self, request):
                self_request = requests[self.reader.invocation - 2]
                self_test.assertEqual(request, self_request)
                i = self.reader.invocation
                stage = dict(owner=[1, 2], next=i - 2, blockCount=2, undoCount=1) if i < 6 else None
                frames = physical(i, [1, 2], operation=request['op'], stage=stage,
                                  generation=1 if i < 6 else 3, committed=i == 6,
                                  progress=2 if i == 6 else 0, height=1 if i < 6 else 2)
                return self.reader.read(io.BytesIO(b''.join(frames)), request)

        self_test = self
        actor = Actor()
        actor.reader = HistoricalReader()
        actor.reader.read(io.BytesIO(b''.join(physical(0, [0]))), None)
        actor.reader.read(io.BytesIO(b''.join(physical(1, [0], operation='advance', generation=1, committed=True))),
                          advance())
        report = staged_switch(actor, dict(op='switch', generation=1, observe=False, undo=[1],
                                           blocks=[{'raw': '01'}, {'raw': 'ab'}], budget=3))
        self.assertTrue(report.commitment)
        self.assertEqual(report.body['generation'], 3)


if __name__ == '__main__':
    unittest.main()
