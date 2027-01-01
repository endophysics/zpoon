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
                stage=stage, attempts=[], evidence=list(range(70)), unicode=selected_tip)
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
    for offset in range(progress + (refusal is not None)):
        checked = offset < progress
        block_height = height - progress + offset + 1 if committed else offset + 1
        tip = selected_tip if offset == progress - 1 else '11' * 32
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


def local_reader(*, modern):
    def configure(body):
        start = 1 if modern else None
        activations = dict(sapling=start, heartwood=start, nu5=start, nu6_3=None)
        profile = dict(profileSha256='22' * 32, consensus=dict(activations=activations))
        body.update(verdicts='local', state=dict(profile=profile))
    reader = HistoricalReader()
    reader.read(io.BytesIO(b''.join(physical(0, [0], alter_body=configure))), None)
    return reader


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
        def local(row, replay):
            row['mode'].update(hash='local', localSprout=True, treeOperations='local', coinbaseRecovery='local',
                               orchardRecovery='local', script='combined', verdicts='local', sproutGroth16Mode='local')
            header = row['normalized'][0]
            # One V1 and one effective-V2 occurrence with a single JoinSplit.
            source = bytes(141) + b'\x02\x01' + bytes(9) + b'\x02' + bytes(9) + b'\x01' + bytes(1802 + 96)
            row['sourceHex'] = source.hex()
            header['job'].update(rawSha256=sha256(source).hexdigest(), joinSplitIndex=0, previousOutputs=[])
            job = header['job'] | dict(kind=1)
            second = job | dict(txIndex=1)
            script = dict(job=job, ok=True, scriptExecution=dict(job=job, inputs=[]))
            spend = dict(job=second, ok=True, scriptExecution=dict(job=second, inputs=[]))
            signature, proof = [dict(job=second | dict(kind=k), ok=True) for k in (2, 3)]
            row['localAuthorization']['action']['sites'] = []
            row['localAuthorization']['sapling'] = []
            row['normalized'].extend([script, spend, signature, proof,
                                      *(dict(job=job | dict(kind=k), ok=True) for k in (8, 4))])
            row['supplied'] = row['normalized'] if replay else [signature, proof]

        for replay, mistake in ((False, None), (True, None), (False, 'native'), (False, 'missing'),
                                (True, 'missing'), (False, 'trace')):
            with self.subTest(replay=replay, mistake=mistake):
                def amend(body):
                    row = body['attempts'][0]
                    local(row, replay)
                    if mistake == 'native':
                        row['supplied'].insert(0, row['normalized'][0])
                    elif mistake == 'missing':
                        row['supplied'] = []
                    elif mistake == 'trace':
                        row['normalized'][1]['scriptExecution'].update(job={})

                reader = local_reader(modern=False)
                request = work('workPublish', owner=[0, 0]) if replay else advance()
                extra = dict(status='published', rank=1) if replay else {}
                frames = physical(1, [0, 0] if replay else [0], operation=request['op'], generation=1,
                                  committed=True, alter_body=amend, **extra)
                stream = io.BytesIO(b''.join(frames))
                if mistake:
                    with self.assertRaisesRegex(IncompleteReport, 'historical input job|local Script execution'):
                        reader.read(stream, request)
                else:
                    self.assertTrue(reader.read(stream, request).commitment)

    def test_orchard_coinbase_requires_the_entire_authenticated_inventory(self):
        def amend(body):
            row = body['attempts'][0]
            row['mode'].update(hash='local', localSprout=True, treeOperations='local', coinbaseRecovery='local',
                               orchardRecovery='local', script='combined', verdicts='local', sproutGroth16Mode='local')
            header = row['normalized'][0]['job']
            # One V5 coinbase Action and a final legacy transaction.
            source = (bytes(141) + b'\x02' + bytes.fromhex('050000800a27a726') + bytes(16) + b'\x01'
                      + bytes(820) + b'\x02' + bytes(40 + 1 + 128) + b'\x01' + bytes(9))
            row['sourceHex'] = source.hex()
            header.update(rawSha256=sha256(source).hexdigest(), joinSplitIndex=0, previousOutputs=[])
            job = header | dict(kind=1)
            script = dict(job=job, ok=True, scriptExecution=dict(job=job, inputs=[]))
            site, = row['localAuthorization']['action']['sites']
            site.update(job=header | dict(kind=11), txIndex=0, actionCount=1, rows=[dict(ordinal=0)])
            row['localAuthorization']['sapling'] = []
            note = '02' + 'ab' * 11 + '0100000000000000' + '00' * 544
            output = dict(outputIndex=0, plaintextVersion=2, recipient='ab' * 43, value=1)
            recovery = dict(job=header | dict(kind=14), ok=True, recoveredOutputs=[output], orchardPlaintexts=[note])
            second = job | dict(txIndex=1)
            spend = dict(job=second, ok=True, scriptExecution=dict(job=second, inputs=[]))
            row['normalized'].extend([script, recovery, spend,
                                      *(dict(job=job | dict(kind=k), ok=True) for k in (4, 7, 12, 13, 9))])
            if mistake == 'missing':
                row['normalized'].pop(2)
            elif mistake == 'duplicate':
                row['normalized'].insert(2, recovery)
            elif mistake == 'last-script':
                row['normalized'].pop(3)
            elif mistake == 'commitment':
                row['normalized'].pop(-2)
            elif mistake == 'orphan':
                row['localAuthorization']['action']['sites'] = []
            elif mistake == 'ordinal':
                recovery['job']['txIndex'] = 1
            elif mistake == 'count':
                site.update(actionCount=2, rows=[dict(ordinal=0), dict(ordinal=1)])
            elif mistake == 'memo':
                recovery['orchardPlaintexts'] = [note[:-2] + 'zz']
            row['supplied'] = row['normalized'] if replay else []

        for replay in (False, True):
            for mistake in (None, 'missing', 'duplicate', 'orphan', 'ordinal', 'count', 'memo',
                            'last-script', 'commitment'):
                with self.subTest(replay=replay, mistake=mistake):
                    reader = local_reader(modern=True)
                    request = work('workPublish', owner=[0, 0]) if replay else advance()
                    frames = physical(1, [0, 0] if replay else [0], operation=request['op'], generation=1,
                                      committed=True, alter_body=amend, **(dict(status='published', rank=1) if replay else {}))
                    stream = io.BytesIO(b''.join(frames))
                    if mistake:
                        with self.assertRaisesRegex(IncompleteReport, 'Orchard|job schedule'):
                            reader.read(stream, request)
                    else:
                        self.assertTrue(reader.read(stream, request).commitment)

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
