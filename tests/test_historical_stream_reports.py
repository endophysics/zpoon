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


def physical(invocation, owner, *, operation=None, generation=None, committed=False, terminal=False, stage=None,
             status=None, revision=None, height=None, progress=None, alter_body=None, alter_outcome=None):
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
    if revision is not None:
        body['revision'] = revision
    identity = {k: body[k] for k in ('generation', 'height', 'tip', 'head')} | dict(invocation=invocation)
    body['publication'] = identity.copy() if committed else None
    common = dict(protocol=PROTOCOL, invocation=invocation)
    command = dict(invocation=invocation, owner=owner)
    if operation is not None:
        command['operation'] = operation
    outcome = dict(command, protocol=PROTOCOL, status=body['status'], progress=progress, committed=committed)
    parent = genesis_tip
    for offset in range(progress):
        block_height = height - progress + offset + 1
        tip = selected_tip if offset == progress - 1 else '11' * 32
        source = b'\xab'
        job = dict(kind=0, height=block_height, parentHash=parent, blockHash=tip, profileSha256='22' * 32,
                   rawSha256=sha256(source).hexdigest(), txIndex=0)
        header = dict(job=job, ok=True)
        sapling = dict(job=job | dict(kind=6, txIndex=1), spendProofs=[], outputProofs=[dict(ordinal=0)])
        action = dict(job=job | dict(kind=11, txIndex=2), pool='orchard', txIndex=2, signaturePolicy='local-redpallas')
        body['attempts'].append(dict(command, kind='attempt', status='checked', reason='ok', receivedAt=4,
                                     generation=owner[0] + offset, parent=parent, height=block_height,
                                     profileSha256=job['profileSha256'], sourceHex=source.hex(),
                                     mode=dict(localSapling=True, action='local-action-authorization'),
                                     supplied=[header], normalized=[header],
                                     localAuthorization=dict(sapling=[sapling],
                                                             action=dict(fullCoverage=True, sites=[action]))))
        parent = tip
    if committed:
        body['attempts'].append(dict(command, kind='decision', status=body['status'], progress=progress,
                                     committed=True, selected=identity, reason=body['status']))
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


class HistoricalReports(unittest.TestCase):
    def test_fragmented_capture_keeps_arrays_after_later_reports(self):
        startup = physical(0, [0])
        next_frames = physical(1, [0], operation='advance', generation=1, committed=True)
        last_frames = physical(2, [1], operation='reportStatus')
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'capture.jsonl'
            path.write_bytes(b''.join(startup + next_frames + last_frames))
            reports = BranchRows(path, [dict(op='advance'), dict(op='reportStatus')])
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
                    reader.read(io.BytesIO(b''.join(frames)), dict(op='advance'))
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
        sent = [dict(op='advance'), dict(op='reportStatus')]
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
        frames = physical(0, [0]) + physical(1, [0, 0], operation='workOpen', status='checked', revision=0)
        frames += physical(2, [0, 0], operation='workReceive', status='pending', revision=1)
        frames += physical(3, [0, 0], operation='workPublish', status='published', generation=1,
                           revision=1, committed=True)
        stream = io.BytesIO(b''.join(frames))
        reader.read(stream, None)
        reader.read(stream, dict(op='workOpen'))
        reader.read(stream, dict(op='workReceive'))
        with self.assertRaisesRegex(IncompleteReport, 'selection revision') as caught:
            reader.read(stream, dict(op='workPublish'))
        self.assertIsNone(caught.exception.committed)

    def test_truncated_terminal_and_completed_exit_are_distinct(self):
        startup = physical(0, [0]) + physical(1, [0], operation='advance', generation=1, committed=True)
        normal = physical(2, [1], operation='detach', generation=2, committed=True)
        terminal = physical(2, [1], operation='detach', generation=2, committed=True, terminal=True)
        request = dict(op='detach', undo=[1])

        def started():
            reader = HistoricalReader()
            stream = io.BytesIO(b''.join(startup))
            reader.read(stream, None)
            reader.read(stream, dict(op='advance'))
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
                           status='published', progress=2)
        frames += physical(2, [2, 0], operation='workPublish', status='stale', height=2)
        stream = io.BytesIO(b''.join(frames))
        reader = HistoricalReader()
        reader.read(stream, None)
        publication = reader.read(stream, dict(op='workPublish'))
        self.assertTrue(publication.commitment)
        self.assertEqual(publication.body['publication']['head'], 2)
        self.assertEqual([row['generation'] for row in checked_attempts(publication.body)], [0, 1])
        stale = reader.read(stream, dict(op='workPublish'))
        self.assertFalse(stale.commitment)
        self.assertIsNone(stale.body['publication'])

    def test_contradictory_published_outcome_never_gives_rollback_advice(self):
        frames = physical(1, [0, 0], operation='workPublish', generation=2, committed=True,
                          status='published', progress=2, alter_outcome=lambda row: row.update(committed=False))
        reader = HistoricalReader()
        reader.read(io.BytesIO(b''.join(physical(0, [0]))), None)
        with self.assertRaisesRegex(IncompleteReport, 'contradictory historical publication') as caught:
            reader.read(io.BytesIO(frames[0]), dict(op='workPublish'))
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
                                  status='published', progress=2, alter_body=alter)
                with self.assertRaisesRegex(IncompleteReport, message) as caught:
                    reader.read(io.BytesIO(b''.join(frames)), dict(op='workPublish'))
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
                    reader.read(io.BytesIO(b''.join(frames)), dict(op='advance'))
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
                    reader.read(stream, dict(op='advance'), capture=sink())
                failure = caught.exception
                self.assertTrue(failure.committed)
                self.assertEqual(failure.report.body['publication']['head'], 1)
                self.assertEqual(failure.owner, (0,))
                next_report = reader.read(stream, dict(op='reportStatus'), capture=io.BytesIO())
                self.assertEqual(next_report.outcome['invocation'], 2)
                self.assertEqual(next_report.body['generation'], 1)

    def test_staged_command_binds_undo_and_blocks_to_one_generation_and_owner(self):
        requests = [dict(op='switchBegin', generation=0, observe=False, blockCount=2, undoCount=1, budget=3),
                    dict(op='switchAppend', generation=0, observe=False, owner=[0, 1], ordinal=0, undo=13),
                    dict(op='switchAppend', generation=0, observe=False, owner=[0, 1], ordinal=1, block={'raw': '01'}),
                    dict(op='switchAppend', generation=0, observe=False, owner=[0, 1], ordinal=2, block={'raw': 'ab'}),
                    dict(op='switchCommit', generation=0, observe=False, owner=[0, 1])]

        class Actor:
            def report(self, request):
                self_request = requests[self.reader.invocation - 1]
                self_test.assertEqual(request, self_request)
                i = self.reader.invocation
                stage = dict(owner=[0, 1], next=i - 1, blockCount=2, undoCount=1) if i < 5 else None
                frames = physical(i, [0, 1], operation=request['op'], stage=stage,
                                  generation=0 if i < 5 else 2, committed=i == 5, progress=2 if i == 5 else 0)
                return self.reader.read(io.BytesIO(b''.join(frames)), request)

        self_test = self
        actor = Actor()
        actor.reader = HistoricalReader()
        actor.reader.read(io.BytesIO(b''.join(physical(0, [0]))), None)
        report = staged_switch(actor, dict(op='switch', generation=0, observe=False, undo=[13],
                                           blocks=[{'raw': '01'}, {'raw': 'ab'}], budget=3))
        self.assertTrue(report.commitment)
        self.assertEqual(report.body['generation'], 2)


if __name__ == '__main__':
    unittest.main()
