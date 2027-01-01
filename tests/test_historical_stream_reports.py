import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))

from branch_sessions import BranchRows, legacy_fixture_rows
from historical_reports import HistoricalReader, PROTOCOL, ReportDeliveryFailure
from historical_stream_controls import staged_switch
from report_transport import FRAME_BYTES, IncompleteReport, SpoolArray, WorkerExit


def physical(invocation, owner, *, operation=None, generation=None, committed=False, terminal=False, stage=None,
             status=None, revision=None):
    body = dict(status=status or ('initialized' if invocation == 0 else 'ok'), progress=int(committed),
                generation=owner[0] if generation is None else generation, height=int(committed),
                head=1 if committed else None, tip='é\n\"', stage=stage, attempts=[],
                diagnostics=dict(retained=0, dropped=0, retainedBytes=0, spoolBytes=0),
                evidence=list(range(70)))
    if revision is not None:
        body['revision'] = revision
    body['publication'] = ({k: body[k] for k in ('generation', 'height', 'tip', 'head')} | dict(invocation=invocation)
                           if committed else None)
    common = dict(protocol=PROTOCOL, invocation=invocation)
    outcome = dict(common, owner=owner, status=body['status'], progress=body['progress'], committed=committed)
    if operation is not None:
        outcome['operation'] = operation

    def wire(value):
        return json.dumps(value, separators=(',', ':')).encode() + b'\n'

    raw = json.dumps(body, separators=(',', ':'), ensure_ascii=False).encode()
    split = raw.index('é'.encode()) + 1
    frames = [wire(dict(outcome, event='outcome')), wire(dict(common, event='chunk', offset=0, hex=raw[:split].hex()))]
    if terminal:
        frames.append(wire(dict(outcome, event='error', message='sink unavailable')))
    else:
        frames.append(wire(dict(common, event='chunk', offset=split, hex=raw[split:].hex())))
        frames.append(wire(dict(common, event='complete', bytes=len(raw),
                                highWater=dict(inputFrameBytes=0, outputFrameBytes=max(map(len, frames)),
                                               outputPayloadBytes=max(split, len(raw) - split)))))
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
            startup, last = reports[::2]
            self.assertEqual(startup['tip'], 'é\n\"')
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
        startup = physical(0, [0])
        normal = physical(1, [0], operation='detach', generation=1, committed=True)
        terminal = physical(1, [0], operation='detach', generation=1, committed=True, terminal=True)
        for frames, error, commitment in [(normal[:-1], IncompleteReport, True),
                                           (terminal, ReportDeliveryFailure, True),
                                           (terminal[-1:], ReportDeliveryFailure, True),
                                           ([], IncompleteReport, None)]:
            with self.subTest(error=error, frames=len(frames)):
                reader = HistoricalReader()
                reader.read(io.BytesIO(b''.join(startup)), None)
                with self.assertRaises(error) as caught:
                    reader.read(io.BytesIO(b''.join(frames)), dict(op='detach'))
                self.assertIs(type(caught.exception), error)
                self.assertIs(caught.exception.committed, commitment)
        reader = HistoricalReader()
        reader.read(io.BytesIO(b''.join(startup)), None)
        with self.assertRaises(ReportDeliveryFailure):
            reader.read(io.BytesIO(b''.join(terminal)), dict(op='detach'))
        recovered = reader.read(io.BytesIO(b''.join(physical(2, [1], operation='reportStatus'))),
                                dict(op='reportStatus'))
        self.assertEqual(recovered.body['generation'], 1)
        self.assertFalse(recovered.commitment)
        reader = HistoricalReader()
        reader.read(io.BytesIO(b''.join(startup)), None)
        reader.read(io.BytesIO(b''.join(normal)), dict(op='detach'))
        with self.assertRaises(WorkerExit) as caught:
            reader.exited(3)
        self.assertIs(caught.exception.committed, True)
        self.assertEqual(caught.exception.invocation, 1)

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
                                  generation=0 if i < 5 else 2, committed=i == 5)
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
