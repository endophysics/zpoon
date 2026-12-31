import hashlib
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

TOOLS = Path(__file__).resolve().parents[1] / 'tools'
sys.path.insert(0, str(TOOLS))

from bonsai_session import Session
from nu8_reports import (FRAME_BYTES, PROTOCOL, IncompleteReport, WorkerExit, canonical_sha, captured, identical)
from v7_digest_json import encoded


def physical(body, *, invocation=0, width=4096, committed=False, pieces=None):
    owner = body.get('owner', [body.get('session'), body.get('generation')])
    header = dict(protocol=PROTOCOL, invocation=invocation)
    outcome = dict(header, event='outcome', owner=owner, status=body['status'],
                   progress=body['progress'], committed=committed)
    if 'operation' in body:
        outcome['operation'] = body['operation']
    first = encoded(outcome)
    yield first
    contents = json.dumps(body, ensure_ascii=False, separators=(',', ':'), sort_keys=True).encode()
    offset = 0
    frame = len(first)
    peak = 0
    for data in (pieces if pieces is not None else (contents[i:i+width] for i in range(0, len(contents), width))):
        wire = encoded(dict(header, event='chunk', offset=offset, hex=data.hex()))
        yield wire
        offset += len(data)
        peak, frame = max(peak, len(data)), max(frame, len(wire))
    yield encoded(dict(header, event='complete', bytes=offset,
                       highWater=dict(outputPayloadBytes=peak, outputFrameBytes=frame, inputFrameBytes=0)))


class Reports(unittest.TestCase):
    def setUp(self):
        self.body = {'session': 7, 'generation': 2, 'status': 'ok', 'progress': 1,
                     'observed': {'typed': [dict(script='51', kind='legacy', value=i) for i in range(161)],
                                  'nullifiers': [[i, i] for i in range(173)],
                                  'lockboxes': [7, 11], 'note': 'é 🐝 \\"\r\n'}}

    def test_fragmented_utf8_and_escaping(self):
        # Single-byte payload fragments split UTF-8, escapes, keys and numbers.
        for width in (1, 67, 4096):
            report, = captured(BytesIO(b''.join(physical(self.body, width=width))))
            self.assertTrue(identical(report.body, self.body))
            self.assertEqual(canonical_sha(report.body), hashlib.sha256(encoded(self.body)).hexdigest())
            self.assertEqual(report.body['observed']['typed'][150]['value'], 150)
            self.assertEqual(report.body['observed']['nullifiers'][-1], [172, 172])
            self.assertLessEqual(report.high_water['outputPayloadBytes'], width)

    def test_incomplete_report_is_not_a_verdict(self):
        for committed in (False, True):
            with self.subTest(committed=committed):
                pieces = list(physical(self.body, committed=committed))
                with self.assertRaises(IncompleteReport) as err:
                    list(captured(BytesIO(b''.join(pieces[:-1]) + b'{"event":')))
                self.assertIs(err.exception.committed, committed)
                self.assertEqual(err.exception.owner, (7, 2))
                self.assertIn('do not resubmit' if committed else 'no publication committed', str(err.exception))

    def test_detach_outcome_survives_interrupted_observation(self):
        for status, committed, owner in (('checked', True, [7, 4, 9]), ('wrongContext', False, [7, 3, 9])):
            with self.subTest(status=status):
                body = dict(owner=owner, status=status, operation='detach', progress=0)
                frames = list(physical(body, committed=committed))
                report, = captured(BytesIO(b''.join(frames)))
                self.assertEqual(report.outcome['operation'], 'detach')
                self.assertIs(report.outcome['committed'], committed)
                with self.assertRaises(IncompleteReport) as err:
                    list(captured(BytesIO(frames[0])))
                self.assertEqual(err.exception.owner, tuple(owner))
                self.assertIs(err.exception.committed, committed)

    def test_selector_commit_contradiction_is_not_rollback_advice(self):
        for operation, status, committed, progress in (
                ('publish', 'published', False, 1), ('detach', 'checked', False, 0),
                ('detach', 'wrongContext', True, 0), ('detach', 'published', True, 0),
                ('detach', 'checked', True, 1), ('publish', 'checked', False, 0),
                (None, 'published', False, 1)):
            with self.subTest(operation=operation, status=status, committed=committed, progress=progress):
                body = dict(owner=[7, 4, 9], status=status, progress=progress)
                if operation is not None:
                    body['operation'] = operation
                frames = list(physical(body, committed=committed))
                for wire in (frames[0], b''.join(frames)):
                    with self.assertRaisesRegex(IncompleteReport, 'publication unknown') as err:
                        list(captured(BytesIO(wire)))
                    self.assertIsNone(err.exception.committed)
                    self.assertEqual(err.exception.owner, (7, 4, 9))

    def test_outcome_and_body_cannot_disagree_on_detach(self):
        body = dict(owner=[7, 4, 9], status='checked', operation='detach', progress=0)
        changed = dict(body)
        del changed['operation']
        frames = physical(body, committed=True, pieces=[encoded(changed).rstrip(b'\n')])
        with self.assertRaisesRegex(IncompleteReport, 'outcome/body mismatch') as err:
            list(captured(BytesIO(b''.join(frames))))
        self.assertIsNone(err.exception.committed)

    def test_old_selector_checked_capture_is_readable_but_has_no_safe_retry_claim(self):
        body = dict(owner=[7, 4, 9], status='checked', progress=0)
        frames = list(physical(body))
        report, = captured(BytesIO(b''.join(frames)))
        self.assertTrue(identical(report.body, body))
        with self.assertRaisesRegex(IncompleteReport, 'publication unknown') as err:
            list(captured(BytesIO(frames[0])))
        self.assertIsNone(err.exception.committed)

    def test_nonzero_shutdown_keeps_completed_commit(self):
        blob = b''.join(physical(self.body, committed=True))
        with tempfile.TemporaryDirectory() as d:
            capture = Path(d) / 'capture'
            capture.write_bytes(blob)
            code = 'import sys; sys.stdout.buffer.write(open(sys.argv[1],"rb").read()); sys.exit(7)'
            with Session([sys.executable, '-c', code, capture]) as worker:
                self.assertTrue(identical(worker.receive(), self.body))
                with self.assertRaises(WorkerExit) as err:
                    worker.finish()
                self.assertTrue(err.exception.committed)
                self.assertIn('after complete NU8 report', str(err.exception))

    def test_caller_frame_resource_is_operational(self):
        data = b''.join(physical(self.body, committed=True))
        with self.assertRaises(IncompleteReport) as err:
            list(captured(BytesIO(data), frame_bytes=256))
        self.assertTrue(err.exception.committed)
        report, = captured(BytesIO(data))
        self.assertTrue(identical(report.body, self.body))

    def test_child_exit_before_terminal_preserves_only_acknowledged_commit(self):
        frames = list(physical(self.body, invocation=1, committed=True))
        boot = b''.join(physical(dict(self.body, status='initialized', progress=0)))
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / 'boot').write_bytes(boot)
            code = '''import sys
root = sys.argv[1]
with open(root + "/boot", "rb") as source:
    sys.stdout.buffer.write(source.read())
sys.stdout.buffer.flush()
sys.stdin.buffer.readline()
with open(root + "/partial", "rb") as source:
    sys.stdout.buffer.write(source.read())
sys.exit(1)
'''
            for outcome_began in (False, True):
                (root / 'partial').write_bytes(b''.join(frames[:-1]) if outcome_began else b'')
                with Session([sys.executable, '-c', code, root], stdout_path=root / 'capture') as worker:
                    worker.receive()
                    with self.assertRaises(IncompleteReport) as err:
                        worker.exchange(encoded({'op': 'publish'}))
                    self.assertIs(err.exception.committed, True if outcome_began else None)
                    self.assertEqual(err.exception.invocation, 1)
                self.assertEqual((root / 'capture').read_bytes(), boot + (root / 'partial').read_bytes())

    def test_foreign_completion_keeps_commit_boundary(self):
        frames = list(physical(self.body, width=256, committed=True))
        foreign = json.loads(frames[-1])
        foreign['invocation'] += 1
        with self.assertRaises(IncompleteReport) as err:
            list(captured(BytesIO(b''.join(frames[:-1]) + encoded(foreign))))
        self.assertIs(err.exception.committed, True)

    def test_trailing_or_duplicate_logical_content_never_completes(self):
        logical = json.dumps(self.body, ensure_ascii=False).encode()
        for data in (logical + b'{}', logical[:-1] + b',"session":7}'):
            with self.assertRaises(IncompleteReport):
                list(captured(BytesIO(b''.join(physical(self.body, pieces=[
                    data[i:i+500] for i in range(0, len(data), 500)])))))

    def test_supervisor_reports_real_buffer_and_bounded_diagnostics(self):
        pre = dict(self.body, status='operational', progress=0)
        end = dict(self.body, generation=3)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            for i, body in enumerate((pre, end)):
                (path / str(i)).write_bytes(b''.join(physical(body, invocation=i, committed=bool(i))))
            code = ('import os,sys,shutil; root=sys.argv[1]; '
                    "os.write(2,b'x'*100); "
                    "shutil.copyfileobj(open(root+'/0','rb'),sys.stdout.buffer); sys.stdout.buffer.flush(); "
                    "sys.stdin.buffer.readline(); "
                    "shutil.copyfileobj(open(root+'/1','rb'),sys.stdout.buffer)")
            with patch('bonsai_session.MAX_STDERR', 24), Session(
                    [sys.executable, '-c', code, d], stdout_path=path / 'capture', stderr_path=path / 'error',
                    streaming_start=True) as worker:
                self.assertEqual(worker.receive()['status'], 'operational')
                self.assertFalse(worker.outcome['committed'])
                self.assertTrue(identical(worker.exchange(encoded({'op': 'observe'})), end))
                self.assertTrue(worker.outcome['committed'])
                worker.finish()
                stats = worker.observation
                self.assertEqual(stats['stderrDroppedBytes'], 76)
                self.assertGreater(stats['stdoutBufferBytes'], 0)
                self.assertLessEqual(stats['stdoutBufferBytes'], FRAME_BYTES + 65536)
            self.assertEqual((path / 'error').read_bytes(), b'x' * 24)
            self.assertEqual(stats['stdoutBytes'], (path / 'capture').stat().st_size)

    def test_early_reply_during_write_uses_disk_not_the_pipe_buffer(self):
        startup = dict(self.body, generation=0, status='initialized', progress=0)
        refusal = dict(self.body, generation=0, status='operational', progress=0, note='x' * 200000)
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / 'startup').write_bytes(b''.join(physical(startup)))
            (root / 'refusal').write_bytes(b''.join(physical(refusal, invocation=1)))
            code = '''import sys, shutil
root = sys.argv[1]
def emit(name):
    with open(root + name, "rb") as source:
        shutil.copyfileobj(source, sys.stdout.buffer)
    sys.stdout.buffer.flush()
emit("/startup")
sys.stdin.buffer.read(1)
emit("/refusal")
sys.stdin.buffer.readline()
'''
            # The worker deliberately cannot consume the large request until
            # its refusal has fully drained. The supervisor must not deadlock
            # or buffer an entire physical report while writing that request.
            with Session([sys.executable, '-c', code, root], step_timeout=5) as worker:
                worker.receive()
                received = worker.exchange(encoded({'sourceHex': '00' * 200000}))
                self.assertTrue(identical(received, refusal))
                self.assertFalse(worker.outcome['committed'])
                self.assertGreater(worker.observation['stdoutPendingSpoolBytes'], FRAME_BYTES)
                self.assertLessEqual(worker.observation['stdoutBufferBytes'], FRAME_BYTES + 65536)
                worker.finish()

    def test_staged_switch_keeps_one_owner_and_invocation(self):
        initial = dict(self.body, status='initialized', progress=0, generation=0)
        with tempfile.TemporaryDirectory() as d:
            boot = Path(d) / 'boot'
            boot.write_bytes(b''.join(physical(initial)))
            result = Path(d) / 'result'
            result.write_bytes(b''.join(physical(self.body, committed=True, invocation=1)))
            transcript = Path(d) / 'requests'
            code = ('import json,sys; '
                    "sys.stdout.buffer.write(open(sys.argv[1],'rb').read()); sys.stdout.buffer.flush(); "
                    "sent=open(sys.argv[3],'wb'); "
                    'exec("for frame in sys.stdin.buffer:\\n sent.write(frame)\\n if json.loads(frame)[\'op\']==\'switchEnd\': break"); '
                    "sent.close(); sys.stdout.buffer.write(open(sys.argv[2],'rb').read())")
            with Session([sys.executable, '-c', code, boot, result, transcript]) as worker:
                boot = worker.receive()
                self.assertEqual(boot['generation'], 0)
                self.assertEqual(worker.exchange_json(dict(op='switch', session=7, generation=0,
                                                            detach=[4, 3], blocks=[{'sourceHex': '00', 'receivedAt': 0}]))['generation'], 2)
                self.assertEqual(worker.outcome['invocation'], 1)
                worker.finish()
            rows = [json.loads(row) for row in transcript.read_bytes().splitlines()]
            self.assertEqual([row['op'] for row in rows],
                             ['switchBegin', 'switchDetach', 'switchDetach', 'switchBlock', 'switchEnd'])
            self.assertEqual([(row['session'], row['generation']) for row in rows], [(7, 0)] * 5)
            self.assertEqual([rows[1]['handle'], rows[2]['handle']], [4, 3])

    def test_noncanonical_switch_reaches_worker_verbatim(self):
        startup = dict(self.body, generation=0, status='initialized', progress=0)
        refused = dict(startup, status='operational')
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / 'startup').write_bytes(b''.join(physical(startup)))
            (root / 'reply').write_bytes(b''.join(physical(refused, invocation=1)))
            code = '''import sys
root = sys.argv[1]
def emit(name):
    with open(root + name, "rb") as source:
        sys.stdout.buffer.write(source.read())
    sys.stdout.buffer.flush()
emit("/startup")
with open(root + "/received", "wb") as target:
    target.write(sys.stdin.buffer.readline())
emit("/reply")
'''
            request = b'{"op":"switch", "session":7,"generation":0,"detach":[],"blocks":[]}\n'
            with Session([sys.executable, '-c', code, root]) as worker:
                worker.receive()
                self.assertEqual(worker.exchange(request)['status'], 'operational')
                worker.finish()
            self.assertEqual((root / 'received').read_bytes(), request)

    def test_spooled_provider_requires_successful_complete_output(self):
        exchange = TOOLS / 'nu8_transport_exchange.py'
        with tempfile.TemporaryDirectory() as d:
            source, out = Path(d) / 'source', Path(d) / 'response'
            data = (b'{"message":"' + 'é'.encode() * 40001 + b'\\n"}\n')
            source.write_bytes(data)
            echo = 'import sys; sys.stdout.buffer.write(sys.stdin.buffer.read())'

            def invoke(option, code, limit=len(data)):
                p = subprocess.run([sys.executable, '-I', '-S', '-B', exchange, option, '2000', str(limit), '1024',
                                    source, out, sys.executable, '-c', code], capture_output=True, timeout=5)
                self.assertEqual(p.stdout, b'')
                self.assertEqual(p.stderr, b'')
                return p.returncode

            self.assertEqual(invoke('--spool', echo + '; sys.exit(1)'), 13)
            self.assertEqual(out.stat().st_size, 0)
            self.assertEqual(invoke('--spool', echo, len(data) - 1), 14)
            self.assertEqual(out.stat().st_size, 0)
            self.assertEqual(invoke('--json-spool', 'import sys; sys.stdin.buffer.read(); print(\'{"a":1,"a":2}\')'), 16)
            self.assertEqual(out.stat().st_size, 0)
            self.assertEqual(invoke('--json-spool', echo), 0)
            self.assertEqual(out.read_bytes(), data)

    def test_spooled_pq_keeps_identity_and_exact_reply(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            exchange = TOOLS / 'nu8_transport_exchange.py'
            executable, lock, source, out = (root / x for x in ('pq', 'lock', 'request', 'reply'))
            executable.write_text(f'#!{sys.executable}\nimport sys\nsys.stdout.buffer.write(sys.stdin.buffer.read())\n')
            executable.chmod(0o700)
            lock.write_bytes(b'locked provider dependencies\n')
            source.write_bytes(b'{"verdict":false}\n')
            binary = hashlib.sha256(executable.read_bytes()).hexdigest()
            dependencies = hashlib.sha256(lock.read_bytes()).hexdigest()

            def run(key):
                return subprocess.run([sys.executable, '-I', '-S', '-B', exchange, '--pq-spool', '4096',
                                       source, out, executable, binary, key, lock], capture_output=True, timeout=7)

            failed = run('0' * 64)
            self.assertEqual((failed.returncode, failed.stdout), (10, b''))
            self.assertFalse(out.exists())
            success = run(dependencies)
            self.assertEqual((success.returncode, success.stdout), (0, b''))
            self.assertEqual(out.read_bytes(), source.read_bytes())


if __name__ == '__main__':
    unittest.main()
