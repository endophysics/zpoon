"""Fast adversarial controls for the shared worker protocol."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import bonsai_session as session


class Sessions(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.out = self.root / 'stdout'
        self.err = self.root / 'stderr'

    def worker(self, code, timeout=0.4):
        return session.Session([sys.executable, '-u', '-c', code], cwd=self.root,
                               timeout=2, step_timeout=timeout,
                               stdout_path=self.out, stderr_path=self.err)

    def test_healthy_exact_capture_and_one_shot(self):
        code = "import sys; print('{\"ready\":true}', flush=True); s=sys.stdin.buffer.read(); sys.stderr.write('diagnostic\\n'); print(s.decode().strip(), flush=True)"
        with self.worker(code) as s:
            self.assertEqual(s.receive(), {'ready': True})
            s.send(b'{"n":1}\n')
            s.close_input()
            s.close_input()
            self.assertEqual(s.receive(), {'n': 1})
            self.assertEqual(s.finish(), 'diagnostic\n')
        self.assertEqual(self.out.read_bytes(), b'{"ready":true}\n{"n":1}\n')
        self.assertEqual(self.err.read_bytes(), b'diagnostic\n')

    def test_exchange(self):
        code = "import sys; print('{}', flush=True); print(sys.stdin.readline().strip(), flush=True)"
        with self.worker(code) as s:
            self.assertEqual(s.receive(), {})
            self.assertEqual(s.exchange(b'{"ok":false}\n'), {'ok': False})
            self.assertEqual(s.finish(), '')

    def test_failures(self):
        cases = [
            ("print('{bad}', flush=True)", 'malformed JSON frame', 'receive'),
            ("import sys; sys.stdout.buffer.write(b'{}\\r\\n')", 'malformed JSON frame', 'receive'),
            ("import sys; sys.stdout.buffer.write(b'\\xff\\xfe{\\0}\\0\\n')", 'malformed JSON frame', 'receive'),
            ("import sys; print('{}'); sys.stderr.buffer.write(b'\\xff')", 'non-UTF-8', 'finish'),
            ("print('{\"a\":1,\"a\":2}', flush=True)", 'malformed JSON frame', 'receive'),
            ("import time; time.sleep(3)", 'timeout', 'receive'),
            ("pass", 'early stdout EOF', 'receive'),
            ("import sys; sys.stdout.write('{}'); sys.stdout.flush()", 'unterminated', 'receive'),
            ("import sys; print('{}', flush=True); sys.exit(7)", 'nonzero exit', 'finish'),
            ("print('{}', flush=True); print('{}', flush=True)", 'surplus stdout', 'finish'),
            ("import time; print('{}', flush=True); time.sleep(.1); print('extra', flush=True)", 'surplus stdout', 'finish'),
            ("import time; print('{}', flush=True); input(); time.sleep(3)", 'timeout', 'exchange'),
        ]
        for code, error, operation in cases:
            with self.subTest(error=error, operation=operation):
                with self.assertRaisesRegex(session.ProtocolError, error):
                    with self.worker(code) as s:
                        if operation != 'receive':
                            s.receive()
                        if operation == 'receive':
                            s.receive()
                        elif operation == 'exchange':
                            s.exchange(b'{}\n')
                        else:
                            s.finish()
                self.assertIsNotNone(s.proc.poll())

    def test_capture_surplus_and_partial_on_failure(self):
        with self.assertRaisesRegex(session.ProtocolError, 'surplus stdout'):
            with self.worker("import time; print('{}', flush=True); time.sleep(.1); print('surplus', flush=True)") as s:
                s.receive()
                s.finish()
        self.assertEqual(self.out.read_bytes(), b'{}\nsurplus\n')
        with self.assertRaisesRegex(session.ProtocolError, 'timeout'):
            with self.worker("import sys,time; sys.stdout.write('{partial'); sys.stdout.flush(); sys.stderr.write('trace'); sys.stderr.flush(); time.sleep(3)") as s:
                s.receive()
        self.assertEqual(self.out.read_bytes(), b'{partial')
        self.assertEqual(self.err.read_bytes(), b'trace')

    def test_limits_and_stalled_write(self):
        with patch.object(session, 'MAX_STDOUT', 32):
            with self.assertRaisesRegex(session.ProtocolError, 'stdout output limit'):
                with self.worker("print('x'*100, flush=True)") as s:
                    s.receive()
        with patch.object(session, 'MAX_FRAME', 32):
            with self.assertRaisesRegex(session.ProtocolError, 'frame limit'):
                with self.worker("print('x'*100, flush=True)") as s:
                    s.receive()
        with patch.object(session, 'MAX_STDERR', 32):
            with self.assertRaisesRegex(session.ProtocolError, 'stderr output limit'):
                with self.worker("import sys,time; sys.stderr.write('e'*100); sys.stderr.flush(); time.sleep(3)") as s:
                    s.receive()
        with self.assertRaisesRegex(session.ProtocolError, 'timeout'):
            with self.worker("import time; print('{}', flush=True); time.sleep(3)") as s:
                s.receive()
                s.exchange(b'"' + b'x' * (4 * 1024 * 1024) + b'"\n')
        self.assertIsNotNone(s.proc.poll())

    def test_large_valid_frame(self):
        code = "print('\\\"' + 'x'*(2*1024*1024) + '\\\"', flush=True)"
        with self.worker(code, timeout=2) as s:
            self.assertEqual(len(s.receive()), 2 * 1024 * 1024)
            self.assertEqual(s.finish(), '')
        self.assertEqual(self.out.stat().st_size, 2 * 1024 * 1024 + 3)

    def test_total_deadline_includes_caller_work(self):
        with self.assertRaisesRegex(session.ProtocolError, 'timeout'):
            with session.Session([sys.executable, '-u', '-c',
                                  "import time; print('{}', flush=True); time.sleep(3)"],
                                 cwd=self.root, timeout=.2, step_timeout=1) as s:
                s.receive()
                time.sleep(.25)
                s.receive()

    def test_cancellation_and_closed_input(self):
        import signal
        with self.assertRaisesRegex(session.ProtocolError, 'cancelled'):
            with self.worker("import time; print('{}'); time.sleep(3)") as s:
                s.receive()
                self.assertIs(signal.getsignal(signal.SIGTERM), session._cancel)
                os.kill(os.getpid(), signal.SIGTERM)
        self.assertIsNotNone(s.proc.poll())
        with self.assertRaisesRegex(session.ProtocolError, 'broken pipe'):
            with self.worker("import os,time; os.close(0); print('{}'); time.sleep(3)") as s:
                s.receive()
                s.send(b'{}\n')
        self.assertIsNotNone(s.proc.poll())

    def test_group_cleanup_on_schema_failure(self):
        pidfile = self.root / 'child.pid'
        child = "import os,time; open('child.pid','w').write(str(os.getpid())); time.sleep(30)"
        code = ("import subprocess,sys,time; subprocess.Popen([sys.executable,'-c'," + repr(child) + "]); "
                "\nwhile not __import__('os').path.exists('child.pid'): time.sleep(.005)\n"
                "print('{}', flush=True); time.sleep(30)")
        with self.assertRaisesRegex(ValueError, 'schema'):
            with self.worker(code) as s:
                s.receive()
                raise ValueError('schema')
        pid = int(pidfile.read_text())
        status = subprocess.run(['ps', '-o', 'stat=', '-p', str(pid)], capture_output=True, text=True).stdout.strip()
        self.assertTrue(not status or status.startswith('Z'), status)
        self.assertIsNotNone(s.proc.poll())

    def test_group_cleanup_after_leader_exit(self):
        pidfile = self.root / 'child.pid'
        child = "import os,time; open('child.pid','w').write(str(os.getpid())); time.sleep(30)"
        code = ("import subprocess,sys,time; subprocess.Popen([sys.executable,'-c'," + repr(child) + "]); "
                "\nwhile not __import__('os').path.exists('child.pid'): time.sleep(.005)\n"
                "print('{}', flush=True)")
        with self.assertRaisesRegex(session.ProtocolError, 'timeout'):
            with self.worker(code) as s:
                s.receive()
                s.finish()
        pid = int(pidfile.read_text())
        # A reparented dead child may briefly remain a zombie, which is not running.
        status = subprocess.run(['ps', '-o', 'stat=', '-p', str(pid)], capture_output=True, text=True).stdout.strip()
        self.assertTrue(not status or status.startswith('Z'), status)
        self.assertIsNotNone(s.proc.poll())


if __name__ == '__main__':
    unittest.main()
