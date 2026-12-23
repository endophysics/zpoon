import importlib.util
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock


SUPERVISOR = Path(__file__).resolve().parents[1] / 'tools/nu8_selection_tree.py'
SPEC = importlib.util.spec_from_file_location('nu8_selection_tree', SUPERVISOR)
tree = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(tree)

# This is a real separate native-protocol peer, not a production test hook.
PROVIDER = '''import os, subprocess, sys, time
mode = os.environ['PEER_MODE']
if mode in ('descendant', 'never-ready', 'stalled'):
    subprocess.Popen([sys.executable, '-I', '-S', '-B', '-c',
        "import os,time; "
        "open(os.environ['PEER_PID'] + '.child.pending', 'w').write(str(os.getpid())); "
        "os.replace(os.environ['PEER_PID'] + '.child.pending', os.environ['PEER_PID'] + '.child'); "
        "time.sleep(20 if os.environ['PEER_MODE'] != 'descendant' else 1); "
        "open(os.environ['PEER_PID'] + '.survived', 'w').write('survived')"])
    while not os.path.exists(os.environ['PEER_PID'] + '.child'):
        time.sleep(0.005)
if mode == 'never-ready':
    with open(os.environ['PEER_PID'] + '.started.pending', 'w') as f:
        f.write(str(os.getpid()))
    os.replace(os.environ['PEER_PID'] + '.started.pending', os.environ['PEER_PID'] + '.started')
    time.sleep(20)
with open(os.environ['PEER_PID'] + '.pending', 'w') as f:
    f.write(str(os.getpid()))
os.replace(os.environ['PEER_PID'] + '.pending', os.environ['PEER_PID'])
if mode == 'nonreading':
    time.sleep(20)
while True:
    line = sys.stdin.buffer.readline()
    if not line:
        break
    if mode == 'logged-refusal':
        os.write(2, b'dispatch receipt\\n')
        os._exit(2)
    if mode == 'refusal':
        os._exit(2)
    if mode == 'closed':
        os._exit(3)
    if mode == 'partial':
        os.write(1, b'partial')
        time.sleep(20)
    if mode == 'stalled':
        open(os.environ['PEER_PID'] + '.request', 'w').close()
        time.sleep(20)
    if mode == 'incomplete':
        os.write(1, b'partial')
        os._exit(0)
    if mode == 'double':
        os.write(1, b'one\\ntwo\\n')
    elif mode == 'extra':
        os.write(1, b'one\\nx')
    elif mode == 'large':
        os.write(1, b'x' * 16384 + b'\\n')
    elif mode == 'boundary':
        os.write(1, b'x' * 16383 + b'\\n')
    elif mode == 'invalid':
        os.write(1, b'\\xff\\n')
    elif mode == 'magic':
        os.write(1, b'!timeout\\n')
    elif mode == 'malformed':
        os.write(1, b'not-json\\n')
    elif mode == 'split':
        os.write(1, b'caf\\xc3')
        time.sleep(0.02)
        os.write(1, b'\\xa9\\n')
    else:
        os.write(1, line)
'''


class TreeSupervisorTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.provider = self.root / 'provider'
        self.provider.write_text(PROVIDER)
        self.provider.chmod(0o755)
        self.pidfile = self.root / 'pid'
        self.sequence = 0

    @staticmethod
    def retire(proc, pidfile=None, *, peer_group=False):
        """Retire and reap a fixture-owned process, even on an assertion failure."""
        def kill_peer_group():
            if peer_group:
                pid = proc.pid
            else:
                try:
                    pid = int(pidfile.read_text())
                except FileNotFoundError:
                    try:
                        pid = int(Path(str(pidfile) + '.started').read_text())
                    except FileNotFoundError:
                        return
            try:
                os.killpg(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass

        try:
            if proc.poll() is None:
                if peer_group:
                    kill_peer_group()
                else:
                    try:
                        proc.terminate()
                    except ProcessLookupError:
                        pass
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    kill_peer_group()
                    proc.kill()
                    proc.wait(timeout=3)
                # A normal protocol exit has already reaped its group. Avoid
                # signalling cached PIDs again when unittest runs its cleanups.
                if not peer_group and proc.returncode:
                    kill_peer_group()
        finally:
            for name in ('stdin', 'stdout', 'stderr'):
                stream = getattr(proc, name)
                if stream is not None:
                    stream.close()
                    setattr(proc, name, None)

    def start(self, mode, *, deadline=2500, channel='--note-tree-lines', wrapper=None,
              interpreter=None):
        self.sequence += 1
        self.pidfile = self.root / f'pid-{self.sequence}'
        env = {k: v for k, v in os.environ.items() if not k.startswith('PYTHON')}
        env.update(PEER_MODE=mode, PEER_PID=str(self.pidfile))
        command = [sys.executable, '-I', '-S', '-B']
        if wrapper is None:
            command.append(str(SUPERVISOR))
        else:
            command.extend(['-c', wrapper, str(SUPERVISOR)])
        command.extend([str(deadline), interpreter or sys.executable, '-I', '-S', '-B',
                        str(self.provider), channel])
        proc = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, env=env)
        self.addCleanup(self.retire, proc, self.pidfile)
        return proc

    def wait_ready(self, proc):
        deadline = time.monotonic() + 5
        while not self.pidfile.exists() and proc.poll() is None and time.monotonic() < deadline:
            time.sleep(0.005)
        self.assertTrue(self.pidfile.exists(), 'peer did not become ready')

    def run_peer(self, mode, data, **kwargs):
        proc = self.start(mode, **kwargs)
        self.wait_ready(proc)
        out, err = proc.communicate(data, timeout=5)
        self.assertEqual(err, b'')
        pid = int(self.pidfile.read_text())
        with self.assertRaises(ProcessLookupError):
            os.kill(pid, 0)
        return proc.returncode, out

    def test_persistent_session_and_clean_shutdown(self):
        for channel in ('--note-tree-lines', '--sapling-tree-lines'):
            with self.subTest(channel=channel):
                self.assertEqual(self.run_peer('echo', b'first\nsecond\n\n', channel=channel),
                                 (0, b'first\nsecond\n'))

    def test_malformed_reply_passes_unchanged_and_shutdown_is_silent(self):
        self.assertEqual(self.run_peer('malformed', b'one\n\n'), (0, b'not-json\n'))
        self.assertEqual(self.run_peer('split', b'one\n\n'), (0, 'café\n'.encode()))

    def test_reply_limits_and_protocol_violations(self):
        cases = {'large': b'!limit\n', 'invalid': b'!transport\n',
                 'double': b'!transport\n', 'extra': b'!transport\n',
                 'magic': b'!transport\n', 'incomplete': b'!transport\n',
                 'closed': b'!transport\n'}
        for mode, expected in cases.items():
            with self.subTest(mode=mode):
                self.assertEqual(self.run_peer(mode, b'request\n'), (0, expected))
        self.assertEqual(self.run_peer('boundary', b'request\n\n'),
                         (0, b'x' * 16383 + b'\n'))

    def test_timeouts_and_refusal(self):
        for mode, expected in [('partial', b'!timeout\n'),
                               ('nonreading', b'!timeout\n'),
                               ('refusal', b'!refusal\n')]:
            with self.subTest(mode=mode):
                self.assertEqual(self.run_peer(mode, b'x' * 16383 + b'\n', deadline=200),
                                 (0, expected))

    def test_request_bound_and_eof(self):
        frame = b'x' * 16383 + b'\n'
        self.assertEqual(self.run_peer('echo', frame + b'\n'), (0, frame))
        self.assertEqual(self.run_peer('echo', b'x' * 16384 + b'\n'), (0, b'!limit\n'))
        self.assertEqual(self.run_peer('echo', b'partial'), (1, b''))
        self.assertEqual(self.run_peer('echo', b''), (1, b''))

    def test_cleanup_failure_cannot_emit_success_or_control_line(self):
        # Inject an OS failure only in the test launcher, after actually killing
        # the group, so this checks fail-stop without leaving a live process.
        wrapper = '''import os, runpy, sys
real = os.killpg
def fail(pid, sig):
    try:
        real(pid, sig)
    except ProcessLookupError:
        pass
    raise PermissionError('injected cleanup failure')
os.killpg = fail
sys.argv = sys.argv[1:]
runpy.run_path(sys.argv[0], run_name='__main__')
'''
        for mode, data in [('partial', b'x\n'), ('refusal', b'x\n'),
                           ('echo', b'\n')]:
            with self.subTest(mode=mode):
                self.assertEqual(self.run_peer(mode, data, wrapper=wrapper, deadline=200), (1, b''))

    def test_termination_retires_provider_without_spoofing_a_result(self):
        proc = self.start('nonreading')
        self.wait_ready(proc)
        pid = int(self.pidfile.read_text())
        proc.send_signal(signal.SIGTERM)
        out, err = proc.communicate(timeout=5)
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual((out, err), (b'', b''))
        with self.assertRaises(ProcessLookupError):
            os.kill(pid, 0)

    def test_shutdown_kills_provider_descendants(self):
        self.assertEqual(self.run_peer('descendant', b'hello\n\n'), (0, b'hello\n'))
        childfile = Path(str(self.pidfile) + '.child')
        self.assertTrue(childfile.exists())
        child_pid = int(childfile.read_text())
        time.sleep(1.2)
        self.assertFalse(Path(str(self.pidfile) + '.survived').exists())
        with self.assertRaises(ProcessLookupError):
            os.kill(child_pid, 0)

    def test_arbitrary_provider_arguments(self):
        proc = self.start('echo', channel='--sapling-tree-lines')
        self.wait_ready(proc)
        out, err = proc.communicate(b'hello\n\n', timeout=5)
        self.assertEqual((proc.returncode, out, err), (0, b'hello\n', b''))

    def test_partial_write_is_bounded_by_dispatch_deadline(self):
        env = {k: v for k, v in os.environ.items() if not k.startswith('PYTHON')}
        env.update(PEER_MODE='nonreading', PEER_PID=str(self.pidfile))
        child = subprocess.Popen([sys.executable, '-I', '-S', '-B', str(self.provider),
                                  '--note-tree-lines'], stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                 start_new_session=True, bufsize=0, env=env)
        self.addCleanup(self.retire, child, peer_group=True)
        os.set_blocking(child.stdin.fileno(), False)
        os.set_blocking(child.stdout.fileno(), False)
        original_write = os.write
        calls = 0

        def partial_write(fd, data):
            nonlocal calls
            calls += 1
            if calls == 1:
                return original_write(fd, data[:1])
            raise BlockingIOError()

        try:
            with mock.patch.object(tree.os, 'write', side_effect=partial_write):
                with self.assertRaises(tree.Failure) as failure:
                    tree.exchange(child, b'request\n', 0.05)
            self.assertEqual(failure.exception.kind, 'timeout')
            self.assertGreater(calls, 1)
        finally:
            self.assertTrue(tree.cleanup(child))

    def assert_retired(self, proc, pids):
        self.assertIsNotNone(proc.poll())
        with self.assertRaises(ChildProcessError):
            os.waitpid(proc.pid, os.WNOHANG)
        for index, pid in enumerate(pids):
            # An orphan descendant may briefly remain a zombie under a Linux
            # init that does not reap promptly; it is no longer executing and
            # cannot be reaped by this test process.
            deadline = time.monotonic() + 2
            while True:
                try:
                    os.kill(pid, 0)
                except ProcessLookupError:
                    break
                stat = Path(f'/proc/{pid}/stat')
                try:
                    zombie = stat.read_text().rsplit(')', 1)[1].split()[0] == 'Z'
                except FileNotFoundError:
                    zombie = False
                if zombie:
                    if index == 0:
                        self.fail(f'peer {pid} was not reaped')
                    break
                if time.monotonic() >= deadline:
                    self.fail(f'process {pid} survived fixture cleanup')
                time.sleep(0.005)

    def challenged_fixture(self):
        fixture = type(self)(methodName='runTest')
        self.addCleanup(fixture.doCleanups)
        fixture.setUp()
        return fixture

    def finish_challenge(self, fixture, proc, *, never_ready=False):
        pidfile = fixture.pidfile
        peerfile = Path(str(pidfile) + '.started') if never_ready else pidfile
        pids = [int(peerfile.read_text()), int(Path(str(pidfile) + '.child').read_text())]
        self.assertTrue(fixture.doCleanups())
        self.assert_retired(proc, pids)
        proc.communicate(timeout=5)
        self.assertEqual(self.run_peer('echo', b'fresh request\n\n'),
                         (0, b'fresh request\n'))

    def test_fixture_cleans_up_after_never_ready_failure(self):
        fixture = self.challenged_fixture()
        processes = []
        start = fixture.start

        def remember(*args, **kwargs):
            proc = start(*args, **kwargs)
            processes.append(proc)
            return proc

        with mock.patch.object(fixture, 'start', side_effect=remember):
            with self.assertRaisesRegex(AssertionError, 'peer did not become ready'):
                fixture.run_peer('never-ready', b'request\n')
        self.assertTrue(Path(str(fixture.pidfile) + '.started').exists())
        self.finish_challenge(fixture, processes[0], never_ready=True)

    def test_fixture_cleans_up_after_ready_assertion_failure(self):
        fixture = self.challenged_fixture()
        proc = fixture.start('stalled')
        fixture.wait_ready(proc)
        with self.assertRaises(AssertionError):
            fixture.assertEqual('actual', 'deliberately different')
        self.finish_challenge(fixture, proc)

    def test_fixture_cleans_up_after_communicate_timeout(self):
        fixture = self.challenged_fixture()
        proc = fixture.start('stalled', deadline=20000)
        fixture.wait_ready(proc)
        proc.stdin.write(b'request\n')
        proc.stdin.flush()
        request = Path(str(fixture.pidfile) + '.request')
        deadline = time.monotonic() + 5
        while not request.exists() and proc.poll() is None and time.monotonic() < deadline:
            time.sleep(0.005)
        self.assertTrue(request.exists(), 'peer did not receive request')
        with self.assertRaises(subprocess.TimeoutExpired):
            proc.communicate(timeout=0.2)
        self.finish_challenge(fixture, proc)

    def test_cleanup_wait_failure_is_fail_stop(self):
        class Child:
            pid = 123
            stdin = mock.Mock()
            stdout = mock.Mock()

            def wait(self, timeout):
                raise subprocess.TimeoutExpired('provider', timeout)

        with mock.patch.object(tree.os, 'killpg'):
            self.assertFalse(tree.cleanup(Child()))

    def test_provider_stderr_is_inherited(self):
        proc = self.start('logged-refusal')
        self.wait_ready(proc)
        out, err = proc.communicate(b'request\n', timeout=5)
        self.assertEqual((proc.returncode, out, err),
                         (0, b'!refusal\n', b'dispatch receipt\n'))

    def test_failed_launch_reports_transport(self):
        proc = self.start('echo', interpreter=str(self.root / 'missing-interpreter'))
        out, err = proc.communicate(b'x\n', timeout=5)
        self.assertEqual((proc.returncode, out, err), (0, b'!transport\n', b''))


if __name__ == '__main__':
    unittest.main()
