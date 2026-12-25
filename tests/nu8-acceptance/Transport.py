"""Deterministic local tests of the public one-shot transport supervisor."""
import hashlib
import importlib.util
from pathlib import Path
import select
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[2]
HELPER = ROOT / 'tools' / 'nu8_transport_exchange.py'
PYTHON = [sys.executable, '-I', '-S', '-B']
RESPONSE = b'{"request":{},"valid":false}\n'
spec = importlib.util.spec_from_file_location('nu8_transport_exchange', HELPER)
transport = importlib.util.module_from_spec(spec)
spec.loader.exec_module(transport)


class Transport(unittest.TestCase):
    def run_child(self, source, data=b'input', **limits):
        return transport.exchange([sys.executable, '-I', '-S', '-c', source], data, **limits)

    def test_round_trip_and_continuation(self):
        echo = 'import sys; sys.stdout.buffer.write(sys.stdin.buffer.read())'
        self.assertEqual(self.run_child(echo), (0, b'input'))
        self.assertEqual(self.run_child('import sys; sys.exit(7)'), (13, b''))
        self.assertEqual(self.run_child(echo), (0, b'input'))

    def test_capability_timeout_and_limits(self):
        self.assertEqual(transport.exchange(['/not/a/nu8/provider'], b''), (11, b''))
        self.assertEqual(self.run_child('import time; time.sleep(10)', timeout=0.1), (12, b''))
        self.assertEqual(self.run_child('import sys; sys.stdout.write("x" * 1024)',
                                        stdout_limit=32), (14, b''))
        self.assertEqual(self.run_child('import sys; sys.stderr.write("x" * 1024)',
                                        stderr_limit=32), (14, b''))
        self.assertEqual(self.run_child('import sys; sys.stderr.write("fault")'), (13, b''))

    def test_native_false_is_unmodified(self):
        source = 'import sys; sys.stdin.buffer.read(); sys.stdout.buffer.write(' + repr(RESPONSE) + ')'
        self.assertEqual(self.run_child(source), (0, RESPONSE))


@unittest.skipUnless(sys.platform in ('darwin', 'linux'), 'requires an owned POSIX process group')
class Retirement(unittest.TestCase):
    def setUp(self):
        workspace = self.enterContext(tempfile.TemporaryDirectory())
        self.folder = Path(workspace)
        self.marker = self.folder / 'workers'
        self.keep = self.folder / 'keep'
        self.keep.touch()
        self.addCleanup(self.keep.unlink, missing_ok=True)

    def witness(self, mode):
        sleeper = f"""
import os,time
deadline = time.monotonic() + 30
while os.path.exists({str(self.keep)!r}) and time.monotonic() < deadline:
    time.sleep(.02)
"""
        return f"""
import os,subprocess,sys,time
from pathlib import Path
mode = {mode!r}
if mode.startswith('legacy-'):
    sys.stdin.buffer.readline()
else:
    sys.stdin.buffer.read()
streams = dict(stdin=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
if mode != 'leader-exited':
    streams['stdout'] = subprocess.DEVNULL
descendant = subprocess.Popen({PYTHON!r} + ['-c', {sleeper!r}], **streams)
assert os.getpgrp() == os.getpid() == os.getpgid(descendant.pid)
marker = Path({str(self.marker)!r})
scratch = marker.with_suffix('.tmp')
scratch.write_text(f'{{os.getpid()}} {{descendant.pid}}')
scratch.replace(marker)
if mode in ('success', 'legacy-success'):
    sys.stdout.buffer.write({RESPONSE!r})
    sys.stdout.buffer.flush()
if mode == 'success':
    os._exit(0)
if mode == 'error':
    os._exit(7)
if mode == 'legacy-refusal':
    os._exit(2)
if mode in ('stdout', 'stderr', 'legacy-limit'):
    out = sys.stderr.buffer if mode == 'stderr' else sys.stdout.buffer
    out.write(b'x' * 1024)
    out.flush()
if mode == 'leader-exited':
    os._exit(0)
if mode == 'legacy-success':
    for request in sys.stdin.buffer:
        sys.stdout.buffer.write(request)
        sys.stdout.buffer.flush()
else:
    while Path({str(self.keep)!r}).exists():
        time.sleep(.02)
"""

    def cli(self, mode, timeout=1000):
        return [*PYTHON, str(HELPER), '--limits', str(timeout), '128', '128',
                *PYTHON, '-c', self.witness(mode)]

    def legacy(self, mode, timeout=2000):
        return [*PYTHON, str(HELPER), '--legacy', str(timeout), '128',
                *PYTHON, '-c', self.witness(mode)]

    def processes(self, *pids):
        observed = subprocess.run(['/bin/ps', '-p', ','.join(map(str, pids)),
                                   '-o', 'pid=,pgid=,stat='],
                                  capture_output=True, text=True, timeout=2, check=False)
        self.assertIn(observed.returncode, (0, 1))
        return {int(pid): (int(group), state) for pid, group, state in
                (line.split() for line in observed.stdout.splitlines())}

    def await_marker(self):
        deadline = time.monotonic() + 2
        while not self.marker.exists() and time.monotonic() < deadline:
            time.sleep(.01)
        self.assertTrue(self.marker.exists(), 'no outstanding owned work to abandon')

    def assert_retired(self):
        self.assertTrue(self.marker.is_file(), 'provider never dispatched its descendant')
        leader, descendant = map(int, self.marker.read_text().split())
        owned = {pid: state for pid, (group, state) in self.processes(leader, descendant).items()
                 if group == leader}
        self.assertNotIn(leader, owned, 'direct child was not reaped')
        self.assertTrue(descendant not in owned or owned[descendant].startswith('Z'),
                        f'owned descendant {descendant} is still live: {owned}')

    def healthy(self):
        cmd = [*PYTHON, str(HELPER), *PYTHON, '-c',
               'import sys; sys.stdout.buffer.write(sys.stdin.buffer.read())']
        run = subprocess.run(cmd, input=RESPONSE, capture_output=True, timeout=4, check=False)
        self.assertEqual((run.returncode, run.stdout, run.stderr), (0, RESPONSE, b''))

    def test_success_retires_detached_pipes_without_signalling_unrelated_process(self):
        with subprocess.Popen([*PYTHON, '-c', 'import time; time.sleep(20)'],
                              start_new_session=True) as unrelated:
            try:
                run = subprocess.run(self.cli('success'), input=b'{}', capture_output=True,
                                     timeout=4, check=False)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (0, RESPONSE, b''))
                self.assert_retired()
                self.assertIsNone(unrelated.poll())
            finally:
                unrelated.terminate()
        self.healthy()

    def test_error_timeout_and_quotas_retire_owned_descendants(self):
        for mode, status in (('error', 13), ('timeout', 12), ('leader-exited', 12),
                             ('stdout', 14), ('stderr', 14)):
            with self.subTest(mode=mode):
                self.marker.unlink(missing_ok=True)
                run = subprocess.run(self.cli(mode), input=b'{}', capture_output=True,
                                     timeout=4, check=False)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (status, b'', b''))
                self.assert_retired()
                self.healthy()

    def test_cancellation_and_abandonment_after_dispatch(self):
        for action in ('terminate', 'close-reply'):
            with self.subTest(action=action):
                self.marker.unlink(missing_ok=True)
                cmd = self.cli('timeout', timeout=3000)
                with subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE) as run:
                    self.await_marker()
                    if action == 'terminate':
                        run.terminate()
                    else:
                        run.stdout.close()
                    self.assertEqual(run.wait(timeout=2), 15)
                    self.assertEqual(run.stderr.read(), b'')
                self.assert_retired()
                self.healthy()

    def test_dead_attempt_owner_retires_in_flight_work(self):
        pidfile = self.folder / 'supervisor-pid'
        # No pipe closure tells the helper to cancel here: it owns a native
        # operation with /dev/null as supervisor stdin and stdout. Orphaning
        # the supervisor must still retire both processes in its active group.
        launcher = f"""
from pathlib import Path
import subprocess
child = subprocess.Popen({self.cli('timeout', timeout=4000)!r}, start_new_session=True,
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
Path({str(pidfile)!r}).write_text(str(child.pid))
child.wait()
"""
        with subprocess.Popen([*PYTHON, '-c', launcher]) as owner:
            self.await_marker()
            supervisor = int(pidfile.read_text())
            self.assertIn(supervisor, self.processes(supervisor))
            owner.kill()
            owner.wait(timeout=2)
        deadline = time.monotonic() + 2
        while time.monotonic() < deadline:
            state = self.processes(supervisor).get(supervisor)
            if state is None or state[1].startswith('Z'):
                break
            time.sleep(.01)
        else:
            self.fail('supervisor remained live after its attempt owner died')
        self.assert_retired()
        self.healthy()

    def test_legacy_reuses_frames_and_retires_on_stop(self):
        with subprocess.Popen(self.legacy('legacy-success'), stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as run:
            self.assert_line(run.stdout, b'READY\n')
            run.stdin.write(b'[]\n')
            run.stdin.flush()
            self.assert_line(run.stdout, RESPONSE)
            run.stdin.write(b'[2]\n')
            run.stdin.flush()
            self.assert_line(run.stdout, b'[2]\n')
            run.terminate()  # The same request as Lean Backend.stop.
            self.assertEqual(run.wait(timeout=3), 15)
            self.assertEqual(run.stderr.read(), b'')
        self.assert_retired()
        self.healthy()

    def test_legacy_timeout_limit_and_refusal_retire_owned_descendants(self):
        for mode, status in (('legacy-timeout', 12), ('legacy-limit', 14), ('legacy-refusal', 2)):
            with self.subTest(mode=mode):
                self.marker.unlink(missing_ok=True)
                with subprocess.Popen(self.legacy(mode, timeout=1000), stdin=subprocess.PIPE,
                                      stdout=subprocess.PIPE, stderr=subprocess.PIPE) as run:
                    self.assert_line(run.stdout, b'READY\n')
                    run.stdin.write(b'[]\n')
                    run.stdin.flush()
                    self.assertEqual(run.wait(timeout=4), status)
                    self.assertEqual(run.stdout.read(), b'')
                    self.assertEqual(run.stderr.read(), b'')
                self.assert_retired()

    def test_legacy_client_eof_retires_in_flight_work(self):
        with subprocess.Popen(self.legacy('legacy-timeout', timeout=4000), stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as run:
            self.assert_line(run.stdout, b'READY\n')
            run.stdin.write(b'[]\n')
            run.stdin.flush()
            self.await_marker()
            run.stdin.close()
            self.assertEqual(run.wait(timeout=2), 15)
            self.assertEqual(run.stdout.read(), b'')
            self.assertEqual(run.stderr.read(), b'')
        self.assert_retired()
        self.healthy()

    def test_pq_and_recovery_one_shots_retire_before_delivering(self):
        provider = self.folder / 'provider'
        provider.write_text(f'#!{sys.executable}\n' + self.witness('success'))
        provider.chmod(0o700)
        lock = self.folder / 'lock'
        lock.write_bytes(b'qualification lock')
        pq = [str(HELPER), '--pq', str(provider),
              hashlib.sha256(provider.read_bytes()).hexdigest(),
              hashlib.sha256(lock.read_bytes()).hexdigest(), str(lock)]
        for args in (pq, [str(ROOT / 'tools' / 'nu8_recovery_exchange.py'), str(provider)]):
            with self.subTest(entrypoint=args[0], mode=args[1]):
                self.marker.unlink(missing_ok=True)
                run = subprocess.run([*PYTHON, *args], input=b'{}', capture_output=True,
                                     timeout=4, check=False)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (0, RESPONSE, b''))
                self.assert_retired()

    def assert_line(self, stream, line):
        ready, _, _ = select.select([stream], [], [], 3)
        self.assertTrue(ready, 'legacy supervisor did not deliver a frame')
        self.assertEqual(stream.readline(), line)


if __name__ == '__main__':
    unittest.main()
