"""Producer gate: run the actual shared Lean backend with local protocol peers."""
import json
import os
from pathlib import Path
import shlex
import signal
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CONTROLS = ROOT / 'lean/.lake/build/bin/nu8_selection_controls'

# The successful rows exercise request association, not native compression.
# Job 1 stays alive until Lean has consumed its reply. Job 2 must never reach
# this or a replacement peer; only the caller's job 3 may open a new stream.
PEER = '''import json, os, sys, time
from pathlib import Path

with open(os.environ['PEER_PIDS'], 'a') as f:
    print(os.getpid(), file=f)
request, = json.loads(sys.stdin.buffer.readline())
job = request['job']
assert sys.argv[-1] == {'sapling': '--sapling-tree-lines', 'action': '--note-tree-lines'}[request['channel']]
with open(os.environ['EVENTS'], 'a') as f:
    print(json.dumps([os.getpid(), request]), file=f)
answer = json.dumps([{'request': request, 'result': job + 40}]).encode() + b'\\n'
os.write(1, answer)
if job == 3:
    sys.stdin.buffer.read(1)
    sys.exit(0)
assert job == 1
deadline = time.monotonic() + 5
while not Path(os.environ['MARKER']).exists():
    assert time.monotonic() < deadline
    time.sleep(0.005)
'''

# Isolate damaged supervisor streams in a temporary working directory. No
# switch for replacing the supervisor exists in either selector executable.
DAMAGED = '''
case = os.environ['DAMAGE']
os.write(1, {'absent': b'', 'malformed': b'!refusal \\n', 'truncated': b'!transport',
             'extra': b'!transport\\nx', 'double': b'!refusal\\n!limit\\n',
             'stale': answer, 'nonzero': b'!transport\\n'}[case])
sys.exit(1 if case == 'nonzero' else 0)
'''


class LeanLifecycle(unittest.TestCase):
    def run_controls(self, command, *, cwd, env, peer_pids):
        proc = subprocess.Popen(command, cwd=cwd, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, env=env, start_new_session=True)
        completed = False
        try:
            stdout, stderr = proc.communicate(timeout=12)
            completed = True
            return subprocess.CompletedProcess(command, proc.returncode, stdout, stderr)
        finally:
            try:
                if not completed:
                    # The supervisor owns a separate provider session. Allow
                    # its normal SIGTERM handler to retire that group first.
                    self.terminate_group(proc.pid, signal.SIGTERM)
                    try:
                        proc.communicate(timeout=3)
                    except subprocess.TimeoutExpired:
                        self.terminate_group(proc.pid, signal.SIGKILL)
                    finally:
                        if peer_pids.exists():
                            for pid in peer_pids.read_text().splitlines():
                                self.terminate_group(int(pid), signal.SIGKILL)
                        proc.wait(timeout=3)
            finally:
                proc.stdout.close()
                proc.stderr.close()

    @staticmethod
    def terminate_group(pid, sig):
        try:
            os.killpg(pid, sig)
        except ProcessLookupError:
            pass

    def run_case(self, channel, code=0, damage=None):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            marker, events, peer, peer_pids = (
                folder / name for name in ('exit', 'requests', 'peer', 'peer-pids'))
            peer_source = folder / 'peer.py'
            peer_source.write_text(PEER + f'sys.exit({code})\n')
            peer.write_text('#!/bin/sh\nexec ' + shlex.join(
                [sys.executable, '-I', '-S', '-B', str(peer_source)]) + ' "$@"\n')
            peer.chmod(0o755)
            bindir = folder / 'bin'
            bindir.mkdir()
            (bindir / 'python3').symlink_to(sys.executable)
            env = {k: v for k, v in os.environ.items() if not k.startswith('PYTHON')}
            env.update(PATH=str(bindir) + os.pathsep + os.defpath,
                       EVENTS=str(events), MARKER=str(marker), DAMAGE=damage or '',
                       PEER_PIDS=str(peer_pids))
            if damage:
                (folder / 'tools').mkdir()
                (folder / 'tools/nu8_selection_tree.py').write_text(PEER + DAMAGED)
            proc = self.run_controls([CONTROLS, '--tree-lifecycle', channel, peer, marker],
                                     cwd=folder if damage else ROOT, env=env,
                                     peer_pids=peer_pids)
            self.assertTrue(marker.exists(), proc.stderr)
            rows = [json.loads(row) for row in events.read_bytes().splitlines()]
            self.assertEqual([r for _, r in rows], [{'channel': channel, 'job': j}
                                                    for j in ([1] if damage else [1, 3])], proc.stderr)
            if damage:
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn(b'unconfirmed tree provider retirement', proc.stderr)
                self.assertEqual(proc.stdout, b'')
            else:
                self.assertEqual((proc.returncode, proc.stderr), (0, b''))
                self.assertNotEqual(rows[0][0], rows[1][0])
                result = json.loads(proc.stdout)
                expected = 'refusal' if code == 2 else 'transport'
                self.assertEqual(result['failure'], expected)
                event = result['control']
                self.assertIs(event['writeFailed'], True)
                self.assertEqual(event['reply'], '!' + expected)
                self.assertEqual(json.loads(event['request']), [{'channel': channel, 'job': 2}])

    def test_idle_lean_sapling_and_action(self):
        for channel in ('sapling', 'action'):
            for code in (0, 2, 3):
                with self.subTest(channel=channel, code=code):
                    self.run_case(channel, code)

    def test_idle_lean_requires_exact_retirement(self):
        for damage in ('absent', 'malformed', 'truncated', 'extra', 'double', 'stale', 'nonzero'):
            with self.subTest(damage=damage):
                self.run_case('sapling', damage=damage)


if __name__ == '__main__':
    unittest.main()
