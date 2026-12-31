"""Producer gate: run the actual shared Lean backend with local protocol peers."""
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from nu8_selection_process import FixtureProcess, executing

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
assert sys.argv[-1] == {'sapling': '--sapling-tree-lines', 'shared': '--note-tree-lines'}[request['pool']]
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
        proc = FixtureProcess(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              env=env, peer_files=(peer_pids,))
        try:
            stdout, stderr = proc.communicate(timeout=12)
            return subprocess.CompletedProcess(command, proc.returncode, stdout, stderr)
        finally:
            # Finish before run_case can assert or discard the ownership file.
            proc.retire()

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
            self.assertEqual([r['job'] for _, r in rows], [1] if damage else [1, 3], proc.stderr)
            first = rows[0][1]
            self.assertEqual(first['pool'], 'sapling' if channel == 'sapling' else 'shared')
            self.assertTrue(all(r == dict(first, job=r['job']) for _, r in rows))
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
                self.assertEqual(json.loads(event['request']), [dict(first, job=2)])

    def test_completed_launcher_does_not_disown_detached_peer(self):
        # A stale entry naming another live session is not authority to kill it.
        python = [sys.executable, '-I', '-S', '-B', '-c']
        env = {k: v for k, v in os.environ.items() if not k.startswith('PYTHON')}
        other = FixtureProcess([*python, 'import sys; print(input(), flush=True)'],
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env)
        self.addCleanup(other.retire)
        launcher = """import os, subprocess, sys
p = subprocess.Popen([sys.executable, '-I', '-S', '-B', '-c', 'import time; time.sleep(60)'],
                     stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                     start_new_session=True)
with open(sys.argv[1], 'a') as f:
    print(p.pid, file=f)
print(os.getpid(), p.pid, os.getsid(p.pid), flush=True)
sys.exit(7)
"""
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            records = folder / 'peers'
            records.write_text(f'{other.pid}\n')
            result = self.run_controls([*python, launcher, records], cwd=folder, env=env, peer_pids=records)
            with self.assertRaisesRegex(AssertionError, '7 != 0'):
                self.assertEqual(result.returncode, 0, result.stderr)
            parent, pid, session = map(int, result.stdout.split())
            self.assertEqual(pid, session)
            self.assertEqual(records.read_text().splitlines(), [str(other.pid), str(pid)])
            with self.assertRaises(ChildProcessError):
                os.waitpid(parent, os.WNOHANG)
            self.assertFalse(executing(pid), f'detached peer {pid} survived')
            with self.assertRaises(ChildProcessError):
                os.waitpid(pid, os.WNOHANG)
            self.assertEqual(other.communicate(b'still owned\n', timeout=5), (b'still owned\n', None))
            self.assertEqual(other.returncode, 0)
            fresh = self.run_controls([*python, 'print(6 * 7)'], cwd=folder, env=env, peer_pids=records)
            self.assertEqual((fresh.returncode, fresh.stdout, fresh.stderr), (0, b'42\n', b''))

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
