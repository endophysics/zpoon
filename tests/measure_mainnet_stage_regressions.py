#!/usr/bin/env python3
"""Linux black-box regressions for the Mainnet stage supervisor."""
from __future__ import annotations

import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
WRAPPER = ROOT / "scripts" / "measure_mainnet_stage.py"
PYTHON = sys.executable

CHILDREN_CONTROL = """
import errno, os, runpy, sys
from pathlib import Path
from unittest.mock import patch

wrapper, mode, launched = sys.argv[1:4]
sys.argv = [wrapper, *sys.argv[4:]]
pid = os.getpid()
children = Path(f"/proc/{pid}/task/{pid}/children")
read_text = Path.read_text

def read(self, *args, **kwargs):
    if self != children:
        return read_text(self, *args, **kwargs)
    if mode == "empty" or (mode == "after-spawn" and not Path(launched).exists()):
        return ""
    code = errno.ENOENT if mode == "missing" else errno.EACCES
    raise OSError(code, os.strerror(code), str(self))

with patch.object(Path, "read_text", read):
    runpy.run_path(wrapper, run_name="__main__")
"""


@unittest.skipUnless(sys.platform == "linux", "PR_SET_CHILD_SUBREAPER is Linux-only")
class ChildrenCapabilityRegressions(unittest.TestCase):
    def stage(self, directory: Path, mode: str, runner: str, deadline: float = 5):
        launched = directory / "runner-started"
        result = subprocess.run(
            [PYTHON, "-B", "-c", CHILDREN_CONTROL, str(WRAPPER), mode, str(launched),
             str(directory), "replay", "64", "0.000001", str(deadline),
             PYTHON, "-c", runner, str(launched)],
            capture_output=True, text=True, timeout=5,
        )
        path = directory / "measurements" / "replay.json"
        self.assertTrue(path.is_file(), result.stderr)
        return result, json.loads(path.read_text()), launched

    def test_missing_and_denied_children_interface_never_spawn(self) -> None:
        for mode, diagnostic in (("missing", "No such file"), ("denied", "Permission denied")):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as temporary:
                result, metrics, launched = self.stage(
                    Path(temporary), mode, "import sys; from pathlib import Path; Path(sys.argv[1]).touch()",
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse(launched.exists())
                self.assertFalse(metrics["spawned"])
                self.assertIsNone(metrics["exitCode"])
                self.assertEqual(metrics["stop"], "supervisor-ownership-unavailable")
                self.assertIn(diagnostic, metrics["stopDetail"])
                self.assertRegex(metrics["stopDetail"], r"/proc/(\d+)/task/\1/children")
                self.assertIn("readable procfs", metrics["stopDetail"])

    def test_readable_empty_children_interface_allows_runner(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            result, metrics, launched = self.stage(
                Path(temporary), "empty", "import sys; from pathlib import Path; Path(sys.argv[1]).touch()",
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(launched.exists())
            self.assertTrue(metrics["spawned"])
            self.assertIsNone(metrics["stop"])
            self.assertTrue(metrics["completion"]["kernelWaitpidEchild"])

    def test_children_enumeration_lost_during_stop_is_not_reaping(self) -> None:
        runner = """
import os, sys, time
from pathlib import Path

Path(sys.argv[1]).touch()
# Exit when the supervisor closes the pipe. Never leave a fixture behind.
until = time.monotonic() + 4
while time.monotonic() < until:
    try:
        os.write(1, b"still running\\n")
    except BrokenPipeError:
        break
    time.sleep(0.02)
"""
        with tempfile.TemporaryDirectory() as temporary:
            result, metrics, launched = self.stage(Path(temporary), "after-spawn", runner, deadline=0.5)
            self.assertNotEqual(result.returncode, 0)
            self.assertTrue(launched.exists())
            self.assertTrue(metrics["spawned"])
            self.assertEqual(metrics["stop"], "supervisor-ownership-unavailable")
            self.assertIn("Permission denied", metrics["stopDetail"])
            self.assertIn("stage-deadline", metrics["stopDetail"])
            self.assertFalse(metrics["completion"]["kernelWaitpidEchild"])
            self.assertTrue(metrics["completion"]["pipesClosed"])


def alive(pid: int) -> bool:
    try:
        status = Path(f"/proc/{pid}/status").read_text()
    except FileNotFoundError:
        return False
    return "State:\tZ" not in status


@unittest.skipUnless(sys.platform == "linux", "PR_SET_CHILD_SUBREAPER is Linux-only")
class MeasureMainnetStageRegressions(unittest.TestCase):
    def start_sentinel(self) -> subprocess.Popen:
        return subprocess.Popen(
            [PYTHON, "-c", "import time; time.sleep(120)"],
            start_new_session=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )

    def stop_sentinel(self, sentinel: subprocess.Popen) -> None:
        if sentinel.poll() is None:
            os.killpg(sentinel.pid, signal.SIGKILL)
            sentinel.wait(timeout=3)

    def launch(self, output: Path, command: list[str], *, deadline: float = 5,
               disk_limit: float = 64, reserve: float = 0.000001,
               memory_limit: float | None = None, phase: str = "replay",
               work_root: Path | None = None) -> subprocess.Popen:
        args = [
            PYTHON,
            str(WRAPPER),
            "--sample-interval-seconds",
            "0.02",
            "--grace-seconds",
            "0.10",
        ]
        if memory_limit is not None:
            args += ["--memory-limit-gib", str(memory_limit)]
        if work_root is not None:
            args += ["--work-root", str(work_root)]
        args += [str(output), phase, str(disk_limit), str(reserve), str(deadline), *command]
        return subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

    def complete(self, output: Path, command: list[str], **kwargs) -> tuple[subprocess.CompletedProcess, dict]:
        sentinel = self.start_sentinel()
        try:
            stage = self.launch(output, command, **kwargs)
            stdout, stderr = stage.communicate(timeout=15)
            result = subprocess.CompletedProcess(stage.args, stage.returncode, stdout, stderr)
            self.assertTrue(alive(sentinel.pid), "the supervisor signalled an unrelated sentinel")
        finally:
            self.stop_sentinel(sentinel)
        phase = kwargs.get("phase", "replay")
        summary = output / "measurements" / f"{phase}.json"
        self.assertTrue(summary.exists(), "the wrapper did not persist an end summary")
        supervisor = output / "measurements" / f"{phase}.supervisor.json"
        self.assertTrue(supervisor.exists(), "the wrapper did not persist its pidfd runbook identity")
        identity = json.loads(supervisor.read_text())
        self.assertEqual(set(identity), {"pid", "startTimeTicks"})
        metrics = json.loads(summary.read_text())
        self.assertLessEqual(len(result.stdout.encode()), 8192, "console output was not bounded")
        self.assertLessEqual(len(result.stderr.encode()), 8192, "console diagnostics were not bounded")
        return result, metrics

    def test_orphaned_separate_session_ignoring_term_is_reaped(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary) / "output"
            orphan = Path(temporary) / "orphan.pid"
            topology = """
import os, signal, sys, time
pidfile = sys.argv[1]
ready_read, ready_write = os.pipe()
if os.fork():
    os.close(ready_write)
    os.read(ready_read, 1)
    os._exit(0)
os.close(ready_read)
if os.fork():
    os._exit(0)
os.setsid()
signal.signal(signal.SIGTERM, signal.SIG_IGN)
open(pidfile, 'w').write(str(os.getpid()))
os.write(ready_write, b'1')
os.close(ready_write)
sys.stdout.write('x' * 70000); sys.stdout.flush()
sys.stderr.write('y' * 70000); sys.stderr.flush()
while True:
    time.sleep(1)
"""
            started = time.monotonic()
            result, metrics = self.complete(output, [PYTHON, "-c", topology, str(orphan)])
            self.assertLess(time.monotonic() - started, 5)
            deadline = time.monotonic() + 3
            while not orphan.exists() and time.monotonic() < deadline:
                time.sleep(0.01)
            self.assertTrue(orphan.exists())
            pid = int(orphan.read_text())
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(metrics["stop"], "unexpected-runner-exit")
            self.assertTrue(metrics["completion"]["directChildReaped"])
            self.assertTrue(metrics["completion"]["kernelWaitpidEchild"])
            self.assertFalse(alive(pid), "separate-session orphan survived cleanup")
            self.assertLessEqual(metrics["retainedConsoleBytes"]["stdout"], 64 * 1024)
            self.assertLessEqual(metrics["retainedConsoleBytes"]["stderr"], 64 * 1024)

    def test_stage_deadline_cleans_term_ignoring_runner(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary) / "output"
            child = "import signal,time; signal.signal(signal.SIGTERM, signal.SIG_IGN); time.sleep(120)"
            result, metrics = self.complete(output, [PYTHON, "-c", child], deadline=0.05)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(metrics["stop"], "stage-deadline")
            self.assertTrue(metrics["completion"]["kernelWaitpidEchild"])

    def test_disk_budget_crossing_is_live_and_persisted(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary) / "output"
            writer = """
import os, pathlib, sys, time
path = pathlib.Path(sys.argv[1]) / 'growth.bin'
path.parent.mkdir(parents=True, exist_ok=True)
with path.open('wb') as stream:
    stream.write(b'x' * 262144)
    stream.flush(); os.fsync(stream.fileno())
time.sleep(120)
"""
            result, metrics = self.complete(
                output,
                [PYTHON, "-c", writer, str(output)],
                disk_limit=0.0001,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(metrics["stop"], "run-disk-budget")
            self.assertGreaterEqual(metrics["allocatedBytes"], metrics["diskLimitBytes"])

    def test_filesystem_reserve_stops_before_spawn(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary) / "output"
            available_gib = os.statvfs(temporary).f_bavail * os.statvfs(temporary).f_frsize / (1024**3)
            result, metrics = self.complete(
                output,
                [PYTHON, "-c", "raise SystemExit(99)"],
                reserve=available_gib + 1,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(metrics["stop"], "filesystem-reserve")
            self.assertFalse(metrics["spawned"])

    def test_external_sigterm_persists_cancellation(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary) / "output"
            sentinel = self.start_sentinel()
            try:
                stage = self.launch(
                    output,
                    [PYTHON, "-c", "import signal,time; signal.signal(signal.SIGTERM, signal.SIG_IGN); time.sleep(120)"],
                )
                record = output / "measurements" / "replay.supervisor.json"
                expires = time.monotonic() + 3
                while not record.exists() and time.monotonic() < expires:
                    time.sleep(0.01)
                self.assertTrue(record.exists())
                descriptor = os.pidfd_open(json.loads(record.read_text())["pid"])
                try:
                    signal.pidfd_send_signal(descriptor, signal.SIGTERM)
                finally:
                    os.close(descriptor)
                stdout, stderr = stage.communicate(timeout=15)
                self.assertTrue(alive(sentinel.pid), "the supervisor signalled an unrelated sentinel")
            finally:
                self.stop_sentinel(sentinel)
            metrics = json.loads((output / "measurements" / "replay.json").read_text())
            self.assertNotEqual(stage.returncode, 0, stdout + stderr)
            self.assertEqual(metrics["stop"], "cancellation")
            self.assertEqual(metrics["cancellationSignal"], "SIGTERM")
            self.assertTrue(metrics["completion"]["kernelWaitpidEchild"])

    def test_completed_runner_error_is_not_reclassified(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary) / "output"
            result, metrics = self.complete(output, [PYTHON, "-c", "raise SystemExit(7)"])
            self.assertEqual(result.returncode, 7)
            self.assertIsNone(metrics["stop"])
            self.assertEqual(metrics["exitCode"], 7)
            self.assertTrue(metrics["completion"]["kernelWaitpidEchild"])

    def test_memory_guard_and_canopy_supervisor_receipt(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary) / "output"
            work = Path(temporary) / "canopy-work"
            child = """
import json, pathlib, sys, time
work = pathlib.Path(sys.argv[1]); work.mkdir()
(work / 'events.jsonl').write_text(json.dumps({'kind':'stage_start','stage':'bootstrap','height':10}) + '\\n' + json.dumps({'kind':'io_progress','height':12,'elapsedMillis':1000}) + '\\n')
blob = bytearray(32 * 1024 * 1024)
time.sleep(120)
"""
            result, metrics = self.complete(
                output,
                [PYTHON, "-c", child, str(work)],
                memory_limit=0.02,
                phase="canopy-preflight",
                work_root=work,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(metrics["stop"], "memory-limit")
            self.assertEqual(metrics["latestProgress"]["height"], 12)
            self.assertEqual(metrics["latestProgress"]["stage"]["stage"], "bootstrap")
            self.assertEqual(metrics["latestProgress"]["nearestCheckpointOrBootstrap"]["height"], 10)
            self.assertTrue((output / "measurements" / "canopy-preflight.json").exists())


if __name__ == "__main__":
    unittest.main()
