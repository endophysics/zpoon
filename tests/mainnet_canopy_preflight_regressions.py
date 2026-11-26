#!/usr/bin/env python3
"""Exercise the Mainnet probe's real close sequence with harmless process fixtures."""
from pathlib import Path
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from preflight_mainnet_canopy import close_adapter

FIXTURE = """
import json, sys, time
assert json.loads(sys.stdin.readline()) == {'schemaVersion': 2, 'command': 'close'}
print(json.dumps({'schemaVersion': 2, 'outcome': 'closed', 'stage': 'close', 'reasonCode': 'ok'}), flush=True)
assert sys.stdin.read() == ''
if sys.argv[1] == 'timeout':
    time.sleep(60)
elif sys.argv[1] == 'data':
    print('unexpected output after close', flush=True)
elif sys.argv[1] == 'error':
    sys.exit(7)
"""


class CanopyPreflightClose(unittest.TestCase):
    def setUp(self):
        self.events = []

    def launch(self, outcome):
        process = subprocess.Popen([sys.executable, "-c", FIXTURE, outcome], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.addCleanup(self.reap, process)
        return process

    @staticmethod
    def reap(process):
        if process.poll() is None:
            process.kill()
        process.wait(timeout=5)
        process.stdin.close()
        process.stdout.close()

    def event(self, kind, **fields):
        self.events.append((kind, fields))

    def test_ack_then_eof_allows_clean_database_exit(self):
        observed = close_adapter(self.launch("clean"), self.event, 1_046_400, timeout=5)
        self.assertEqual(observed["exitCode"], 0)
        self.assertTrue(observed["stdoutClosed"])
        self.assertEqual([event for event, _ in self.events], ["stage_start", "adapter_close_acknowledged", "stage_complete"])

    def test_ack_is_not_success_when_exit_exceeds_the_bound(self):
        with self.assertRaisesRegex(ValueError, r"acknowledged close but did not exit within 0.1s"):
            close_adapter(self.launch("timeout"), self.event, 1_046_400, timeout=0.1)
        self.assertEqual([event for event, _ in self.events], ["stage_start", "adapter_close_acknowledged"])

    def test_ack_is_not_success_after_unsolicited_output_or_nonzero_exit(self):
        for outcome, diagnostic in (("data", "stdout at EOF"), ("error", "exited with status 7")):
            with self.subTest(outcome=outcome):
                with self.assertRaisesRegex(ValueError, diagnostic):
                    close_adapter(self.launch(outcome), self.event, 1_046_400, timeout=5)
                self.assertEqual(self.events[-1][0], "adapter_close_acknowledged")


if __name__ == "__main__":
    unittest.main()
