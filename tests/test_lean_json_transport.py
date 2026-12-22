"""Run after `lake build historical_worker historical_policy_observer offline_context_probe`."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / 'lean/.lake/build/bin'


def repeated(document, key):
    start = json.dumps(key) + ':'
    before, after = json.dumps(document, separators=(',', ':')).split(start, 1)
    value, _ = json.JSONDecoder().raw_decode(after)
    for spelling in (start, '"\\u%04x' % ord(key[0]) + start[2:]):
        yield before + start + json.dumps(value) + ',' + spelling + after


class Transport(unittest.TestCase):
    def test_worker_malformed_frame_never_dispatches_close(self):
        close = {'schemaVersion': 2, 'command': 'close'}
        frames = [*repeated(close, 'command'), json.dumps(close)]
        result = subprocess.run([BIN / 'historical_worker'], input='\n'.join(frames) + '\n',
                                timeout=15, capture_output=True, text=True, check=True)
        self.assertEqual([json.loads(line)['outcome'] for line in result.stdout.splitlines()],
                         ['operational', 'operational', 'closed'])

    def check_file(self, executable, data, key, code, *args):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'request.json'
            def invoke(text):
                path.write_text(text)
                return subprocess.run([BIN / executable, path, *args], timeout=15,
                                      text=True, capture_output=True)
            valid = invoke(json.dumps(data))
            self.assertEqual(valid.returncode, 0, valid.stderr)
            self.assertEqual(json.loads(valid.stdout)['outcome'], 'ok')
            for duplicate in repeated(data, key):
                rejected = invoke(duplicate)
                self.assertEqual((rejected.returncode, rejected.stdout), (code, ''))
                self.assertTrue(rejected.stderr)

    def test_profile_nested_key(self):
        profile = json.loads((ROOT / 'profiles/configured-regtest-nu7.json').read_text())
        self.check_file('historical_policy_observer', profile, next(iter(profile['consensus'])),
                        1, '--heights', '1')

    def test_probe_nested_key(self):
        request = dict(command='offline_context_arithmetic', schema_version=1, case='tiny',
                       operation='subsidy', header=dict(time=1, difficulty_bits=0),
                       context=dict(height=1, received_at=1, parents=[],
                                    parent_nsm_value_balance_zat=0, miner_fees_zat=0))
        self.check_file('offline_context_probe', request, 'height', 2)


if __name__ == '__main__':
    unittest.main()
