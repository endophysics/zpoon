"""Deterministic local tests of the public one-shot transport supervisor."""
import importlib.util
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location('nu8_transport_exchange', ROOT / 'tools/nu8_transport_exchange.py')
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
        line = b'{"request":{},"valid":false}\n'
        source = 'import sys; sys.stdin.buffer.read(); sys.stdout.buffer.write(' + repr(line) + ')'
        self.assertEqual(self.run_child(source), (0, line))


if __name__ == '__main__':
    unittest.main()
