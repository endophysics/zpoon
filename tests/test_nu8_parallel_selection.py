"""Controls over a genuinely successful retained selection pair (no worker rebuild)."""

from hashlib import sha256
import os
from pathlib import Path
from shutil import copytree
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import nu8_parallel_selection as selection
from nu8_selection_capsule import load
from nu8_selection_scenarios import L1, L2, Y, wire


@unittest.skipUnless(os.environ.get('NU8_PARALLEL_SELECTION_INPUTS') and os.environ.get('NU8_PARALLEL_SELECTION_OUT'),
                     'set NU8_PARALLEL_SELECTION_INPUTS and NU8_PARALLEL_SELECTION_OUT to a retained run')
class ParallelSelectionControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = Path(os.environ['NU8_PARALLEL_SELECTION_INPUTS'])
        cls.out = Path(os.environ['NU8_PARALLEL_SELECTION_OUT'])
        cls.summary = selection.check(cls.inputs, cls.out)

    def test_completed_replacement_after_private_refusal(self):
        result = self.summary
        self.assertTrue(result['equal'])
        self.assertEqual(result['privateRefusal']['checkedHeights'], [600, 601])
        self.assertEqual(result['privateRefusal']['blockedHeight'], 602)
        self.assertFalse(result['privateRefusal']['published'])
        self.assertEqual(result['states'][selection.INSTALL], result['states'][selection.ABORT])
        self.assertNotEqual(result['states'][selection.INSTALL], result['states'][selection.REPLACE])
        self.assertEqual([charge['total'] for charge in result['charges'][selection.REPLACE]], [0, 0, 1])
        self.assertEqual(set(result['retiredTickets']), set(selection.STALE))
        self.assertTrue(any(row['step'] == selection.REPLACE and row['case'] == L2
                            for row in result['telemetry']['attempts']))

    def test_rebound_receipts_do_not_hide_semantic_mutations(self):
        def omit(value, _):
            return dict(value, attempts=value['attempts'][:-1])

        def substitute(value, donor):
            # Preserve the receiving owner and rank while substituting the
            # genuine alternative source frame at the same height.
            return dict(value, block=donor['block'])

        def premature(value, donor):
            return dict(value, state=donor['detail'])  # genuine H601 private after-image

        def incomplete(value, _):
            value['state']['historical']['maps'].pop('ironwoodNullifiers')
            return value

        controls = [
            ('replies', selection.ABORT, None, omit, 'funded-abort attempted edge count'),
            ('requests', 'checked-' + L1, 'checked-' + Y, substitute, 'checked-live-h601 command and owner'),
            ('replies', selection.ABORT, 'inspect-' + L1, premature, 'live-competing-h601 published complete state'),
            ('replies', selection.REPLACE, None, incomplete, 'live-h602 published complete state'),
        ]
        for kind, label, donor, mutate, error in controls:
            with self.subTest(control=mutate.__name__), tempfile.TemporaryDirectory() as temp:
                out = Path(temp) / 'run'
                copytree(self.out, out)
                folder = out / 'parallel'
                path = folder / 'receipt.json'
                receipt = load(path.read_bytes())
                rows = {row[0]: row for row in receipt['rows']}
                file = folder / (kind + '.jsonl')
                request = kind == 'requests'
                labels = list(rows)[int(request):]
                with file.open('rb') as stream:
                    lines = dict(zip(labels, stream, strict=True))
                # Rebind just the changed frame to its receipt, without
                # re-encoding any other command or result.
                lines[label] = wire(mutate(load(lines[label]), load(lines[donor]) if donor else None))
                rows[label][1 if request else 2] = sha256(lines[label]).hexdigest()
                path.write_bytes(wire(receipt))
                with file.open('wb') as stream:
                    stream.writelines(lines.values())
                with self.assertRaisesRegex(ValueError, error):
                    selection.check(self.inputs, out)


if __name__ == '__main__':
    unittest.main()
