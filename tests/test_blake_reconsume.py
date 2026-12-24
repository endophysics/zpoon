"""Receipt identity is separate from semantic reconsumption and live launch."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import blake_reconsume as reader
import bonsai_programs as programs
from observations import sha256


class RetainedRoles(unittest.TestCase):
    def test_receipt_paths_are_labels_not_executables(self):
        ids = {role: {'path': '/recorded/' + name, 'sha256': 'a' * 64}
               for role, name in (programs.LEAN | programs.NATIVE).items()}
        programs.validate_ids(ids)
        for selection in (False, True):
            args = [ids['selection' if selection else 'worker']['path'], '--local-bonsai', '--legacy-h600',
                    '/original/profiles/configured-regtest-nu7.json', '/original/Prefix-complete/initialize.jsonl',
                    '/original/Prefix-complete/advance.jsonl', '/recorded/sha256-batch', '/recorded/blake2b256-batch',
                    '/recorded/historical-canopy-reference', '/recorded/bonsai-native', 'a' * 64,
                    sha256(programs.LOCK), '/recorded/shielded-native']
            if selection:
                args.append('599')
            programs.check_argv(args, 'local', ids, selection=selection)
            for i, bad in [(0, '/other'), (1, '--native'), (6, args[7]), (10, 'b' * 64), (11, 'c' * 64)]:
                changed = args.copy()
                changed[i] = bad
                with self.subTest(field=i, selection=selection), self.assertRaisesRegex(ValueError, 'worker command'):
                    programs.check_argv(changed, 'local', ids, selection=selection)
        del ids['pq']
        with self.assertRaisesRegex(ValueError, 'role inventory'):
            programs.validate_ids(ids)

    def test_recovery_outcome_is_typed_and_pinned(self):
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td) / 'recovery/nu8-selected/Campaign'
            folder.mkdir(parents=True)
            case = folder / 'check-h601.json'
            row = dict(status='ok', reason='', height=601, progress=True, generation=2)
            case.write_text(json.dumps(row))
            with self.assertRaisesRegex(ValueError, 'recovery outcome: check-h601'):
                reader.recovery(Path(td))
            case.write_text(json.dumps(dict(row, progress=1, observed={})))
            with self.assertRaisesRegex(ValueError, 'retained recovery observation: check-h601'):
                reader.recovery(Path(td))


if __name__ == '__main__':
    unittest.main()
