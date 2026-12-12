"""Deterministic controls for the qualification's separating inputs."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import ironwood_recovery_qualification as gate


def receipt():
    roles = ('ock', 'out', 'pkd', 'shared', 'kdf', 'note', 'esk', 'gd', 'psi', 'rcm', 'commit', 'epk')
    def trace(index):
        return {'rawSha256': '00' * 32, 'branchId': 1, 'actionIndex': index,
                'action': ('01' if index else '02') * 820,
                'calls': [{'role': r, 'input': bytes(range(185)).hex(), 'output': '03' * (564 if r == 'note' else 64)}
                          for r in roles], 'sdkPlaintext': '03' * 564}
    return [{'job': {'kind': 17, 'txIndex': 0}, 'ok': True,
             'ironwoodRecovery': [trace(0), trace(1)],
             'recoveredOutputs': [{'outputIndex': i, 'recipient': ('01' if i else '02') * 43,
                                   'value': i, 'plaintextVersion': 3} for i in range(2)]}]


class IronwoodGateTests(unittest.TestCase):
    def test_failure_boundaries(self):
        # No prefix is needed to exercise the action/receipt substitutions.
        fork = gate.Fork('nu63', 1, gate.INTRO.branch, gate.INTRO.case)
        stage = SimpleNamespace(manifest={'receivedAt': 123})
        attempts = gate._attempts(stage, fork, b'good', receipt(), b'bad', [])
        expected = {frame['request']['id']: outcome for _, outcome, frame in attempts}
        self.assertEqual(expected['ironwood-wrong-ovk'], ('complete', 'historical-receipts'))
        for name in ('missing-output', 'extra-output', 'reordered-output', 'pool-swap', 'transaction-swap'):
            self.assertEqual(expected['ironwood-' + name], ('provider', 'receipt-association'), name)
        self.assertEqual(expected['ironwood-late-commit'], ('provider', 'ironwood-recovery'))
        self.assertEqual(expected[fork.case], 'ok')

    def test_old_rcm_request(self):
        original = receipt()
        trace = original[0]['ironwoodRecovery'][0]
        seed, rho = bytes(range(32)), bytes(range(96, 128))
        personal = b'Zcash_ExpandSeed'
        v3 = personal + seed + b'\x0b' + b'g'*32 + b'p'*32 + b'v'*8 + rho + b's'*32
        trace['calls'][9]['input'] = v3.hex()
        changed = gate._poisons(original)['old-rcm'][0]['ironwoodRecovery'][0]
        data = bytes.fromhex(changed['calls'][9]['input'])
        self.assertEqual(len(data), 81)
        self.assertEqual((data[:16], data[16:48], data[48], data[49:]), (personal, seed, 5, rho))
        self.assertEqual(trace['calls'][9]['input'], v3.hex())

    def test_final_candidate_publication(self):
        # Independent header including CompactSize and solution; the transaction
        # suffix is covered by the raw digest but not by the block hash.
        header = bytes(range(140)) + b'\x03abc'
        raw = header + b'\x01tx'
        tip = sha256(sha256(header).digest()).digest()[::-1].hex()
        fork = gate.LATER
        stage = SimpleNamespace(manifest={'profileId': fork.lane, 'profileSha256': 'ab'*32},
                                profile={'consensus': {'activations': {'nu7': fork.height}}})
        identity = {'tip': tip, 'height': fork.height, 'profileSha256': 'ab'*32}
        row = {'installed': {**identity, 'profile': fork.lane, 'historyBranch': fork.branch, 'historyLeaves': 1},
               'modern': identity, 'headerSpan': [0, len(header)], 'branch': fork.branch, 'historyReset': True,
               'headerRule': 'history-and-authorization', 'before': {'tip': header[4:36][::-1].hex()},
               'block': {'hash': tip, 'rawSha256': sha256(raw).hexdigest(), 'parentHash': header[4:36][::-1].hex()}}
        gate._check_publication(stage, fork, row, raw, len(header))
        for keys, value in [(('installed.tip',), '11'*32), (('modern.tip',), '11'*32),
                            (('installed.tip', 'modern.tip'), '11'*32), (('installed.profile',), 'other'),
                            (('installed.profileSha256', 'modern.profileSha256'), 'cd'*32),
                            (('modern.profileSha256',), 'cd'*32), (('modern.height',), 479),
                            (('installed.historyBranch', 'branch'), gate.INTRO.branch),
                            (('historyReset',), False), (('installed.historyLeaves',), True),
                            (('block.hash',), '11'*32), (('block.rawSha256',), '22'*32)]:
            altered = deepcopy(row)
            for key in keys:
                parent, _, field = key.rpartition('.')
                (altered[parent] if parent else altered)[field] = value
            with self.subTest(keys=keys), self.assertRaises(gate.QualificationError):
                gate._check_publication(stage, fork, altered, raw, len(header))

    def test_poisons_preserve_job_and_have_exact_inventory(self):
        original = receipt()
        baseline = deepcopy(original)
        poisons = gate._poisons(original)
        self.assertEqual(set(poisons), set(gate.POISONS))
        # A changed OVK message under an SDK success is not a genuine authentication failure.
        self.assertEqual(gate.CASE_FAMILIES['ironwood-wrong-ovk'],
                         ('ironwood-native-rejection', 'ironwood-continuation'))
        self.assertEqual(gate.CASE_FAMILIES['ironwood-wrong-ovk-input'], ('ironwood-receipt-refusal',))
        self.assertEqual(len(gate.CASE_IDS), 5 + len(poisons))
        self.assertEqual(original, baseline)
        for name, value in poisons.items():
            self.assertNotEqual(value, original, name)
            if name in ('pool-swap', 'transaction-swap'):
                self.assertNotEqual(value[0]['job'], original[0]['job'], name)
            else:
                self.assertEqual(value[0]['job'], original[0]['job'], name)

    def test_late_checks_keep_earlier_calls_unchanged(self):
        original = receipt()
        poisons = gate._poisons(original)
        calls = original[0]['ironwoodRecovery'][0]['calls']
        for name, role in (('late-esk', 'esk'), ('late-commit', 'commit'), ('late-epk', 'epk')):
            altered = poisons[name][0]['ironwoodRecovery'][0]['calls']
            index = next(i for i, row in enumerate(calls) if row['role'] == role)
            self.assertEqual(altered[:index], calls[:index])
            self.assertEqual(altered[index]['input'], calls[index]['input'])
            self.assertNotEqual(altered[index]['output'], calls[index]['output'])
            self.assertEqual(altered[index + 1:], calls[index + 1:])

    def test_copied_trace_and_output_keep_the_corrected_index(self):
        poisons = gate._poisons(receipt())
        copied = poisons['duplicate-trace'][0]['ironwoodRecovery']
        self.assertEqual(copied[1]['actionIndex'], 1)
        self.assertEqual(copied[1]['action'], copied[0]['action'])
        outputs = poisons['duplicate-output'][0]['recoveredOutputs']
        self.assertEqual(outputs[1]['outputIndex'], 1)
        self.assertEqual(outputs[1]['recipient'], outputs[0]['recipient'])


if __name__ == '__main__':
    unittest.main()
