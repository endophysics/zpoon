"""Execution claims are distinct from transport hashes and unparsed logs."""

from copy import deepcopy
import unittest

from tools.grouphash import review


class ExecutionAccountTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = review.ROOT
        contract = review.qualify.identity(root / review.qualify.CONTRACT)
        fixture = review.transport.load(root / 'tools/ironwood/locks/Recorded.json')['fixture']
        cls.selected = {'revision': 'ab' * 20, 'contract': 'cb' * 32,
                        'sourceInventory': {'sha256': '34' * 32, 'bytes': 1024}}
        cls.compiler = {'version': 'selected', 'sha256': '45' * 32, 'bytes': 80}
        cls.external = {'path': '/sandbox/client/.lake/build/bin/grouphash_client', 'executable': '56' * 32}
        binary = {'sha256': '67' * 32, 'bytes': 2048, 'format': 'Mach-O 64-bit executable arm64'}
        launcher = ['python3', 'tools/zpoon.py', 'grouphash', 'run', '--out', '/tmp/native']
        cls.native = {'manifestSha256': '78' * 32, 'launcher': launcher,
                      'host': {'platform': 'Darwin', 'machine': 'arm64'},
                      'lean': {'workerSelection': 'selected', 'executable': {**binary, 'path': '/bin/worker'}},
                      'sdkArchives': {'orchard.crate': {'bytes': 1024, 'sha256': '89' * 32}}}
        gates = {key: {'command': key, 'exitCode': 0} for key in review.GATES}
        gates['check']['command'] = f"python3 tools/zpoon.py --expected-contract-digest {cls.selected['contract']} check"
        gates['update']['sameReviewedDelta'] = True
        gates['worker']['executable'] = binary
        gates['native'] = {'commands': [launcher, [f"python3 tools/zpoon.py grouphash read --evidence /tmp/native "
                                                   f"--manifest-sha256 {cls.native['manifestSha256']}"]], 'exitCode': 0}
        cls.account = {
            'schema': 'zpoon.grouphash.execution.v1', 'revision': cls.selected['revision'],
            'contract': {**contract, 'digest': cls.selected['contract']}, 'compiler': cls.compiler,
            'inputs': {'inventory': cls.selected['sourceInventory']}, 'gates': gates,
            'client': {'command': 'python3 tools/public_consumer.py --target grouphash_client', 'exitCode': 0,
                       'entrypoints': ['lake env lean --run GroupHashClient.lean', cls.external['path']],
                       'executable': {**binary, 'sha256': cls.external['executable']}},
            'profileGate': {'command': 'lake env lean ../tools/grouphash/Claims.lean', 'exitCode': 0,
                            'types': 'claims.log', 'bindings': 'audit/inventory.json'},
            'host': {'os': 'Darwin', 'machine': 'arm64'}, 'nativeSDK': cls.native['sdkArchives'],
            'standaloneReviewPin': cls.native['manifestSha256'],
            'historyLocks': {'Recorded': {'fixtureSelectedNotExecuted': fixture}},
            'ironwoodComparator': {'invocations': [{'run': {'exitCode': 1}}]},
        }

    def check(self, account):
        return review.execution(account, self.selected, self.compiler, self.external, self.native)

    def test_selected_fixture_is_not_an_executed_gate(self):
        self.assertEqual(self.check(self.account)['H424'], 'not executed')
        old = {'revision': '91' * 20, 'manifestSha256': '12' * 32, 'items': ['check', 'client']}
        report = self.check({**self.account, 'reuse': old})
        self.assertEqual(report['reuse'], old)
        with self.assertRaisesRegex(ValueError, 'reuse'):
            self.check({**self.account, 'reuse': {**old, 'items': ['H424']}})
        with self.assertRaisesRegex(ValueError, 'H424'):
            self.check({**self.account, 'historyLocks': {'Recorded': {'exitCode': 0}}})

    def test_required_status_is_an_integer_success_even_on_reuse(self):
        for path, code in [('client', 17), ('client', False), ('profileGate', '0'),
                           ('kernel', None), ('native', 0.0), ('check', 1)]:
            with self.subTest(path=path, code=code):
                account = deepcopy(self.account)
                row = account[path] if path in account else account['gates'][path]
                row.update(exitCode=code, stdout='passed')
                account['reuse'] = {'revision': '91' * 20, 'manifestSha256': '12' * 32, 'items': [path]}
                with self.assertRaisesRegex(ValueError, path + ' exitCode'):
                    self.check(account)
        account = deepcopy(self.account)
        del account['gates']['check']
        with self.assertRaisesRegex(ValueError, 'gates.*check'):
            self.check(account)

    def test_cross_record_contradictions(self):
        for path, field in [('schema', 'schema'), ('revision', 'revision'), ('contract.digest', 'contract'),
                            ('contract.sha256', 'contract'), ('compiler.sha256', 'compiler'),
                            ('inputs.inventory.bytes', 'inventory'), ('client.executable.sha256', 'client executable'),
                            ('client.entrypoints', 'client entrypoints'), ('profileGate.bindings', 'profile outputs'),
                            ('gates.update.sameReviewedDelta', 'delta'), ('gates.check.command', 'check contract'),
                            ('gates.worker.executable.sha256', 'worker executable'), ('nativeSDK', 'SDK selection'),
                            ('gates.native.commands', 'native commands'), ('standaloneReviewPin', 'native manifest'),
                            ('host.machine', 'native host')]:
            with self.subTest(path=path):
                account = deepcopy(self.account)
                target = account
                *parents, key = path.split('.')
                for name in parents:
                    target = target[name]
                target[key] = 'f' * 64
                with self.assertRaisesRegex(ValueError, field):
                    self.check(account)


if __name__ == '__main__':
    unittest.main()
