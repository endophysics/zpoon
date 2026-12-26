import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

TOOLS = Path(__file__).resolve().parents[1] / 'tools'
sys.path.insert(0, str(TOOLS / 'sinsemilla'))
import delivery
import frontier
import vectors
from historical_note_tree_reference import EMPTY_ROOT, PerfectTree, observation_request, toy_compression


class FrontierReader(unittest.TestCase):
    @staticmethod
    def streams(schedule):
        sent, lean, native = [], [], []
        for pool, batch, request in schedule:
            leaves = [int.from_bytes(bytes.fromhex(x), 'little') for x in request['leaves']]
            result = PerfectTree(leaves, toy_compression).observe().as_dict()
            if not leaves:
                result['root'] = EMPTY_ROOT
            sent.append(frontier.wire(request))
            native.append(result)
            lean.append({'pool': pool, 'batch': batch, **{k: result[k] for k in ('count', 'frontier', 'root')}})
        return sent, lean, native

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.data = Path(temp.name)
        self.sent, self.lean, self.native = self.streams(frontier.cases())
        (self.data / 'native.stdin').write_bytes(b''.join(self.sent))
        for engine in ('lean', 'native'):
            (self.data / f'{engine}.stderr').touch()

    def verify(self):
        for engine, rows in [('lean', self.lean), ('native', self.native)]:
            (self.data / f'{engine}.stdout').write_bytes(b''.join(map(frontier.wire, rows)))
        return frontier.verify(self.data)

    def site(self, pool, count):
        return next(i for i, row in enumerate(self.lean)
                    if row['pool'] == pool and row['count'] == count and not row['batch'])

    def test_empty_batches_in_both_pools(self):
        self.assertEqual(self.verify(), len(self.sent))
        for pool, other in [('orchard', 'ironwood'), ('ironwood', 'orchard')]:
            for count in (4, 9):
                i = self.site(pool, count)
                self.assertEqual(self.sent[i], self.sent[i - 1])
                for field in ('root', 'frontier'):
                    with self.subTest(pool=pool, count=count, field=field):
                        original = self.lean[i][field]
                        replacement = self.lean[self.site(other, count)][field]
                        self.assertNotEqual(original, replacement)
                        self.lean[i][field] = self.native[i][field] = replacement
                        with self.assertRaisesRegex(ValueError, 'empty batch'):
                            self.verify()
                        self.lean[i][field] = self.native[i][field] = original

    def test_single_engine_substitution(self):
        i = self.site('orchard', 4)
        self.lean[i]['root'] = next(row['root'] for row in self.lean if row['count'] == 7)
        with self.assertRaisesRegex(ValueError, 'local construction'):
            self.verify()

    def test_repeated_request_across_pools(self):
        schedule = [('orchard', [11], observation_request([11])),
                    ('orchard', [7], observation_request([11, 7])),
                    ('ironwood', [11], observation_request([11]))]
        sent, lean, native = self.streams(schedule)

        def compare():
            return frontier.check_prefixes(schedule, sent, list(map(frontier.wire, lean)),
                                           list(map(frontier.wire, native)))

        self.assertEqual(compare(), len(schedule))
        lean[-1]['root'] = native[-1]['root'] = native[1]['root']
        with self.assertRaisesRegex(ValueError, 'repeated input'):
            compare()


class ProducerReader(unittest.TestCase):
    """Small producer-only receipts; no installed compiler, SDK or history required."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.data = Path(temp.name)
        pins = tomllib.loads((TOOLS.parent / 'toolchains.lock.toml').read_text())
        lean, rust = pins['lean'], pins['project']
        version, release = lean['release'].removeprefix('v'), rust['rust']
        self.toolchain = '+' + release
        self.manifest = '$SOURCE/tools/sinsemilla/native/Cargo.toml'
        self.build = '$OUTPUT/build'
        self.binary = self.build + '/release/sinsemilla-vectors'
        prefix = '$HOME/lean'
        driver = ['lake', 'env', 'lean']
        cargo = ['cargo', self.toolchain]
        self.argv = {
            'cargo-version': [*cargo, '--version'],
            'rust-version': ['rustc', self.toolchain, '-vV'],
            'lean-version': [*driver, '--version'],
            'lean-prefix': [*driver, '--print-prefix'],
            'native-build': [*cargo, 'build', '--offline', '--target-dir', self.build, '-j4',
                             '--manifest-path', self.manifest, '--release', '--locked'],
            'native-features': [*cargo, 'tree', '--locked', '--offline', '--edges=features',
                                '--manifest-path=' + self.manifest],
            'native-architecture': ['file', self.binary],
            'native': [self.binary],
            'lean': [*driver, '--run', 'Tests/SinsemillaVectors.lean'],
            'coupled-native': [self.binary],
            'coupled-lean': [*driver, '--run', '$OUTPUT/data/SinsemillaReversedDriver.lean'],
        }
        self.stdout = {
            'cargo-version': f'cargo {release} (build details)',
            'rust-version': f"rustc {release}\ncommit-hash: {rust['rust_commit']}\nrelease: {release}",
            'lean-version': f"Lean (version {version}, other-host, commit {lean['source_commit']}, Release)",
            'lean-prefix': prefix,
            'native-architecture': self.binary + ': Mach-O 64-bit executable arm64',
        }
        self.identity = {
            'output': '$OUTPUT/data', 'locked_sources': vectors.ref.SOURCES,
            'source_sha256': vectors.digests(vectors.SOURCE_FILES, vectors.ROOT),
            'lean_companions': {str(p.relative_to(vectors.ROOT)): vectors.digest(p.name.encode())
                                for p in vectors.lean_companions()},
            'native_binary': {'path': self.binary, 'retained_under': self.build, 'architecture': 'Mach-O/64/arm64',
                              'sha256': vectors.digest(b'vector fixture'), 'bytes': 14},
            'lean_interpreter': {'path': prefix + '/bin/lean', 'sha256': vectors.digest(b'lean fixture')},
        }
        (self.data / 'SinsemillaReversedDriver.lean').write_text(vectors.reversed_driver())

    def check(self, relocate=False):
        def write(name, text):
            if relocate:
                text = text.replace('$SOURCE', '/other/source root').replace('$OUTPUT', '/work/out')
                text = text.replace('$HOME', '/new/home')
            (self.data / name).write_text(text)

        commands = []
        for label, stdin in vectors.COMMAND_INPUTS.items():
            commands.append({'label': label, 'stdin': stdin, 'argv': self.argv[label], 'exit': 0,
                             'cwd': '$SOURCE/lean' if 'lean' in label else '$SOURCE'})
            write(label + '.stdout', self.stdout.get(label, ''))
            write(label + '.stderr', '')
        write('commands.json', vectors.canonical(commands).decode())
        write('identity.json', vectors.canonical(self.identity).decode())
        (self.data / 'inventory.json').write_bytes(vectors.canonical(vectors.inventory(self.data)))
        vectors.producer_receipts(self.data)

    def test_relocated_invocations(self):
        self.check()
        self.check(relocate=True)
        self.argv['native-build'].append('--manifest-path=/other/Cargo.toml')
        with self.assertRaisesRegex(ValueError, 'manifest'):
            self.check(relocate=True)

    def test_native_selection(self):
        self.check()
        for old, new, stage in [(self.manifest, '$SOURCE/unrelated/Cargo.toml', 'manifest'),
                                (self.build, '$OUTPUT/other', 'target'),
                                (self.toolchain, '+nightly', 'cargo'), ('--locked', '--quiet', 'locked')]:
            args = self.argv['native-build']
            i = args.index(old)
            args[i] = new
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, stage):
                self.check()
            args[i] = old
        self.argv['native-build'].extend(['--bin', 'other'])
        with self.assertRaisesRegex(ValueError, 'target'):
            self.check()

    def test_pinned_observations(self):
        self.check()
        for name, old, new, stage in [('lean-version', 'version ', 'version 4.0.0, ', 'Lean'),
                                      ('lean-version', 'commit ', 'commit 000, ', 'Lean'),
                                      ('cargo-version', 'cargo ', 'cargo 0.1.0 ', 'cargo'),
                                      ('rust-version', 'commit-hash: ', 'commit-hash: 00', 'rustc'),
                                      ('rust-version', 'release: ', 'release: 0', 'rustc')]:
            positive = self.stdout[name]
            self.stdout[name] = positive.replace(old, new)
            with self.subTest(field=old), self.assertRaisesRegex(ValueError, stage):
                self.check()
            self.stdout[name] = positive
        self.stdout['lean-version'] = ''
        with self.assertRaisesRegex(ValueError, 'Lean'):
            self.check()

    def test_lean_invocations(self):
        self.check()
        for label, i, replacement in [('lean', 2, 'other'), ('lean', -1, 'other/SinsemillaVectors.lean'),
                                      ('coupled-lean', -1, '$OUTPUT/other/SinsemillaReversedDriver.lean')]:
            args = self.argv[label]
            original, args[i] = args[i], replacement
            with self.subTest(command=label, replacement=replacement), self.assertRaisesRegex(ValueError, 'Lean'):
                self.check()
            args[i] = original
        self.stdout['lean-prefix'] = '$HOME/other-lean'
        with self.assertRaisesRegex(ValueError, 'Lean'):
            self.check()

    def test_vector_architecture(self):
        target = self.identity['native_binary']
        record = {'role': 'vectors', 'filename': 'sinsemilla-vectors', 'bytes': target['bytes'],
                  'sha256': target['sha256'], 'architecture': 'Mach-O 64-bit executable arm64'}
        self.check()
        delivery.check_binary(record, target)
        self.stdout['native-architecture'] = self.binary + ': ELF 64-bit LSB pie executable, x86-64, other details'
        with self.assertRaisesRegex(ValueError, 'architecture'):
            self.check()
        # A coherent target need not be the same architecture as the compiler host.
        target['architecture'] = 'ELF/64/x86_64'
        self.check()
        with self.assertRaisesRegex(ValueError, 'architecture'):
            delivery.check_binary(record, target)
        delivery.check_binary({**record, 'architecture': 'ELF 64-bit LSB executable, x86-64'}, target)
        self.stdout['native-architecture'] = '$OUTPUT/other: ELF 64-bit LSB executable, x86-64'
        with self.assertRaisesRegex(ValueError, 'architecture'):
            self.check()


if __name__ == '__main__':
    unittest.main()
