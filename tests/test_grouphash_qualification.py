import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from tools.grouphash import cases, compare, controls, qualify, reference as ref, sdk

ROOT = Path(__file__).resolve().parents[1]
VECTORS = json.loads((ROOT / 'tools/grouphash/vectors.json').read_bytes())


def published():
    row = VECTORS['hash']
    return cases.Case('published', 'primary', {k: row[k] for k in ('domain', 'message')} | {'op': 'hash'})


class GroupHashQualificationTest(unittest.TestCase):
    def test_published_vector_and_nearby_stage_fault(self):
        c = published()
        good = ref.evaluate(c.request, {})
        self.assertEqual(good['encoding'], ref.encoding(ref.jacobian_to_affine(VECTORS['hash']['jacobian'])))
        expected = {c.name: good}
        compare.compare_stream((c,), compare.wire(good), expected, {}, 'lean')
        wrong = controls.changed_xmd('omit-xor', c.request)
        self.assertEqual((wrong['b0'], wrong['b1']), (good['b0'], good['b1']))
        with self.assertRaises(compare.Mismatch) as rejected:
            compare.compare_stream((c,), compare.wire(wrong), expected, {}, 'lean')
        self.assertEqual((rejected.exception.case, rejected.exception.stage), (c.name, 'b2'))

    def test_oversize_rejection_preserves_the_next_valid_occurrence(self):
        a = cases.Case('oversize', 'boundary', cases.hash_request(('é' * 114).encode(), b''))
        b = published()
        expected = {a.name: {'error': 'domain'}, b.name: ref.evaluate(b.request, {})}
        self.assertEqual(ref.evaluate(a.request, {}), expected[a.name])
        good = [expected[a.name], expected[b.name]]
        compare.compare_stream((a, b), compare.jsonl(good), expected, {}, 'lean')
        with self.assertRaises(compare.Mismatch) as rejected:
            compare.compare_stream((a, b), compare.jsonl(good[1:]), expected, {}, 'lean')
        self.assertEqual(rejected.exception.stage, 'inventory')
        with self.assertRaises(compare.Mismatch) as rejected:
            compare.compare_stream((a, b), compare.jsonl(reversed(good)), expected, {}, 'lean')
        self.assertEqual(rejected.exception.stage, 'error')

    def test_complete_reader_binds_occurrences_to_exact_requests(self):
        c = published()
        t0 = cases.Case('hash-s-0000', 'sinsemilla-s', cases.hash_request(b'z.cash:SinsemillaS', bytes(4)))
        t1 = cases.Case('hash-s-1023', 'sinsemilla-s', cases.hash_request(b'z.cash:SinsemillaS', b'\xff\x03\0\0'))
        selected = (c, t0, t1)
        exact = [case.roster() for case in selected]
        compare.require_roster(selected, compare.jsonl(exact))
        for changed in (exact[:1], [exact[0], exact[1], exact[1]]):
            with self.assertRaises(compare.Mismatch) as rejected:
                compare.require_roster(selected, compare.jsonl(changed))
            self.assertEqual(rejected.exception.stage, 'inventory')
        switched_message = dict(t1.request, message=b'1023'.hex())
        with self.assertRaises(compare.Mismatch) as rejected:
            compare.require_requests(selected, compare.jsonl([c.request, t0.request, switched_message]), 'lean')
        self.assertEqual(rejected.exception.stage, 'requests')

    def test_response_transport_isnt_a_semantic_rejection(self):
        c = cases.Case('oversize', 'boundary', cases.hash_request(b'x' * 228, b''))
        expected = {'oversize': {'error': 'domain'}}
        compare.compare_stream((c,), b'{"error":"domain"}\n', expected, {}, 'lean')
        for bad in (b'{"error":"oops","error":"domain"}\n', b'{"error":"domain"}'):
            with self.assertRaises(compare.Mismatch) as rejected:
                compare.compare_stream((c,), bad, expected, {}, 'lean')
            self.assertEqual(rejected.exception.stage, 'transport')

    def test_swu_zero_sign_and_inverse_components(self):
        anchors = [ref.jacobian_to_affine(VECTORS['map'][str(u)]) for u in (0, 1)]
        self.assertEqual([ref.map_point(u) for u in (0, 1)], anchors)
        x, y = anchors[1]
        negative = ref.map_point(ref.Q - 1)
        self.assertEqual(negative, (x, ref.Q - y))
        add_then_map = ref.encoding(ref.isogeny(ref.add(anchors[1], negative)))
        self.assertEqual(add_then_map, '00' * 32)
        self.assertNotEqual(ref.encoding(ref.isogeny(ref.add(anchors[1], anchors[0]))), add_then_map)


class NativeProvenanceTest(unittest.TestCase):
    def setUp(self):
        self.evidence = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.files = {name: {'bytes': 0 if name.endswith('.stderr') else len(name),
                             'sha256': hashlib.sha256(name.encode()).hexdigest()}
                      for name in qualify.EVIDENCE_FILES}
        self.lock = {'bytes': 2048, 'sha256': 'c' * 64}
        # Compiler host triples, recorded execution platform, and executable format are distinct facts.
        self.lean = ('Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit '
                     '6be762c4573d467cf3159beda61a8e74cc269a36, Release)')
        self.compiler = {'version': self.lean, 'bytes': 256, 'sha256': 'a' * 64}

    def receipts(self, *, cwd='/absent/selected-checkout', work='/absent/native-run',
                 selector='1.100.0', rust_release='1.100.0', worker=None):
        manifest = {
            'launcher': ['python3', 'tools/zpoon.py', 'grouphash', 'run', '--out', '/absent/output'],
            'host': {'platform': 'Darwin', 'machine': 'arm64'},
            'source': {qualify.OBSERVER_LOCK: self.lock},
        }
        if selector != '1.100.0':
            manifest['launcher'].append('--rust-toolchain=' + selector)
        if worker is not None:
            manifest['launcher'].extend(['--lean', worker])
        rust = {
            'cargo': f'cargo {rust_release} (123456789 2026-11-05)',
            'rustc': (f'rustc {rust_release} (abcdef123 2026-11-09)\nbinary: rustc\n'
                      f'release: {rust_release}\nhost: x86_64-unknown-linux-gnu\n'
                      'commit-hash: abcdef1230000000000000000000000000000000\ncommit-date: 2026-11-09'),
        }
        records = {}
        for lane in ('lean', 'sdk-tap', 'sdk-public'):
            if lane == 'lean':
                binary = worker or cwd + '/lean/.lake/build/bin/grouphash_vectors'
            else:
                binary = work + '/target/debug/grouphash-observer'
            toolchain = {'lean': self.lean} if lane == 'lean' else rust
            executable = {'path': binary, 'format': 'Mach-O 64-bit executable arm64',
                          'bytes': 2048, 'sha256': 'b' * 64}
            requests = 'sdk-public.requests.jsonl' if lane == 'sdk-public' else 'requests.jsonl'
            records[lane + '.run'] = dict(
                command=[binary], cwd=cwd, exitCode=0, stdin=self.files[requests],
                stdout=self.files[lane + '.stdout.jsonl'], stderr=self.files[lane + '.stderr'],
                toolchain=dict(toolchain), executable=dict(executable),
            )
            if lane == 'lean':
                continue
            pasta = 'tap' if lane == 'sdk-tap' else 'original'
            paths = [f'{work}/{pasta}/pasta_curves-0.6.1', f'{work}/original/orchard-0.16.0',
                     f'{work}/original/sinsemilla-0.2.0']
            command = ['cargo', '+' + selector, 'build', '--offline', '--locked', '-j2',
                       '--manifest-path', cwd + '/tools/grouphash/native/Cargo.toml',
                       '--target-dir', work + '/target', '--config', 'paths=' + json.dumps(paths, separators=(',', ':'))]
            if lane == 'sdk-tap':
                command += ['--features', 'sdk-tap']
            records[lane + '.build'] = dict(
                command=command, cwd=cwd, exitCode=0, stdout=self.files[lane + '.build.stdout'],
                stderr=self.files[lane + '.build.stderr'], toolchain=dict(toolchain), executable=dict(executable),
                cargoHome='/absent/cargo', lock=self.lock,
                crateInputs={name: self.files[f'sdk/{sdk.package_file(name)}'] for name in sdk.PACKAGES},
                overlay=self.files['sdk-overlay.diff'] if lane == 'sdk-tap' else None,
            )
        return manifest, records

    def validate(self, manifest, records, *, compiler=None):
        for name, record in records.items():
            (self.evidence / (name + '.json')).write_bytes(compare.wire(record))
        return qualify._native_provenance(ROOT, self.evidence, manifest, self.files, compiler=compiler)

    def test_selected_caller_is_relocatable_and_standalone_is_version_only(self):
        selected = self.validate(*self.receipts(), compiler=self.compiler)
        relocated = self.validate(*self.receipts(cwd='/new/repo', work='/new/temp/fresh'))
        self.assertEqual(relocated['lean']['workerSelection'], 'selected')
        self.assertEqual(relocated['rust'], selected['rust'])
        self.assertIn('matches audit', selected['scope']['leanCompiler'])
        self.assertIn('no audit account', relocated['scope']['leanCompiler'])
        self.assertIn('binary identity not recorded', relocated['scope']['leanCompiler'])

    def test_foreign_lean_version_fails_independently_of_audit(self):
        manifest, records = self.receipts()
        foreign = self.lean.replace('4.37.1', '0.0.0')
        records['lean.run']['toolchain']['lean'] = foreign
        with self.assertRaisesRegex(ValueError, 'Lean toolchain'):
            self.validate(manifest, records, compiler={'version': foreign})

    def test_combined_read_rejects_another_audit_compiler_account(self):
        different = self.compiler | {'version': self.lean.replace('x86_64-unknown-linux-gnu', 'arm64-apple-darwin')}
        with self.assertRaisesRegex(ValueError, 'audit compiler version'):
            self.validate(*self.receipts(), compiler=different)

    def test_observer_command_binds_manifest_target_features_and_overlay_routes(self):
        changes = (
            ('sdk-public', 7, '/unrelated/Cargo.toml'),
            ('sdk-public', 9, '/unrelated/target'),
            ('sdk-public', 1, '+stable'),
            ('sdk-tap', -1, 'other-feature'),
            ('sdk-tap', 11, 'paths=["/unrelated/tap/pasta_curves-0.6.1",'
                            '"/absent/native-run/original/orchard-0.16.0",'
                            '"/absent/native-run/original/sinsemilla-0.2.0"]'),
            ('sdk-public', 11, 'paths=["/absent/native-run/tap/pasta_curves-0.6.1",'
                               '"/absent/native-run/original/orchard-0.16.0",'
                               '"/absent/native-run/original/sinsemilla-0.2.0"]'),
        )
        for lane, index, changed in changes:
            with self.subTest(lane=lane, index=index):
                manifest, records = self.receipts()
                records[lane + '.build']['command'][index] = changed
                with self.assertRaisesRegex(ValueError, f'{lane}: wrong observer command'):
                    self.validate(manifest, records)

    def test_observer_binds_checkout_and_cargo_output_to_run(self):
        manifest, records = self.receipts()
        build, run = records['sdk-public.build'], records['sdk-public.run']
        build['cwd'] = run['cwd'] = '/unrelated/checkout'
        with self.assertRaisesRegex(ValueError, 'observer caller cwd'):
            self.validate(manifest, records)
        build['cwd'] = run['cwd'] = '/absent/selected-checkout'
        for record in (build, run):
            record['executable']['path'] += '-other'
        run['command'] = [run['executable']['path']]
        with self.assertRaisesRegex(ValueError, 'wrong observer binary'):
            self.validate(manifest, records)

    def test_build_and_run_compiler_records_must_match_selection(self):
        manifest, records = self.receipts()
        records['sdk-tap.run']['toolchain']['cargo'] = 'cargo 1.91.0'
        with self.assertRaisesRegex(ValueError, 'build/run toolchain'):
            self.validate(manifest, records)
        with self.assertRaisesRegex(ValueError, 'release differs from selected rustup toolchain'):
            self.validate(*self.receipts(rust_release='1.91.0'))

    def test_worker_and_rust_overrides_are_explicit_and_scoped(self):
        manifest, records = self.receipts(selector='1.101.0-x86_64-unknown-linux-gnu',
                                          rust_release='1.101.0', worker='/alternate/worker')
        actual = self.validate(manifest, records, compiler=self.compiler)
        self.assertEqual(actual['lean']['workerSelection'], 'explicit-override')
        self.assertEqual(actual['rust']['toolchainSelection'], 'explicit-override')
        self.assertIn('selected build not verified', actual['scope']['leanWorker'])
        del manifest['launcher'][-2:]
        with self.assertRaisesRegex(ValueError, 'wrong selected caller executable'):
            self.validate(manifest, records)
        alias = self.validate(*self.receipts(selector='stable', rust_release='1.101.0'))
        self.assertIn('alias resolution not independently verified', alias['scope']['sdkCompiler'])

    def test_missing_and_malformed_receipt_fields_fail_closed(self):
        manifest, records = self.receipts()
        records['sdk-public.run']['exitCode'] = False
        with self.assertRaisesRegex(ValueError, 'raw execution receipt'):
            self.validate(manifest, records)
        del records['sdk-public.run']['exitCode']
        with self.assertRaisesRegex(ValueError, 'malformed receipt'):
            self.validate(manifest, records)


if __name__ == '__main__':
    unittest.main()
