"""Controls for retained worker identities, not re-identification of binaries."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools' / 'redpallas'))
from nu8_route_compare import Discrepancy
from nu8_worker import validate


CAPTURE = '6a' * 32
OTHER = 'd3' * 32
ARCH = 'Mach-O 64-bit executable arm64'


def records(entry='acceptance'):
    name = 'nu8_' + entry
    identity = {
        'worker': {'name': name, 'bytes': 712, 'sha256': CAPTURE, 'architecture': ARCH},
        'provider': {'programs': {'shielded': {'architecture': ARCH}, 'pq': {'architecture': ARCH}}},
        'tools': {
            'lean': f"Lean (version 4.37.1, arm64-apple-darwin24.6.0, commit {'c' * 40}, Release)",
            'lake': 'Lake version 5.0.0-src+ccccccc (Lean version 4.37.1)',
            'dependencies': {'bytes': 217, 'sha256': OTHER},
        },
    }
    compiled = {'differences': [], 'programs': {
        name: {'atCapture': CAPTURE, 'finalBuild': CAPTURE, 'bytes': 712},
        'redpallas_history': {'finalBuild': OTHER, 'bytes': 922, 'scope': 'link only; not a historical replay'},
    }}
    return identity, compiled


class WorkerIdentity(unittest.TestCase):
    def test_both_entrypoints_accept_their_selected_records(self):
        for entry in ('acceptance', 'selection'):
            with self.subTest(entry=entry):
                identity, compiled = records(entry)
                validate(identity, entry)
                validate(identity, entry, compiled)

    def test_missing_and_empty_worker_records(self):
        identity, compiled = records()
        for worker in ({}, None, []):
            with self.subTest(worker=worker), self.assertRaisesRegex(Discrepancy, '^worker identity record$'):
                validate(dict(identity, worker=worker), 'acceptance', compiled)
        del identity['worker']
        with self.assertRaisesRegex(Discrepancy, '^worker identity record$'):
            validate(identity, 'acceptance', compiled)

    def test_wrong_role_and_local_paths(self):
        identity, compiled = records()
        for name in ('nu8_selection', '/checkout/bin/nu8_acceptance', 'bin/nu8_acceptance'):
            with self.subTest(name=name), self.assertRaisesRegex(Discrepancy, '^worker executable role$'):
                validate(dict(identity, worker=dict(identity['worker'], name=name)), 'acceptance', compiled)
        identity['worker']['path'] = '/checkout/bin/nu8_acceptance'
        with self.assertRaisesRegex(Discrepancy, '^worker identity record$'):
            validate(identity, 'acceptance', compiled)

    def test_worker_digest_must_be_canonical(self):
        identity, compiled = records()
        for value in ('', CAPTURE.upper(), CAPTURE[:-1], CAPTURE + '\n', 'x' * 64, False):
            identity['worker']['sha256'] = value
            with self.subTest(value=value), self.assertRaisesRegex(Discrepancy, '^worker SHA-256$'):
                validate(identity, 'acceptance', compiled)

    def test_byte_lengths_are_positive_integers_and_match_the_build(self):
        identity, compiled = records()
        for value in (0, -1, True, 712.0, '712'):
            with self.subTest(value=value), self.assertRaisesRegex(Discrepancy, '^worker byte length$'):
                validate(dict(identity, worker=dict(identity['worker'], bytes=value)), 'acceptance', compiled)
        identity['worker']['bytes'] += 1
        with self.assertRaisesRegex(Discrepancy, '^worker/build byte length mismatch$'):
            validate(identity, 'acceptance', compiled)
        compiled['programs']['nu8_acceptance']['bytes'] = True
        with self.assertRaisesRegex(Discrepancy, '^compiled worker byte length$'):
            validate(identity, 'acceptance', compiled)

    def test_architecture_matches_provider_and_compiler(self):
        identity, compiled = records()
        with self.assertRaisesRegex(Discrepancy, '^worker architecture$'):
            worker = dict(identity['worker'], architecture=f'/checkout/bin/nu8_acceptance: {ARCH}')
            validate(dict(identity, worker=worker), 'acceptance', compiled)
        programs = identity['provider']['programs']
        programs['pq']['architecture'] = ARCH.replace('arm64', 'x86_64')
        with self.assertRaisesRegex(Discrepancy, '^worker/provider architecture mismatch$'):
            validate(identity, 'acceptance', compiled)
        programs['pq']['architecture'] = ARCH
        identity['tools']['lean'] = identity['tools']['lean'].replace('arm64', 'x86_64')
        with self.assertRaisesRegex(Discrepancy, '^worker/compiler architecture mismatch$'):
            validate(identity, 'acceptance', compiled)

    def test_build_tools_require_portable_versions_and_dependency_identity(self):
        identity, compiled = records()
        for key, value, stage in (
            ('lean', '/checkout/bin/lean', 'worker compiler identity'),
            ('lake', '/checkout/bin/lake', 'worker Lake identity'),
            ('lake', 'Lake version 5.0.0 (Lean version 4.36.0)', 'worker Lake identity'),
            ('dependencies', {'sha256': OTHER, 'bytes': 217, 'path': '/checkout/lean/lake-manifest.json'},
             'worker dependency identity'),
        ):
            with self.subTest(key=key, value=value), self.assertRaisesRegex(Discrepancy, '^' + stage + '$'):
                validate(dict(identity, tools=dict(identity['tools'], **{key: value})), 'acceptance', compiled)

    def test_consistent_substitute_digest_does_not_match_the_selected_build(self):
        identity, compiled = records('selection')
        identity['worker']['sha256'] = OTHER
        with self.assertRaisesRegex(Discrepancy, '^worker/build capture SHA-256 mismatch$'):
            validate(identity, 'selection', compiled)

    def test_compiled_identity_must_cover_the_worker_and_assert_no_differences(self):
        identity, compiled = records()
        with self.assertRaisesRegex(Discrepancy, '^compiled worker record$'):
            validate(identity, 'acceptance', dict(compiled, programs={}))
        for differences in (['nu8_acceptance'], None, {}):
            with self.subTest(differences=differences), self.assertRaisesRegex(
                Discrepancy, '^compiled worker build differences$'
            ):
                validate(identity, 'acceptance', dict(compiled, differences=differences))

    def test_selected_capture_and_final_build_are_canonical_and_unchanged(self):
        identity, compiled = records()
        for updates, stage in (
            ({'atCapture': None}, 'compiled worker capture SHA-256'),
            ({'finalBuild': CAPTURE.upper()}, 'compiled worker final-build SHA-256'),
            ({'finalBuild': OTHER}, 'compiled worker capture/final-build mismatch'),
        ):
            anchor = compiled['programs']['nu8_acceptance']
            programs = dict(compiled['programs'], nu8_acceptance=dict(anchor, **updates))
            with self.subTest(updates=updates), self.assertRaisesRegex(Discrepancy, '^' + stage + '$'):
                validate(identity, 'acceptance', dict(compiled, programs=programs))
