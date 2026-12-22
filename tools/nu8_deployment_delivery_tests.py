#!/usr/bin/env python3
"""Small independent negative controls for the deployment delivery reader."""
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import nu8_deployment_delivery as d


class ScopeControls(unittest.TestCase):
    def setUp(self):
        self.positive = d.encoding({'case': 'A', 'status': 'accepted', 'state': {'reserve': 3}})
        self.manifest = d.encoding({'format': 'nu8-deployment-scope-inventory-v1', 'files': {'positive.json': d.info(self.positive)}})
        self.scope = {'root': 'unused', 'manifest': 'inventory.json', 'manifest_identity': d.info(self.manifest), 'required': ['positive.json'], 'assertions': [{'file': 'positive.json', 'pointer': '/case', 'equals': 'A'}, {'file': 'positive.json', 'pointer': '/state/reserve', 'equals': 3}], 'association': 'original campaign'}
        self.files = {'evidence/regressions/inventory.json': self.manifest, 'evidence/regressions/positive.json': self.positive}

    def check(self):
        d.check_scope(self.scope, self.files, 'evidence/regressions/')

    def test_baseline(self):
        self.check()

    def test_missing_positive(self):
        del self.files['evidence/regressions/positive.json']
        with self.assertRaises(ValueError): self.check()

    def test_swapped_identity_even_with_rewritten_inventory(self):
        replacement = d.encoding({'case': 'B', 'status': 'accepted', 'state': {'reserve': 3}})
        self.files['evidence/regressions/positive.json'] = replacement
        manifest = d.encoding({'format': 'nu8-deployment-scope-inventory-v1', 'files': {'positive.json': d.info(replacement)}})
        self.files['evidence/regressions/inventory.json'] = manifest
        with self.assertRaises(ValueError): self.check()
        self.scope['manifest_identity'] = d.info(manifest)
        with self.assertRaises(ValueError): self.check()

    def test_omitted_state_coordinate(self):
        replacement = d.encoding({'case': 'A', 'status': 'accepted', 'state': {}})
        manifest = d.encoding({'format': 'nu8-deployment-scope-inventory-v1', 'files': {'positive.json': d.info(replacement)}})
        self.files['evidence/regressions/positive.json'] = replacement
        self.files['evidence/regressions/inventory.json'] = manifest
        self.scope['manifest_identity'] = d.info(manifest)
        with self.assertRaises(ValueError): self.check()

    def test_compiled_companions_are_excluded(self):
        for path in ('source/foo.olean.private', 'source/foo.ir.sig', 'evidence/a/raw'):
            with self.subTest(path=path), self.assertRaises(ValueError):
                d.content_check(path, b'\x7fELF' if path.endswith('/raw') else b'x')


class ArchiveControls(unittest.TestCase):
    def test_build_and_verify_relocated(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            evidence = root / 'evidence'
            scope = evidence / 'scope'
            scope.mkdir(parents=True)
            data = d.encoding({'case': 'A', 'status': 'accepted'})
            (scope / 'positive.json').write_bytes(data)
            inventory = d.encoding({'format': 'nu8-deployment-scope-inventory-v1', 'files': {'positive.json': d.info(data)}})
            (scope / 'inventory.json').write_bytes(inventory)
            pin = {'revision': 'b' * 40, 'fileCount': 1, 'contentSha256': 'c' * 64}
            spec = {'format': 'nu8-deployment-selection-v1', 'revision': 'a' * 40, 'upstream': 'https://example.invalid/repo', 'source_files': ['requirements/pin.json'], 'dependency': {'path': 'vendor/test', 'pin': 'requirements/pin.json', 'upstream': 'https://example.invalid/vendor'}, 'scopes': {'originals': {'root': 'scope', 'manifest': 'inventory.json', 'manifest_identity': d.info(inventory), 'required': ['positive.json'], 'assertions': [{'file': 'positive.json', 'pointer': '/status', 'equals': 'accepted'}], 'association': 'original run'}}, 'external': [], 'excluded_binaries': [], 'unavailable': [], 'sensitivity_review': 'reviewed; no real private keys, credentials or wallet material'}
            selection = root / 'selection.json'
            selection.write_bytes(d.encoding(spec))
            archive = root / 'delivery.tar.xz'
            args = SimpleNamespace(selection=str(selection), evidence=str(evidence), scope=['originals=' + str(scope)], output=str(archive))
            with patch.object(d, 'source_files', return_value={'requirements/pin.json': d.encoding(pin)}), patch.object(d, 'vendor_content', return_value=(1, 'c' * 64)), patch.object(d.subprocess, 'check_output', return_value='b' * 40 + '\n'):
                d.build(args)
            relocated = root / 'relocated'
            relocated.mkdir()
            moved = relocated / archive.name
            archive.rename(moved)
            descriptor = Path(str(archive) + '.json')
            moved_descriptor = relocated / descriptor.name
            descriptor.rename(moved_descriptor)
            d.verify(SimpleNamespace(selection=str(selection), archive=str(moved), descriptor=str(moved_descriptor)))
            data = bytearray(moved.read_bytes())
            data[-1] ^= 1
            moved.write_bytes(data)
            with self.assertRaises(ValueError):
                d.verify(SimpleNamespace(selection=str(selection), archive=str(moved), descriptor=str(moved_descriptor)))


class RunControls(unittest.TestCase):
    def setUp(self):
        source = b'source'; decision = b'decision'; ref = b'reference'
        self.files = {'source/A.lean': source, 'source/decisions/modern-conformance.json': decision, 'evidence/regressions/r.json': b'positive', 'evidence/deployments/d.json': b'positive', 'evidence/originals/ref': ref}
        self.run = {'revision': 'a' * 40, 'producers': {'worker': {'sha256': 'b' * 64, 'arch': 'arm64'}}, 'positiveCases': ['regressions/r.json', 'deployments/d.json'], 'sources': {'A.lean': d.digest(source)}, 'reference': {'originals/ref': d.digest(ref)}, 'decisionSha256': d.digest(decision)}
        self.spec = {'revision': 'a' * 40, 'scopes': {'run': {}, 'regressions': {'required': ['r.json']}, 'deployments': {'required': ['d.json']}}, 'excluded_binaries': [{'identity': {'sha256': 'b' * 64}, 'architecture': 'arm64'}]}

    def check(self):
        self.files['evidence/run/identity.json'] = d.encoding(self.run)
        d.check_families(self.spec, self.files)

    def test_baseline(self): self.check()

    def test_missing_positive(self):
        del self.files['evidence/deployments/d.json']
        with self.assertRaises(ValueError): self.check()

    def test_stale_source(self):
        self.files['source/A.lean'] = b'changed'
        with self.assertRaises(ValueError): self.check()

    def test_foreign_producer(self):
        self.run['producers']['worker']['sha256'] = 'c' * 64
        with self.assertRaises(ValueError): self.check()

    def test_stale_reference(self):
        self.files['evidence/originals/ref'] = b'changed'
        with self.assertRaises(ValueError): self.check()

    def test_foreign_decision(self):
        self.run['decisionSha256'] = 'c' * 64
        with self.assertRaises(ValueError): self.check()

    def test_foreign_revision(self):
        self.run['revision'] = 'c' * 40
        with self.assertRaises(ValueError): self.check()


if __name__ == '__main__':
    unittest.main()
