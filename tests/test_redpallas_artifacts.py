from pathlib import Path
import sys
import unittest

TOOLS = Path(__file__).resolve().parents[1] / 'tools'
sys.path[:0] = [str(TOOLS), str(TOOLS / 'redpallas')]
import client_artifacts

BASE = '12' * 32
OTHER = 'ab' * 32


def binding(module='Init', artifact='Init.olean', owner='toolchain', *,
            importer='RedPallasClient', phase='ordinary', digest=BASE, regions=()):
    return {
        'importer': importer, 'module': module, 'phase': phase, 'implicit': module == 'Init',
        'exported': True, 'import_all': False,
        'artifact': artifact, 'artifact_root': owner, 'artifact_sha256': digest,
        'available_regions': [{'path': name, 'sha256': sha} for name, sha in regions],
    }


class ClientArtifactTests(unittest.TestCase):
    def test_coherent_conditional_groups_across_phases_and_importers(self):
        init_regions = (('Init.olean.server', BASE), ('Init.olean.private', OTHER))
        self.assertEqual(client_artifacts.check([
            binding(regions=init_regions),
            binding(phase='meta', regions=init_regions[::-1]),
            binding(importer='Zcash.Types', regions=init_regions),
            binding('Zcash.Types', 'Types.olean', 'package', regions=(('Types.ir', OTHER),)),
            binding('Mathlib.Types', 'Types.olean', 'mathlib', digest=OTHER),
            binding('CompElliptic.Curve', 'Curve.olean', 'package',
                    regions=(('Curve.ir', BASE), ('Curve.ir.sig', OTHER))),
        ]), 4)

    def test_owner_must_match_namespace(self):
        for row in (binding(owner='foreign-runtime'), binding(owner=['toolchain']),
                    binding('CompElliptic.Curve', 'Curve.olean', 'toolchain'),
                    binding('Mathlib.Types', 'Types.olean', 'package')):
            with self.subTest(row=row), self.assertRaisesRegex(ValueError, '^client artifact owner$'):
                client_artifacts.check([row])

    def test_artifact_must_be_the_module_olean_basename(self):
        for value in ('Lean/Init.olean', 'Other.olean', 'Init.olean.private', None):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, '^client artifact name$'):
                client_artifacts.check([binding(artifact=value)])

    def test_artifact_digest_must_be_lowercase_sha256(self):
        for value in (0, BASE[:-1], BASE + '\n', OTHER.upper(), 'g' * 64):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, '^client artifact digest$'):
                client_artifacts.check([binding(digest=value)])

    def test_region_inventory_requires_exact_compatible_unique_records(self):
        valid = {'path': 'Init.olean.private', 'sha256': BASE}
        for regions in (None, {}, (), [None], [{'path': 'Init.ir'}], [dict(valid, extra=True)],
                        [dict(valid, path=['Init.ir'])], [dict(valid, path='Init.olean')],
                        [dict(valid, path='Other.ir')], [dict(valid, path='Lean/Init.ir')],
                        [dict(valid, sha256=True)], [dict(valid, sha256=OTHER.upper())],
                        [valid, valid], [valid, dict(valid, sha256=OTHER)]):
            with self.subTest(regions=regions), self.assertRaisesRegex(ValueError, '^client artifact regions$'):
                client_artifacts.check([binding() | {'available_regions': regions}])

    def test_repeated_module_cannot_change_olean_identity(self):
        with self.assertRaisesRegex(ValueError, '^client artifact identity$'):
            client_artifacts.check([binding(), binding(importer='Zcash.Types', phase='meta', digest=OTHER)])

    def test_repeated_module_cannot_change_region_availability_or_identity(self):
        private = ('Init.olean.private', BASE)
        for regions in ((), (('Init.olean.private', OTHER),), (private, ('Init.olean.server', OTHER))):
            with self.subTest(regions=regions), self.assertRaisesRegex(ValueError, '^client region inventory$'):
                client_artifacts.check([binding(regions=(private,)), binding(phase='meta', regions=regions)])


if __name__ == '__main__':
    unittest.main()
