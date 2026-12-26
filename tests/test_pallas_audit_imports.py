import unittest

from tools.pallas.inventory import _check_direct_imports


class PallasAuditImports(unittest.TestCase):
    def test_mathlib_dependency_is_required_at_each_import_site(self):
        curve = 'CompElliptic.CoordinateSystem'
        group = 'Mathlib.Algebra.Group.Basic'
        deps = {curve: {group, 'CompElliptic.ScalarMul'}}
        observed = {curve, *deps[curve], 'Mathlib.Algebra.Group.Defs'}
        other = 'Mathlib.Algebra.Group.InjSurj'
        routes = {'primitives': observed | {other}, 'worker': observed}
        _check_direct_imports('audit', routes, deps)

        # Keep the number of Mathlib entries and the whole union unchanged.
        routes['worker'] = (observed - {group}) | {other}
        with self.assertRaisesRegex(ValueError, r'audit/worker: .*Mathlib\.Algebra\.Group\.Basic'):
            _check_direct_imports('audit', routes, deps)
