"""Focused regressions for streamed acceptance-state comparisons."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import nu8_acceptance_projection as projection
from nu8_reports import SpoolArray, iter_wire, logical_file


def page(component, ordinal, entries):
    return dict(schemaVersion=2, outcome='snapshot_page', component=component, ordinal=ordinal, entries=entries)


def modern_component():
    roots = [f'{n:064x}' for n in range(258)]
    maps = dict.fromkeys(projection.MODERN_MAPS, [])
    maps['orchardAnchors'] = [[root, root] for root in roots]
    envelope = dict(height=600, tip=roots[1], profileSha256=roots[2])
    state = dict(envelope, inactiveComponents=[])
    pools = {}
    for pool in ('orchard', 'ironwood'):
        pools[pool] = dict(active=True, root=roots[0], frontier='00', leafCount=0, valueBalance=0)
        state.update((pool + key[0].upper() + key[1:], value) for key, value in pools[pool].items() if key != 'active')
    pages = [page('orchardAnchors', ordinal, [dict(key=root, value=root) for root in roots[start:start+256]])
             for ordinal, start in enumerate(range(0, len(roots), 256))]
    counts = {key: len(rows) for key, rows in maps.items()}
    snapshot = [dict(schemaVersion=2, outcome='snapshot_begin', state=state), *pages,
                dict(schemaVersion=2, outcome='snapshot_end', counts=dict(counts, headers=0, historyPeaks=0))]
    modern = dict(envelope, schemaVersion=2, counts=counts, pages=pages, pools=pools)
    return dict(snapshot=snapshot, modern=modern, maps=maps)


class ProjectionTests(unittest.TestCase):
    def test_spooled_page_boundary_and_late_omission(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / 'report.json'
            with path.open('wb') as stream:
                for piece in iter_wire(modern_component()):
                    stream.write(piece)
            observed = logical_file(path)
            self.assertIsInstance(observed['maps']['orchardAnchors'], SpoolArray)
            self.assertIsInstance(observed['modern']['pages'][0]['entries'], SpoolArray)
            projection._snapshot_consistency(observed)
            late_omission = projection._patch(observed, ('modern', 'pages', -1, 'entries', -1), projection.MISSING)
            with self.assertRaisesRegex(ValueError, 'modern orchardAnchors: omitted entry'):
                projection._snapshot_consistency(late_omission)
            repeated_ordinal = projection._patch(observed, ('snapshot', 2, 'ordinal'), 0)
            with self.assertRaisesRegex(ValueError, 'snapshot page ordinal'):
                projection._snapshot_consistency(repeated_ordinal)
            projection._snapshot_consistency(observed)

    def test_unordered_inventory_does_not_hide_duplicates_or_changed_values(self):
        def coin(i, value):
            return {'hash': f'{i:064x}', 'index': 0, 'payload': {'kind': 'legacy', 'value': value}}

        expected = [coin(1, 200), coin(2, 300)]
        projection._check_inventory('typed inventory', list(reversed(expected)), expected)
        for bad in ([expected[0], expected[0]], [expected[0], coin(2, 301)]):
            with self.assertRaisesRegex(ValueError, 'typed inventory'):
                projection._check_inventory('typed inventory', bad, expected)

    def test_nullifier_update_cannot_reuse_old_or_new_key(self):
        first = '01' * 32
        second = '02' * 32
        parent = [[first, first]]
        child = [[second, second], *parent]
        projection._check_map('nullifiers', child, parent, updates=[(second, second)], fresh=True)
        for updates in ([(first, first), (second, second)], [(second, second)] * 2):
            with self.assertRaisesRegex(ValueError, 'nullifiers: duplicate added map key'):
                projection._check_map('nullifiers', child, parent, updates=updates, fresh=True)


if __name__ == '__main__':
    unittest.main()
