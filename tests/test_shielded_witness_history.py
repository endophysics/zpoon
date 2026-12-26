"""Finite readback controls. The genuine failure transcripts are exercised separately."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import shielded_witness_history as history
from historical_note_tree_reference import EMPTY_ROOT


def node(i):
    return f'{i:064x}'


def pairs(*values):
    return [[v, v] for v in values]


def observation():
    # The middle Orchard prefix is intra-block; the last block repeats a
    # registered root. Ironwood has three distinct historical registrations.
    pools = dict(orchard=dict(active=True, root=node(4), frontier='abcd', leafCount=4, valueBalance=11),
                 ironwood=dict(active=True, root=node(7), frontier='1234', leafCount=3, valueBalance=12))
    maps = dict(orchardAnchors=pairs(node(4), EMPTY_ROOT, node(1)),
                orchardNullifiers=pairs(*(node(i) for i in range(11, 15))),
                ironwoodAnchors=pairs(EMPTY_ROOT, node(5), node(6), node(7)),
                ironwoodNullifiers=pairs(node(15), node(16), node(17)))
    scope = dict(height=425, tip=node(100), profileSha256=node(101))
    counts = {name: len(rows) for name, rows in maps.items()}
    pages = [dict(schemaVersion=2, outcome='snapshot_page', ordinal=0, component=name,
                  entries=[dict(key=k, value=v) for k, v in rows]) for name, rows in maps.items()]
    modern = dict(scope, schemaVersion=2, pools=pools, counts=counts, pages=pages)
    summary = dict(scope, inactiveComponents=[])
    for pool, info in pools.items():
        for field in ('root', 'frontier', 'leafCount', 'valueBalance'):
            summary[pool+field[0].upper()+field[1:]] = info[field]
    core = dict.fromkeys(('headers', 'utxos', 'sproutAnchors', 'sproutNullifiers', 'saplingAnchors',
                          'saplingNullifiers', 'historyPeaks', 'prefix'), 0)
    snapshot = [dict(schemaVersion=2, outcome='snapshot_begin', state=summary, storedNsmValueBalance=0),
                *deepcopy(pages), dict(schemaVersion=2, outcome='snapshot_end', counts=core | counts)]
    return dict(modern=modern, maps=maps, snapshot=snapshot)


def selected():
    def events(start, heights):
        return [dict(height=h, nullifier=history.displayed(node(i))) for i, h in enumerate(heights, start)]

    return history.expected_state(
        dict(height=425, tip=node(100), profileSha256=node(101)), dict(nu5=108, nu6_3=420),
        dict(orchard=events(11, [108, 419, 419, 424]), ironwood=events(15, [420, 421, 424])),
        dict(orchard=11, ironwood=12),
        {p: [history.displayed(EMPTY_ROOT), *(history.displayed(node(i)) for i in ids)]
         for p, ids in [('orchard', [1, 2, 4, 4]), ('ironwood', [5, 6, 7])]},
        dict(orchard='abcd', ironwood='1234'))


class PublishedStateTests(unittest.TestCase):
    def setUp(self):
        self.baseline = selected()
        history.check_published(observation(), self.baseline, 'selected')

    def test_failed_switch_frontier_and_activation(self):
        for pool in history.POOLS:
            for field, change in [('frontier', '000000'), ('active', False), ('root', node(99)),
                                  ('leafCount', 0), ('valueBalance', 0)]:
                with self.subTest(pool=pool, field=field):
                    state = observation()
                    state['modern']['pools'][pool][field] = change
                    with self.assertRaisesRegex(ValueError, 'published state.*' + pool + r'\.' + field):
                        history.check_published(state, self.baseline, 'refused switch')

    def test_historical_anchor_preservation_and_branch_exclusion(self):
        for pool in history.POOLS:
            name = pool + 'Anchors'
            state = observation()
            current = state['modern']['pools'][pool]['root']
            # Extensional, not insertion order. Retain the newest root in every poison.
            state['maps'][name].reverse()
            history.check_published(state, self.baseline, 'retained')
            rows = state['maps'][name]
            for change in (pairs(current), rows + pairs(current), rows + pairs(node(99)),
                           [r for r in rows if r[0] != EMPTY_ROOT] + pairs(node(2))):
                with self.subTest(pool=pool, rows=change):
                    state['maps'][name] = change
                    with self.assertRaisesRegex(ValueError, name):
                        history.check_published(state, self.baseline, 'selected branch')

    def test_nullifier_values_and_snapshot_pages(self):
        for pool in history.POOLS:
            name = pool + 'Nullifiers'
            state = observation()
            state['maps'][name][0][1] = node(99)
            with self.assertRaisesRegex(ValueError, name):
                history.check_published(state, self.baseline, 'refused proof')
            for frames in ('modern', 'snapshot'):
                state = observation()
                pages = state['modern']['pages'] if frames == 'modern' else state['snapshot'][1:-1]
                next(p for p in pages if p['component'] == name)['entries'][0]['value'] = node(99)
                with self.assertRaisesRegex(ValueError, name):
                    history.check_published(state, self.baseline, 'reapplied')

    def test_activation_cut_and_unavailable_state(self):
        def empty(height):
            return history.expected_state(dict(height=height, tip=node(100), profileSha256=node(101)),
                    dict(nu5=108, nu6_3=420), {p: [] for p in history.POOLS}, dict.fromkeys(history.POOLS, 0),
                    {p: [history.displayed(EMPTY_ROOT)] for p in history.POOLS}, dict.fromkeys(history.POOLS, '00'))
        for pool, h in [('orchard', 108), ('ironwood', 420)]:
            self.assertIs(empty(h-1)['pools'][pool]['active'], False)
            self.assertIs(empty(h)['pools'][pool]['active'], True)
        with self.assertRaisesRegex(ValueError, 'unavailable'):
            history.check_published(None, empty(107), 'missing')


if __name__ == '__main__':
    unittest.main()
