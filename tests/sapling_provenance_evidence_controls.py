"""Exercise the correspondence reader on genuine observations, before sealing."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from concrete_blake_sessions import _snapshot, lines
from observations import canonical_hash
from qualification import QualificationError
from review_transport import load
import sapling_provenance_qualification as gate


LOG = 'provenance.stdout.log'
POISON = gate.genuine.POISON
RETRY = 'sapling-tree-h425'
NEXT = 'sapling-tree-h426'
FINAL = 'sapling-tree-h429'


def page(frames, name):
    return next(p for p in frames if p.get('component') == name)


class SnapshotControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.work = Path(temp.name)
        shutil.copyfile(OUTPUT / 'proof.stdout.log', cls.work / 'proof.stdout.log')
        shutil.copytree(OUTPUT / 'history', cls.work / 'history', ignore=shutil.ignore_patterns(LOG))
        cls.original = OUTPUT / 'history' / LOG
        cls.rows = {r['request']['id']: r for r in lines(cls.original) if 'fullBefore' in r}

    def reject_observation(self, changes, reason):
        # Only the disposable actor transcript changes. Recompute directly,
        # without consulting a manifest, command identity or prior report.
        changed = set()
        with self.original.open('rb') as src, (self.work / 'history' / LOG).open('wb') as dst:
            for line in src:
                if b'"fullBefore"' in line:
                    row = json.loads(line)
                    name = row['request']['id']
                    if name in changes:
                        changes[name](row)
                        changed.add(name)
                        line = (json.dumps(row, separators=(',', ':')) + '\n').encode()
                dst.write(line)
        self.assertEqual(changed, changes.keys())
        with self.assertRaisesRegex(QualificationError, reason):
            gate._observe(ROOT, self.work)

    def test_original_observations(self):
        result = gate._observe(ROOT, OUTPUT)
        gate.equal(result, load(OUTPUT / 'observations.json')['observations'], 'healthy recomputation')
        self.assertEqual([r['attempt'] for r in result['replays'] if r['height'] in (425, 426)],
                         [POISON, RETRY, NEXT])
        cut = result['mutations']['candidate-prefix-cut']['selected']
        parent = result['model']['spends'][:-1]
        self.assertEqual((cut['transaction'], cut['spend']), (2, 1))
        self.assertEqual(cut['insertionCut'], sorted([s['nullifier'] for s in parent] + [f'{1:064x}', f'{2:064x}']))
        self.assertEqual(cut['anchorOrigins'], [r['height'] for r in result['model']['registrations'][:-1]
                                                if r['root'] == cut['anchor']])

    def test_compact_correspondence(self):
        for field in ('before', 'installed'):
            label = 'full' + field.capitalize()
            row = self.rows[FINAL]
            self.assertEqual(_snapshot(row, field), canonical_hash(row[label]))
            for key, value in (('saplingRoot', '00' * 32), ('saplingLeafCount', 0), ('saplingValueBalance', -1),
                               ('saplingFrontier', '00'), ('saplingLeafCount', float(row[field]['saplingTree']['leafCount']))):
                bad = deepcopy(row)
                bad[label]['snapshot'][0]['state'][key] = value
                with self.subTest(field=field, key=key, value=value), self.assertRaisesRegex(QualificationError, label + '.' + key):
                    _snapshot(bad, field)
            for key in ('saplingAnchors', 'saplingNullifiers'):
                for fault in ('duplicate', 'reordered', 'foreign', 'extra', 'wrong-value'):
                    bad = deepcopy(row)
                    frames = bad[label]['snapshot']
                    keys = page(frames, key)['entries']
                    if fault == 'duplicate':
                        keys[1] = keys[0]
                    elif fault == 'reordered':
                        keys.reverse()
                    elif fault == 'foreign':
                        keys[0] = '00' * 32
                    elif fault == 'extra':
                        keys.append('ff' * 32)
                        frames[-1]['counts'][key] += 1
                    else:
                        bad[field][key][0][1] = '00' * 32
                    with self.subTest(field=field, key=key, fault=fault), self.assertRaisesRegex(QualificationError, label + '.' + key):
                        _snapshot(bad, field)
            # Paired BLAKE rows lack compact maps. The expected keys must come
            # from that session's accepted prefix, not its own snapshot pages.
            paired = deepcopy(row)
            expected = {k: {p[0] for p in paired[field].pop(k)} for k in ('saplingAnchors', 'saplingNullifiers')}
            self.assertEqual(_snapshot(paired, field, paired_keys=expected), canonical_hash(row[label]))
            with self.assertRaisesRegex(QualificationError, 'compact cardinality'):
                _snapshot(paired, field)
            expected['saplingAnchors'].remove(row[field]['saplingTree']['root'])
            with self.assertRaisesRegex(QualificationError, 'saplingAnchors'):
                _snapshot(paired, field, paired_keys=expected)

    def test_page_protocol(self):
        def swap(frames):
            a = frames.index(page(frames, 'saplingAnchors'))
            frames[a], frames[a + 1] = frames[a + 1], frames[a]

        for reason, change in (
                ('envelope', lambda f: f[0].update(schemaVersion=2.0)),
                ('envelope', lambda f: f[-1].update(extra=1)),
                ('metadata fields', lambda f: f[0]['state'].update(saplingAnchors=[])),
                ('non-page', lambda f: f[1].update(outcome='snapshot_begin')),
                ('non-page', lambda f: f[1].update(extra=0)),
                ('non-page', lambda f: f[1].update(schemaVersion=1)),
                ('page order', lambda f: f[1].update(ordinal=False)),
                ('page order', lambda f: f.insert(1, f[1])),
                ('page order', lambda f: f[1].update(component='foreign')),
                ('page order', lambda f: page(f, 'saplingAnchors').update(ordinal=1)),
                ('component order', swap),
                ('missing or surplus', lambda f: page(f, 'saplingNullifiers')['entries'].pop()),
                ('snapshot count', lambda f: f.remove(page(f, 'saplingAnchors'))),
                ('component inventory', lambda f: f[-1]['counts'].pop('saplingNullifiers')),
                ('component inventory', lambda f: f[-1]['counts'].update(unknown=0)),
                ('untyped component count', lambda f: f[-1]['counts'].update(saplingNullifiers=-1)),
                ('untyped component count', lambda f: f[-1]['counts'].update(saplingAnchors=True))):
            bad = deepcopy(self.rows[FINAL])
            change(bad['fullInstalled']['snapshot'])
            with self.subTest(reason=reason, change=change), self.assertRaisesRegex(QualificationError, reason):
                _snapshot(bad, 'installed')

    def test_empty_and_carry(self):
        row = deepcopy(self.rows['sapling-tree-h1'])
        frames = row['fullBefore']['snapshot']
        self.assertEqual(_snapshot(row, 'before'), canonical_hash(row['fullBefore']))
        counts = frames[-1]['counts']
        counts.pop('saplingNullifiers')
        with self.assertRaisesRegex(QualificationError, 'component inventory'):
            _snapshot(row, 'before')
        counts['saplingNullifiers'] = 0
        anchor_page = page(frames, 'saplingAnchors')
        index = frames.index(anchor_page) + 1
        frames.insert(index, dict(anchor_page, component='saplingNullifiers', entries=[]))
        with self.assertRaisesRegex(QualificationError, 'page order or entries'):
            _snapshot(row, 'before')
        # Synthetic framing boundary only: exact 256 + 1 and two invalid
        # repartitions with the same keys, order and total count.
        keys = [f'{i:064x}' for i in range(257)]
        row['before']['saplingNullifiers'] = [[k, k] for k in keys]
        counts['saplingNullifiers'] = len(keys)
        frames[index]['entries'] = keys[:256]
        frames.insert(index + 1, dict(frames[index], ordinal=1, entries=keys[256:]))
        self.assertEqual(_snapshot(row, 'before'), canonical_hash(row['fullBefore']))
        for size in (255, 257):
            frames[index]['entries'], frames[index + 1]['entries'] = keys[:size], keys[size:]
            with self.assertRaisesRegex(QualificationError, 'missing or surplus'):
                _snapshot(row, 'before')

    def test_failed_publication(self):
        # A coupled change evades both equality across the failure and the
        # retry link. It must still be rejected against the compact cut.
        def forge(full):
            page(full['snapshot'], 'saplingAnchors')['entries'][0] = '00' * 32

        def poison(row):
            forge(row['fullBefore'])
            forge(row['fullInstalled'])

        self.reject_observation({POISON: poison, RETRY: lambda r: forge(r['fullBefore'])}, 'fullBefore.saplingAnchors')
        bad = deepcopy(self.rows[POISON])
        bad['fullInstalled']['snapshot'][0]['state']['chainWork'] = '0'
        with self.assertRaisesRegex(QualificationError, 'complete failed publication'):
            gate._actor_step(bad, 425, True)

    def test_retry_and_successor(self):
        def forge(full):
            full['snapshot'][0]['state']['saplingRoot'] = '00' * 32
        self.reject_observation({RETRY: lambda r: forge(r['fullInstalled']), NEXT: lambda r: forge(r['fullBefore'])},
                                'fullInstalled.saplingRoot')
        self.reject_observation({NEXT: lambda r: r['fullBefore']['snapshot'][0]['state'].update(saplingLeafCount=0)},
                                'fullBefore.saplingLeafCount')

    def test_installed_inventory(self):
        def omit(row):
            frames = row['fullInstalled']['snapshot']
            frames.remove(page(frames, 'saplingNullifiers'))
            frames[-1]['counts']['saplingNullifiers'] = 0
        self.reject_observation({FINAL: omit}, 'fullInstalled.saplingNullifiers: compact cardinality')

    def test_parent_balance(self):
        self.reject_observation({'sapling-tree-h4': lambda r: r['fullBefore']['snapshot'][0]['state'].update(
            saplingValueBalance=False)}, 'fullBefore.saplingValueBalance')


if __name__ == '__main__':
    OUTPUT = Path(sys.argv.pop(1)).resolve(strict=True)
    unittest.main()
