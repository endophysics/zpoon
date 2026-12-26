from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from shielded_witness_reference import check_reference


PROFILE_PATH = Path(__file__).resolve().parents[1] / 'profiles/configured-regtest-nu63.json'
BASE_COMPONENTS = ('headers', 'utxos', 'sproutAnchors', 'sproutNullifiers', 'saplingAnchors',
                   'saplingNullifiers', 'historyPeaks', 'prefix')


def receipt_hash(value):
    return sha256((json.dumps(value, sort_keys=True, indent=2) + '\n').encode()).hexdigest()


class WitnessReferenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        data = PROFILE_PATH.read_bytes()
        cls.profile = json.loads(data)
        cls.digest = sha256(data).hexdigest()

    def inputs(self, *, height=424, era='nu6_3', actors=('candidate', 'canopy-reference')):
        # Synthetic comparison receipts at frozen cuts of the real deployment.
        # These declare component hashes; no raw snapshot files are needed.
        tip = f'{height + 1:064x}'
        profile = deepcopy(self.profile)
        prior = dict(schemaVersion=2, profileId=profile['profileId'], profileSha256=self.digest,
                     sources=deepcopy(profile['sources']),
                     sourceArchives={s['role']: dict(bytes=200, revision=s['revision'], sha256=s['archiveSha256'])
                                     for s in profile['sources']},
                     binaries={role: dict(bytes=500, sha256='9' * 64)
                               for role in ('worker', 'era', 'legacy', 'canopy')})
        provenance = dict(prior=prior, qualification=dict(identities=deepcopy(prior)))
        history = None
        if height >= 8:
            leaves = height - profile['consensus']['activations'][era] + 1
            history = dict(branchId=933566043, leafCount=leaves,
                           nodeCount=2 * leaves - leaves.bit_count(), root='5' * 64)
        state = dict(profileId=profile['profileId'], profileSha256=self.digest, height=height, tip=tip,
                     era=era, chainWork='333', transparentValueBalance=12, deferredValueBalance=0,
                     nsmValueBalance=0, history=history, inactiveComponents=[])
        components = BASE_COMPONENTS
        counts = [min(113, height + 1), 2, 1, 0, 1, 0, history['leafCount'].bit_count() if history else 0, height + 1]
        identity_keys = ['height', 'tip', 'chainWork', 'deferredValueBalance', 'nsmValueBalance']
        for pool, active, leaves, root in (('sprout', True, 0, '6'), ('sapling', True, 0, '7'),
                                          ('orchard', height >= 108, 16, '8'),
                                          ('ironwood', height >= 420, 3 if height >= 424 else 0, '9')):
            if not active:
                state['inactiveComponents'].append(pool)
                continue
            fields = {pool + 'Root': root * 64, pool + 'LeafCount': leaves, pool + 'ValueBalance': leaves * 5}
            state.update(fields)
            state[pool + 'Frontier'] = '00'
            if pool in ('orchard', 'ironwood'):
                components += (pool + 'Anchors', pool + 'Nullifiers')
                counts.extend((1, leaves))
            if pool == 'ironwood':
                identity_keys.extend(fields)
        receipt = dict(identity={k: state[k] for k in identity_keys}, counts=counts,
                       stateSha256=receipt_hash(state), bytes=5000,
                       completionSha256=receipt_hash(dict(schemaVersion=2, outcome='snapshot_end',
                                                          counts=dict(zip(components, counts, strict=True)))),
                       componentSha256=[dict(component=name, sha256=sha256(name.encode() if count else b'').hexdigest())
                                        for name, count in zip(components, counts, strict=True)])
        row = dict(lane='primary', kind='complete_state_equal', label='accepted', comparisonOutcome='identical',
                   height=height, snapshotRetention='fullRawSnapshots', state=state, counts=counts.copy(),
                   snapshots=[dict(source=name, snapshot=deepcopy(receipt)) for name in actors],
                   legacyPresent='legacy-reference' in actors, canopyPresent='canopy-reference' in actors,
                   storedNsmValueBalances={name: None if name in ('era-reference', 'legacy-reference') else 0
                                           for name in actors})
        return row, profile, provenance, height, tip, self.digest

    def refutes(self, path, value, diagnostic, **cut):
        inputs = self.inputs(**cut)
        check_reference(*inputs)
        container = inputs
        for key in path[:-1]:
            container = container[key]
        if value is DELETE:
            del container[path[-1]]
        elif value is DUPLICATE:
            container.append(deepcopy(container[path[-1]]))
        else:
            container[path[-1]] = value
        with self.assertRaisesRegex(ValueError, diagnostic):
            check_reference(*inputs)

    def test_accepts_era_actor_handoffs(self):
        legacy = ('candidate', 'era-reference', 'legacy-reference')
        era_only = ('candidate', 'era-reference')
        overlap = ('candidate', 'era-reference', 'canopy-reference')
        canopy = ('candidate', 'canopy-reference')
        for height, era, actors in ((0, 'sprout', legacy), (5, 'sapling', legacy), (6, 'blossom', era_only),
                                    (105, 'heartwood', era_only), (106, 'canopy', overlap), (107, 'canopy', overlap),
                                    (108, 'nu5', canopy), (419, 'nu6_2', canopy), (420, 'nu6_3', canopy),
                                    (424, 'nu6_3', canopy)):
            with self.subTest(height=height):
                check_reference(*self.inputs(height=height, era=era, actors=actors))

    def test_rejects_actor_inventory_and_pins(self):
        actors = (0, 'snapshots')
        sources = (2, 'prior', 'sources')
        for path, value, diagnostic in (
            (actors + (1, 'source'), 'invented-reference', r'snapshots.*invented-reference'),
            (actors + (1, 'source'), 'era-reference', r'snapshots.*era-reference'),
            (actors + (1, 'source'), 'candidate', r'snapshots.*duplicate.*candidate'),
            (actors + (1,), DELETE, r'snapshots.*missing.*canopy-reference'),
            (actors + (0,), DELETE, r'snapshots.*missing.*candidate'),
            (sources + (2,), DUPLICATE, r'prior\.sources.*duplicate.*canopy'),
            (sources + (2,), DELETE, r'prior\.sources.*missing.*canopy'),
            (sources + (2, 'revision'), '0' * 40, r'prior\.sources\.canopy\.revision'),
            ((1, 'sources', 2, 'revision'), '0' * 40, r'profile\.sources\.canopy\.revision'),
            ((2, 'prior', 'sourceArchives', 'canopy', 'sha256'), '0' * 64, r'prior\.sourceArchives\.canopy\.sha256'),
            ((2, 'prior', 'binaries', 'canopy'), DELETE, r'prior\.binaries\.canopy'),
            ((0, 'canopyPresent'), 1, r'canopyPresent'),
        ):
            with self.subTest(path=path, value=value):
                self.refutes(path, value, diagnostic)
        self.refutes(actors + (2,), DELETE, r'snapshots.*missing.*legacy-reference', height=5, era='sapling',
                     actors=('candidate', 'era-reference', 'legacy-reference'))
        self.refutes(actors + (1,), DELETE, r'snapshots.*missing.*era-reference', height=106, era='canopy',
                     actors=('candidate', 'era-reference', 'canopy-reference'))
        inputs = self.inputs()
        inputs[0]['snapshots'].reverse()
        with self.assertRaisesRegex(ValueError, r'snapshots.*actor order'):
            check_reference(*inputs)

    def test_rejects_component_inventory_and_hashes(self):
        components = (0, 'snapshots', 1, 'snapshot', 'componentSha256')
        for path, value, diagnostic in (
            (components + (10, 'sha256'), '0' * 64, r'canopy-reference.*componentSha256.*ironwoodAnchors'),
            (components + (10, 'component'), 'ironwoodNullifiers', r'componentSha256.*duplicate.*ironwoodNullifiers'),
            (components + (10, 'component'), 'otherAnchors', r'componentSha256.*otherAnchors'),
            (components + (10,), DELETE, r'componentSha256.*missing.*ironwoodAnchors'),
            (components + (10, 'sha256'), 'A' * 64, r'componentSha256.*ironwoodAnchors'),
        ):
            with self.subTest(path=path, value=value):
                self.refutes(path, value, diagnostic)
        inputs = self.inputs()
        for actor in inputs[0]['snapshots']:
            actor['snapshot']['componentSha256'][3]['sha256'] = '0' * 64
        with self.assertRaisesRegex(ValueError, r'candidate.*sproutNullifiers \(zero entries\)'):
            check_reference(*inputs)

    def test_rejects_identity_and_summary_mismatches(self):
        identity = (0, 'snapshots', 1, 'snapshot', 'identity')
        for path, value, diagnostic in (
            (identity + ('ironwoodLeafCount',), 999, r'canopy-reference.*identity\.ironwoodLeafCount'),
            (identity + ('ironwoodRoot',), '0' * 64, r'identity\.ironwoodRoot'),
            (identity + ('ironwoodValueBalance',), DELETE, r'identity.*ironwoodValueBalance'),
            (identity + ('nsmValueBalance',), False, r'identity\.nsmValueBalance'),
            (identity + ('orchardLeafCount',), 16, r'identity.*orchardLeafCount'),
            ((0, 'state', 'orchardRoot'), '0' * 64, r'stateSha256.*state'),
            ((0, 'state', 'orchardLeafCount'), 17, r'stateSha256.*state'),
            ((0, 'state', 'orchardValueBalance'), 81, r'stateSha256.*state'),
            ((0, 'state', 'ironwoodLeafCount'), True, r'state\.ironwoodLeafCount'),
            ((0, 'state', 'profileId'), 'invented', r'state\.profileId'),
            ((0, 'height'), 424.0, r'reference\.height'),
            ((0, 'storedNsmValueBalances', 'canopy-reference'), None, r'storedNsmValueBalances\.canopy-reference'),
        ):
            with self.subTest(path=path, value=value):
                self.refutes(path, value, diagnostic)
        self.refutes((0, 'state', 'inactiveComponents'), [], r'state\.inactiveComponents', height=419, era='nu6_2')
        self.refutes((0, 'storedNsmValueBalances', 'era-reference'), 0, r'storedNsmValueBalances\.era-reference',
                     height=105, era='heartwood', actors=('candidate', 'era-reference'))

    def test_rejects_count_and_completion_mismatches(self):
        reference = (0, 'snapshots', 1, 'snapshot')
        for path, value, diagnostic in (
            (reference + ('bytes',), 5001, r'canopy-reference.*bytes'),
            (reference + ('counts', 11), 4, r'canopy-reference.*counts.*ironwoodNullifiers'),
            ((0, 'counts', 11), 4, r'counts.*ironwoodNullifiers'),
            ((0, 'counts', 0), 112, r'counts.*headers'),
            ((0, 'counts', 6), 2., r'counts.*historyPeaks'),
            (reference + ('completionSha256',), '0' * 64, r'canopy-reference.*completionSha256'),
        ):
            with self.subTest(path=path, value=value):
                self.refutes(path, value, diagnostic)
        inputs = self.inputs()
        inputs[0]['counts'][11] = 4
        for actor in inputs[0]['snapshots']:
            actor['snapshot']['counts'][11] = 4
        with self.assertRaisesRegex(ValueError, r'completionSha256.*counts'):
            check_reference(*inputs)


DELETE = object()
DUPLICATE = object()


if __name__ == '__main__':
    unittest.main()
