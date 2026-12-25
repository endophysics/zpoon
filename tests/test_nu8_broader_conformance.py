"""One-change regressions for signed siblings and the controlled reduction domain."""
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import nu8_generated_branches as branches
import nu8_generated_campaign as campaign
import nu8_generated_evidence as evidence
import nu8_generated_reduction as reduction
from review_transport import digest, load


class ReductionDomain(unittest.TestCase):
    def test_smaller_payment_must_reach_same_binding_on_the_same_ancestry(self):
        witness = dict(size=[5, 11, 90000], prerequisite={'h602':'installed'}, site=[603,1,'orchard','binding',None,3],
                       reached=['planned','collected'], referenceStage='committed', key='owned', published=False,
                       parent='h602', negative='original', message='message', signature='binding', continuation='full')
        initial = dict(identity={'producer':'same'}, origin='configured_checkpoint_origin', profile='expired',
                       artificial=True, obligation='shielded', predicate=reduction.TARGETS['shielded'],
                       classification='semantic', observations={'adjudication':{'affected':'serial native advance'}},
                       witness=witness)
        repair = dict(witness, size=[5,11,89982], negative='mined', message='new', signature='signed', continuation='small')
        def decision(current):
            return reduction.disposition(initial, initial, current, False)[0]
        current = dict(initial, witness=repair)
        self.assertEqual(decision(current), 'accepted')
        self.assertEqual(decision(dict(current, origin='validated_supplied_state')), 'blocked')
        self.assertEqual(decision(dict(current, classification='operational')), 'blocked')
        self.assertEqual(decision(None), 'rejected')
        for field, altered in [('reached',['planned']), ('prerequisite',{}), ('published',True), ('parent','competitor'),
                               ('continuation','full'), ('signature','binding'), ('message','message')]:
            with self.subTest(field=field):
                self.assertEqual(decision(dict(current, witness={**repair,field:altered})), 'rejected')


INPUTS = Path(os.environ.get('NU8_TRANSITION_INPUTS', 'missing-transition-inputs'))
PRODUCTS = Path(os.environ.get('NU8_BRANCH_PRODUCTS', 'missing-broader-products'))


@unittest.skipUnless((PRODUCTS/'generation.json').is_file(), 'requires genuine generated branch products')
class ReissuedProducts(unittest.TestCase):
    def test_missing_original_or_factory_source(self):
        for name in ('mined/h603-small.json', 'generation.json'):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)/'products'
                shutil.copytree(PRODUCTS, root)
                (root/name).unlink()
                with self.assertRaises((ValueError, FileNotFoundError)):
                    branches.consume(INPUTS, root)

    def test_missing_proof_even_after_reissuing_outer_hashes(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'products'
            shutil.copytree(PRODUCTS, root)
            name = 'notes/shielded.json'
            record = load(root/name)
            sapling = next(r for r in record['exchanges'] if r['request'].get('fixture') == 'sapling-historical')
            del sapling['response']['auth']
            (root/name).write_text(json.dumps(record))
            generation = load(root/'generation.json')
            generation['witnesses'][name] = digest(root/name)
            (root/'generation.json').write_text(json.dumps(generation))
            with self.assertRaisesRegex(ValueError, 'wrong sapling fixture response'):
                branches.consume(INPUTS, root)

    def test_reissued_signing_receipt_cannot_borrow_the_prior_payment(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'products'
            shutil.copytree(PRODUCTS, root)
            filename = 'notes/shielded.json'
            proof = load(root/filename)
            first, second = [r for r in proof['exchanges'] if r['request'].get('fixture') == 'orchard-historical'
                             and r['request']['messages']]
            self.assertNotEqual(first['request']['messages'], second['request']['messages'])
            second['response'] = deepcopy(first['response'])
            (root/filename).write_text(json.dumps(proof))
            generation = load(root/'generation.json')
            generation['witnesses'][filename] = digest(root/filename)
            (root/'generation.json').write_text(json.dumps(generation))
            with self.assertRaisesRegex(ValueError, 'repair a signing site'):
                branches.consume(INPUTS, root)


ISSUED = Path(os.environ.get('NU8_BRANCH_CHALLENGE', 'missing-shielded-capsule'))


@unittest.skipUnless((ISSUED/'manifest.json').is_file(), 'requires sealed shielded challenge')
class DetachedReader(unittest.TestCase):
    def reissue(self, mutate, reason):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'reissued'
            shutil.copytree(ISSUED, root)
            (root/'manifest.json').unlink()
            mutate(root)
            pin = evidence.seal(root, 'run', 0, challenge='shielded')
            with self.assertRaisesRegex(ValueError, reason):
                campaign.replay(INPUTS, root, pin, None)

    def test_prior_producer_cannot_claim_current_sources(self):
        def mutate(root):
            p = root/'producer.json'
            record = load(p)
            record['base'] = evidence.BASE
            p.write_text(json.dumps(record))
        self.reissue(mutate, 'issuer source or build')

    def test_rebound_receipt_and_manifest_do_not_authorize_an_inconsistent_state(self):
        def mutate(root):
            dest = root/'sessions/original/notes/native'
            published = load(dest/'5.json')
            published['observed']['fdldf'] += 1
            (dest/'5.json').write_bytes(campaign.acceptance.wire(published))
            with (dest/'stdout.jsonl').open('wb') as stream:
                for i in range(6):
                    stream.write((dest/f'{i}.json').read_bytes())
            receipt = load(dest/'result.json')
            receipt['stdout'] = evidence.identity.info(dest/'stdout.jsonl')
            (dest/'result.json').write_text(json.dumps(receipt))
        self.reissue(mutate, 'FDLDF')
