import copy
import hashlib
import json
import os
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'tools'))
import nu8_deployment_driver as driver
import nu8_deployment_reference as reference
import nu8_suffix as suffix
import v7_transparent_cases as transparent


def response(height, reserve, deferred, fdldf, status, generation, issued, reason=''):
    return {'status': status, 'reason': reason, 'height': height, 'session': 7,
            'generation': generation, 'issued': issued, 'observed': {'nu8Activation': 500,
            'fdldf': fdldf, 'historical': {'snapshot': [{'state': {
                'nsmValueBalance': reserve, 'deferredValueBalance': deferred}}]}}}


def fixture():
    consensus = {'activations': {'blossom': 6, 'nu7': 480, 'nu8': 500},
                 'nu7': {'nsmReissuanceHeight': 500},
                 'subsidy': {'slowStartInterval': 0, 'maxSubsidy': 1_250_000_000,
                             'postBlossomHalvingInterval': 288, 'fundingStreams': [
                                 {'id': 3, 'startHeight': 296, 'endHeight': 501, 'numerator': 12, 'denominator': 100},
                                 {'id': 2, 'startHeight': 296, 'endHeight': 501, 'numerator': 8, 'denominator': 100}]}}
    profile = {'consensus': consensus}
    before = response(499, 20_001, 42, 0, 'initialized', 0, [])
    deferred = response(499, 20_001, 42, 0, 'timeDeferred', 1, [], 'local-future')
    plan = reference.rewards(consensus, 500, 20_001)
    amounts = dict(plan['deposits'])
    after = response(500, plan['reserve'], 42 + amounts[0], amounts[1], 'ok', 2, [1])
    tx = suffix.v7_coinbase(0x42e13092, 500, plan['subsidy'], plan['deposits'],
                            [transparent.legacy(plan['claim'], b'\x51')])
    raw = bytes(1487) + b'\x01' + tx
    digest = hashlib.sha256(raw).hexdigest()
    steps = [{'kind': 'deferred', 'pair': 'one', 'sha256': digest, 'receivedAt': 1},
             {'kind': 'eligible', 'pair': 'one', 'sha256': digest, 'receivedAt': 2}]
    def request(time):
        return {'op': 'switch', 'session': 7, 'generation': time - 1, 'detach': [],
                'blocks': [{'sourceHex': raw.hex(), 'receivedAt': time}]}
    records = [{'request': request(1), 'response': deferred}, {'request': request(2), 'response': after}]
    return profile, steps, before, records


class DriverControls(unittest.TestCase):
    def test_deferred_recheck_binds_bytes_and_state(self):
        profile, steps, before, records = fixture()
        driver.check(profile, steps, before, records)
        changed = copy.deepcopy(records)
        changed[0]['response']['observed']['fdldf'] = 1
        with self.assertRaises(ValueError):
            driver.check(profile, steps, before, changed)
        changed = copy.deepcopy(records)
        changed[1]['request']['blocks'][0]['sourceHex'] = b'other'.hex()
        with self.assertRaises(ValueError):
            driver.check(profile, steps, before, changed)
        changed = copy.deepcopy(records)
        changed[1]['response']['observed']['fdldf'] -= 1
        with self.assertRaises(ValueError):
            driver.check(profile, steps, before, changed)

    def test_recheck_cannot_reuse_retired_job(self):
        profile, steps, before, records = fixture()
        records[0]['response']['generation'] = records[1]['request']['generation'] = 0
        records[1]['response'].update(generation=1, issued=[0])
        with self.assertRaisesRegex(ValueError, 'reused'):
            driver.check(profile, steps, before, records)

    def test_unmatched_deferral_is_not_a_pass(self):
        profile, steps, before, records = fixture()
        with self.assertRaises(ValueError):
            driver.check(profile, steps[:1], before, records[:1])


class ReviewedTranscriptControls(unittest.TestCase):
    def test_complete_state_controls_for_each_accepted_step(self):
        path = os.environ.get('NU8_REVIEWED_DEPLOYMENTS')
        if not path:
            self.skipTest('set NU8_REVIEWED_DEPLOYMENTS to the reviewed deployments directory')
        root = pathlib.Path(path)
        transcript = json.loads((root / 'a642/transcript.json').read_bytes())
        steps = json.loads((root / 'a642-final-cases.json').read_bytes())['steps']
        labels = driver.controls((root / 'a642-compatible.json').read_bytes(), steps,
                                 transcript['initial'], transcript['records'])
        accepted = [i for i, record in enumerate(transcript['records']) if record['response']['status'] == 'ok']
        for i in accepted:
            for label in ('empty-inventory', 'transparent-balance', 'sapling-balance', 'sapling-root',
                          'mmr-root', 'missing-headers', 'child-profile', 'activation', 'missing-maps',
                          'duplicate-inventory', 'reordered-inventory', 'wrong-type', 'redundant-reserve'):
                self.assertIn(f'{i}:{label}', labels)

    def test_reviewed_h643_faults_reach_semantic_comparisons(self):
        path = os.environ.get('NU8_REVIEWED_DEPLOYMENTS')
        if not path:
            self.skipTest('set NU8_REVIEWED_DEPLOYMENTS to the reviewed deployments directory')
        root = pathlib.Path(path)
        transcript = json.loads((root / 'a642/transcript.json').read_bytes())
        steps = json.loads((root / 'a642-final-cases.json').read_bytes())['steps']
        profile = (root / 'a642-compatible.json').read_bytes()
        original = transcript['records']
        self.assertEqual(original[-1]['response']['height'], 643)
        driver.check_trace(profile, steps, transcript['initial'], original)
        for field, failure in (
                ('entries', 'legacy inventory'),
                ('transparentValueBalance', 'complete installed state'),
                ('saplingValueBalance', 'complete installed state'),
                ('saplingRoot', 'complete installed state'),
                ('history', 'complete installed state'),
                ('headers', 'invalid snapshot page size'),
                ('profileId', 'immutable deployment context'),
                ('nu8Activation', 'immutable deployment context'),
                ('maps', 'historical map schema'),
                ('nsmValueBalance', 'reserve differs from independent integer oracle')):
            with self.subTest(field=field):
                records = [*original[:-1], copy.deepcopy(original[-1])]
                observed = records[-1]['response']['observed']
                history = observed['historical']
                snapshot = history['snapshot']
                state = snapshot[0]['state']
                if field == 'entries':
                    observed['entries'] = []
                elif field == 'headers':
                    next(page for page in snapshot if page.get('component') == field)['entries'] = []
                elif field == 'nu8Activation':
                    observed[field] = 600
                elif field == 'maps':
                    history[field] = {}
                elif field == 'profileId':
                    state[field] = 'foreign-child'
                elif field == 'history':
                    state[field]['root'] = '00' * 32
                elif field == 'saplingRoot':
                    state[field] = '00' * 32
                else:
                    state[field] += 1
                with self.assertRaisesRegex(ValueError, '^' + failure + '$'):
                    driver.check_trace(profile, steps, transcript['initial'], records)

    def test_reviewed_producer_identity_is_distinct_from_current_reader(self):
        self.assertNotEqual(driver.REVIEWED_SOURCES['tools/nu8_deployment_driver.py'],
                            driver.sha(pathlib.Path(driver.__file__).read_bytes()))


if __name__ == '__main__':
    unittest.main()
