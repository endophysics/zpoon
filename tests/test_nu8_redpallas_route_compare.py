"""Controls for the route evidence reader, not evidence of native correctness."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools' / 'redpallas'))
from nu8_route_compare import Discrepancy, compare_attempt, fully_shielded, header
from nu8_route_proxy import intervene


def fixture(orchard=(True, True, True, True)):
    raw = bytes(1488) + bytes.fromhex('07000080') + b'\x00' + b'\x19' * 64 + b'\x00' + b'\x19' * 64 + b'\x00' + b'\x31' * 64
    trace = {'generation': 8, 'parent': '00' * 32, 'receivedAt': 11,
             'scope': {'block': header(raw), 'generation': 8},
             'stages': ['admitted', 'prepared', 'planned', 'collected', 'authorized', 'built', 'constructed'],
             'status': 'ok', 'shielded': [], 'redpallas': []}
    packets = []
    for j, (pool, typ, verdicts) in enumerate((('orchard', '3', orchard), ('ironwood', '4', (True,) * 4))):
        scope = {'ordinal': '2', 'job': '8', 'source': ['1488', str(len(raw))], 'key': [typ, '0'],
                 'records': [[[str(1492 + 65*i), str(1493 + 65*i)], [str(1493 + 65*i), str(1557 + 65*i)]] for i in range(3)]}
        sites = [{'key': f'{10*j+i+1:02x}' * 32, 'message': f'{i+10:02x}' * 32,
                  'signature': ('19' if i < 2 else '31') * 64} for i in range(3)]
        acts = [{'rk': s['key'], 'auth': {k: s[k] for k in ('message', 'signature')}} for s in sites]
        q = {'pool': pool, 'scope': scope, 'bundle': {'proof': '1234', 'actions': acts[:2], 'binding': acts[2]['auth']}}
        calls = [{'role': 'aggregateProof', 'index': None, 'args': {'kind': 'proof', 'proof': '1234'}, 'accepted': verdicts[0]}]
        for i, (s, verdict) in enumerate(zip(sites, verdicts[1:])):
            role, index = ('binding', None) if i == 2 else ('actionSignature', i)
            calls.append({'role': role, 'index': index, 'args': {'kind': 'signature', **s}, 'accepted': verdict})
            trace['redpallas'].append(dict(s, job=j, transaction=2, pool=pool, version=7, variant=0,
                                          role=role, index=index, accepted=verdict, native=verdict))
        response = {'request': q, 'calls': calls, 'derived': sites[-1]['key']}
        trace['shielded'].append({'request': q, 'response': response})
        packets.append({'request': q, 'original': response, 'delivered': response, 'fault': None})
    return raw, trace, packets


def rejected(trace, status, reason, calls):
    trace.update(status=status, reason=reason, redpallas=trace['redpallas'][:calls], stages=['admitted', 'prepared', 'planned'])


def check(raw, trace, packets, **kwargs):
    return compare_attempt(trace, raw, 11, 8, packets, enabled=True, **kwargs)


class RouteComparator(unittest.TestCase):
    def test_equal_payloads_require_each_original_site_and_binding(self):
        raw, trace, packets = fixture()
        report = check(raw, trace, packets)
        self.assertEqual([(r['pool'], r['index']) for r in report['redpallas']],
                         [('orchard', 0), ('orchard', 1), ('orchard', None),
                          ('ironwood', 0), ('ironwood', 1), ('ironwood', None)])
        for mutation in ('omit', 'same-count-replay', 'labels', 'index', 'message', 'binding', 'bool'):
            with self.subTest(mutation=mutation):
                broken = deepcopy(trace)
                rows = broken['redpallas']
                if mutation == 'omit':
                    rows.pop(1)
                elif mutation == 'same-count-replay':
                    rows[1] = rows[0].copy()
                elif mutation == 'labels':
                    rows[3] = dict(rows[0], job=1, pool='ironwood')
                elif mutation == 'index':
                    rows[1]['index'] = 0
                elif mutation == 'message':
                    rows[1]['message'] = rows[0]['message']
                elif mutation == 'binding':
                    rows[2] = dict(rows[2], key=rows[0]['key'])
                else:
                    rows[0]['accepted'] = 1
                with self.assertRaises(Discrepancy):
                    check(raw, broken, packets)

    def test_each_bit_corruption_requires_its_original_decision(self):
        for fault, native, index in [('true-to-false', True, 0), ('false-to-true', False, 1)]:
            with self.subTest(fault=fault):
                raw, trace, packets = fixture((True, True, native, True))
                a = packets[0]
                mode = {'fault': fault, 'transaction': 2, 'index': index}
                _, changed = intervene(mode, a['request'], a['original'])
                a.update(delivered=changed, fault=fault)
                trace['shielded'][0]['response'] = changed
                rejected(trace, 'provider', 'RedPallas disagreement', index + 1)
                trace['redpallas'][-1]['native'] = not native
                self.assertEqual(check(raw, trace, packets, fault=fault, expected='provider')['failure'][0], 'disagreement')
                trace['redpallas'][-1]['accepted'] = not native
                with self.assertRaises(Discrepancy):
                    check(raw, trace, packets, fault=fault, expected='provider')

    def test_aggregate_negative_never_runs_signatures(self):
        raw, trace, packets = fixture((False, True, True, True))
        before = trace['redpallas'][0]
        rejected(trace, 'rejected', 'shielded aggregate proof', 0)
        failed = dict(transaction=2, pool='orchard', role='aggregateProof', index=None)
        self.assertEqual(check(raw, trace, packets, failed_site=failed, expected='rejected')['redpallas'], [])
        trace['redpallas'].append(before)
        with self.assertRaises(Discrepancy):
            check(raw, trace, packets, failed_site=failed, expected='rejected')

    def test_missing_or_surplus_binding_is_not_a_valid_signature_inventory(self):
        for fault in ('missing-binding', 'surplus-call'):
            with self.subTest(fault=fault):
                raw, trace, packets = fixture()
                a = packets[0]
                _, changed = intervene({'fault': fault, 'transaction': 2}, a['request'], a['original'])
                a.update(delivered=changed, fault=fault)
                trace['shielded'][0]['response'] = changed
                invoked = trace['redpallas'][0]
                rejected(trace, 'provider', 'shielded concrete correspondence', 0)
                self.assertEqual(check(raw, trace, packets, fault=fault, expected='provider')['failure'][0], 'association')
                trace['redpallas'].append(invoked)
                with self.assertRaises(Discrepancy):
                    check(raw, trace, packets, fault=fault, expected='provider')

    def test_later_mismatch_cannot_overwrite_canonical_negative(self):
        raw, trace, packets = fixture((True, True, False, True))
        packet = packets[1]
        _, changed = intervene({'fault': 'later-mismatch', 'transaction': 2}, packet['request'], packet['original'])
        packet.update(delivered=changed, fault='later-mismatch')
        trace['shielded'][1]['response'] = changed
        rejected(trace, 'rejected', 'RedPallas signature', 2)
        failed = dict(transaction=2, pool='orchard', role='actionSignature', index=1)
        result = check(raw, trace, packets, fault='later-mismatch', failed_site=failed, expected='rejected')
        self.assertEqual(result['failure'], ('signature', failed))
        self.assertEqual([row['pool'] for row in result['redpallas']], ['orchard', 'orchard'])
        trace['status'] = 'provider'
        with self.assertRaises(Discrepancy):
            check(raw, trace, packets, fault='later-mismatch', failed_site=failed, expected='rejected')

    def test_previous_generation_reply_rejects_complete_batch(self):
        raw, trace, packets = fixture()
        packet = packets[0]
        q = packet['request']
        prior = dict(q, scope=dict(q['scope'], job='7'))
        changed = dict(packet['original'], request=prior)
        packet.update(delivered=changed, fault='stale-reply')
        trace['shielded'][0]['response'] = changed
        invocation = trace['redpallas'][0]
        rejected(trace, 'stale', 'shielded association', 0)
        self.assertEqual(check(raw, trace, packets, fault='stale-reply', expected='stale')['failure'], ('stale', None))
        trace['redpallas'].append(invocation)
        with self.assertRaises(Discrepancy):
            check(raw, trace, packets, fault='stale-reply', expected='stale')

    def test_fully_shielded_is_not_merely_no_transparent_spends(self):
        raw, trace, packets = fixture()
        observed = check(raw, trace, packets)
        txid = '49' * 32
        trace['resolution'] = {'rows': [{'ordinal': '2', 'spent': [], 'created': [], 'signing': {'txid': txid}}]}
        for r in trace['shielded']:
            r['request']['scope']['txid'] = txid
        signatures = [dict(s, message=f'{100+i:02x}' * 32) for i, s in enumerate(observed['native'])]
        self.assertEqual(fully_shielded(trace, signatures)['sites'], 6)
        for field in ('spent', 'created'):
            altered = deepcopy(trace)
            altered['resolution']['rows'][0][field] = [{'kind': 'legacy'}]
            with self.assertRaises(Discrepancy):
                fully_shielded(altered, signatures)
        signatures[0]['message'] = txid
        with self.assertRaises(Discrepancy):
            fully_shielded(trace, signatures)

    def test_actual_physical_native_receipt_and_source_generation_required(self):
        raw, trace, packets = fixture()
        for broken in ([], packets[:1], [packets[0], packets[0]]):
            with self.assertRaises(Discrepancy):
                check(raw, trace, broken)
        raw_bad = raw[:-1] + b'\xff'
        with self.assertRaises(Discrepancy):
            check(raw_bad, trace, packets)
        trace['generation'] -= 1
        with self.assertRaises(Discrepancy):
            check(raw, trace, packets)


if __name__ == '__main__':
    unittest.main()
