import json
from pathlib import Path
import unittest

from tools.grouphash import cases, compare, controls, reference as ref

VECTORS = json.loads((Path(__file__).resolve().parents[1] / 'tools/grouphash/vectors.json').read_bytes())


def published():
    row = VECTORS['hash']
    return cases.Case('published', 'primary', {k: row[k] for k in ('domain', 'message')} | {'op': 'hash'})


class GroupHashQualificationTest(unittest.TestCase):
    def test_published_vector_and_nearby_stage_fault(self):
        c = published()
        good = ref.evaluate(c.request, {})
        self.assertEqual(good['encoding'], ref.encoding(ref.jacobian_to_affine(VECTORS['hash']['jacobian'])))
        expected = {c.name: good}
        compare.compare_stream((c,), compare.wire(good), expected, {}, 'lean')
        wrong = controls.changed_xmd('omit-xor', c.request)
        self.assertEqual((wrong['b0'], wrong['b1']), (good['b0'], good['b1']))
        with self.assertRaises(compare.Mismatch) as rejected:
            compare.compare_stream((c,), compare.wire(wrong), expected, {}, 'lean')
        self.assertEqual((rejected.exception.case, rejected.exception.stage), (c.name, 'b2'))

    def test_oversize_rejection_preserves_the_next_valid_occurrence(self):
        a = cases.Case('oversize', 'boundary', cases.hash_request(('é' * 114).encode(), b''))
        b = published()
        expected = {a.name: {'error': 'domain'}, b.name: ref.evaluate(b.request, {})}
        self.assertEqual(ref.evaluate(a.request, {}), expected[a.name])
        good = [expected[a.name], expected[b.name]]
        compare.compare_stream((a, b), compare.jsonl(good), expected, {}, 'lean')
        with self.assertRaises(compare.Mismatch) as rejected:
            compare.compare_stream((a, b), compare.jsonl(good[1:]), expected, {}, 'lean')
        self.assertEqual(rejected.exception.stage, 'inventory')
        with self.assertRaises(compare.Mismatch) as rejected:
            compare.compare_stream((a, b), compare.jsonl(reversed(good)), expected, {}, 'lean')
        self.assertEqual(rejected.exception.stage, 'error')

    def test_complete_reader_binds_occurrences_to_exact_requests(self):
        c = published()
        t0 = cases.Case('hash-s-0000', 'sinsemilla-s', cases.hash_request(b'z.cash:SinsemillaS', bytes(4)))
        t1 = cases.Case('hash-s-1023', 'sinsemilla-s', cases.hash_request(b'z.cash:SinsemillaS', b'\xff\x03\0\0'))
        selected = (c, t0, t1)
        exact = [case.roster() for case in selected]
        compare.require_roster(selected, compare.jsonl(exact))
        for changed in (exact[:1], [exact[0], exact[1], exact[1]]):
            with self.assertRaises(compare.Mismatch) as rejected:
                compare.require_roster(selected, compare.jsonl(changed))
            self.assertEqual(rejected.exception.stage, 'inventory')
        switched_message = dict(t1.request, message=b'1023'.hex())
        with self.assertRaises(compare.Mismatch) as rejected:
            compare.require_requests(selected, compare.jsonl([c.request, t0.request, switched_message]), 'lean')
        self.assertEqual(rejected.exception.stage, 'requests')

    def test_response_transport_isnt_a_semantic_rejection(self):
        c = cases.Case('oversize', 'boundary', cases.hash_request(b'x' * 228, b''))
        expected = {'oversize': {'error': 'domain'}}
        compare.compare_stream((c,), b'{"error":"domain"}\n', expected, {}, 'lean')
        for bad in (b'{"error":"oops","error":"domain"}\n', b'{"error":"domain"}'):
            with self.assertRaises(compare.Mismatch) as rejected:
                compare.compare_stream((c,), bad, expected, {}, 'lean')
            self.assertEqual(rejected.exception.stage, 'transport')

    def test_swu_zero_sign_and_inverse_components(self):
        anchors = [ref.jacobian_to_affine(VECTORS['map'][str(u)]) for u in (0, 1)]
        self.assertEqual([ref.map_point(u) for u in (0, 1)], anchors)
        x, y = anchors[1]
        negative = ref.map_point(ref.Q - 1)
        self.assertEqual(negative, (x, ref.Q - y))
        add_then_map = ref.encoding(ref.isogeny(ref.add(anchors[1], negative)))
        self.assertEqual(add_then_map, '00' * 32)
        self.assertNotEqual(ref.encoding(ref.isogeny(ref.add(anchors[1], anchors[0]))), add_then_map)


if __name__ == '__main__':
    unittest.main()
