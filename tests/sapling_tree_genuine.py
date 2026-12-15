"""Focused controls for genuine Sapling transcript consumption."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import sapling_tree_genuine as genuine


class SaplingGenuineControls(unittest.TestCase):
    def trace(self):
        rows = []
        child = (1).to_bytes(32, 'little')
        block = {'blockHash': '01' * 32, 'parentHash': '02' * 32}
        for level in range(32):
            value = (level + 2).to_bytes(32, 'little')
            message = (level | (int.from_bytes(child, 'little') << 6)
                       | (int.from_bytes(child, 'little') << 261)).to_bytes(65, 'little')
            request = {'pool': 'sapling', 'domain': 'Zcash_PH', 'round': level,
                       'job': 1, 'candidate': block['blockHash'], 'parent': block['parentHash'],
                       'rawSha256': '03' * 32, 'phase': 'empty', 'position': 0, 'level': level,
                       'left': child.hex(), 'right': child.hex(), 'message': message.hex()}
            rows.append({'request': request, 'replies': [{'request': request.copy(), 'result': value.hex()}]})
            child = value
        return rows, block

    def audit(self, rows, block):
        from sapling_tree_component import audit_trace
        root = (33).to_bytes(32, 'big').hex()
        query = dict(parentFrontier='000000', parentCount=0, parentRoot=root, initialRoot=root, leaves=[])
        context = dict(candidate=block['blockHash'], parent=block['parentHash'], rawSha256='03' * 32)
        return audit_trace(query, rows, 1, context=context)

    def test_exact_packing_and_source_context(self):
        rows, block = self.trace()
        self.assertEqual(self.audit(rows, block)['frontier'], '000000')
        changed = deepcopy(rows)
        changed[0]['request']['message'] = '00' * 65
        changed[0]['replies'][0]['request'] = changed[0]['request'].copy()
        with self.assertRaises(ValueError):
            self.audit(changed, block)
        changed = deepcopy(rows)
        changed[1]['request']['pool'] = 'orchard'
        changed[1]['replies'][0]['request'] = changed[1]['request'].copy()
        with self.assertRaises(ValueError):
            self.audit(changed, block)

    def test_missing_and_foreign_reply(self):
        rows, block = self.trace()
        with self.assertRaises(ValueError):
            self.audit(rows[:-1], block)
        changed = deepcopy(rows)
        changed[4]['replies'][0]['request']['job'] = 2
        with self.assertRaises(ValueError):
            self.audit(changed, block)

    def test_same_root_wrong_frontier_control(self):
        original = {'receipts': [{'job': {'kind': 7}, 'saplingRoot': '11' * 32,
                                  'saplingFrontier': '010203'}]}
        changed = genuine._poison(original)
        self.assertEqual(changed['receipts'][0]['saplingRoot'], original['receipts'][0]['saplingRoot'])
        self.assertNotEqual(changed['receipts'][0]['saplingFrontier'], original['receipts'][0]['saplingFrontier'])
        self.assertEqual(original['receipts'][0]['saplingFrontier'], '010203')


if __name__ == '__main__':
    unittest.main()
