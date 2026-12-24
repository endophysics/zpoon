import copy
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

import nu8_generated_selection as generated
import nu8_selection_scenarios as cases


def recipe(reverse=False, delay=1):
    def frame(n):
        block = bytearray(1488)
        block[4:36] = bytes.fromhex(cases.LEGACY_ANCHORS[599])[::-1]
        block[100:104] = (100000 + n).to_bytes(4, 'little')
        block[104:108] = (0x1f07ffff).to_bytes(4, 'little')
        block[140:143] = b'\xfd\x40\x05'
        block[-1] = n
        return {'sourceHex': block.hex(), 'receivedAt': 100000 + n}
    return {'first': frame(1), 'second': frame(2), 'reverse': reverse, 'delay': delay}


def transcript(folder, spec, mode, session, first, second, *, mutate=None):
    """Minimal isolated streams; these test comparison, not semantic validation."""
    script = generated._script(spec)
    order = (second, first) if spec['reverse'] else (first, second)
    inspected = {'inspect-' + cases.A: order[0], 'inspect-' + cases.ALT: order[1]}
    installed = {'install-second-completed': order[1], 'install-first-received': order[0],
                 'reapply-first': order[0], 'same-tip-return': order[0], 'current-ticket': order[0]}
    owner = [session, 599, 0]
    requests, replies = [], [cases.wire({'owner': owner, 'status': 'checked'})]
    for step in script.steps:
        req = dict(step.request, owner=owner)
        if req['op'] == 'publish':
            req['ticket'] = owner
        reply = {'owner': owner, 'status': step.status, 'state': installed.get(step.label),
                 'detail': inspected.get(step.label), 'issued': [[1, session, 600, 100000]],
                 'scope': {'session': session, 'id': f'{session}:600'}}
        if mutate:
            mutate(step.label, req, reply)
        requests.append(cases.wire(req))
        replies.append(cases.wire(reply))
    labels = ['genesis-replay'] + [s.label for s in script.steps]
    rows = [[label, sha256(q).hexdigest(), sha256(r).hexdigest()] for label, q, r in
            zip(labels, [b''] + requests, replies, strict=True)]
    command = ['@selection'] + (['--local-bonsai'] if mode == 'local' else []) + ['--legacy-h600']
    (folder / 'requests.jsonl').write_bytes(b''.join(requests))
    (folder / 'replies.jsonl').write_bytes(b''.join(replies))
    (folder / 'receipt.json').write_bytes(cases.wire({'command': command, 'mode': mode, 'programs': {},
                                                      'exit': 0, 'rows': rows}))


class GeneratedSelectionControls(unittest.TestCase):
    def test_plan_pins_order_deferral_and_recheck(self):
        for reverse in (False, True):
            spec = recipe(reverse, 60)
            steps = generated.plan(spec)
            labels = [s['label'] for s in steps]
            self.assertLess(labels.index('receive-h600'), labels.index('receive-h600-competing'))
            self.assertLess(labels.index('checked-h600-competing'), labels.index('checked-h600'))
            receive = steps[labels.index('receive-h600')]['request']['notice']
            deferred = steps[labels.index('timeDeferred-h600')]['request']['block']
            recheck = steps[labels.index('checked-h600')]['request']['block']
            self.assertEqual(receive, deferred)
            self.assertEqual(receive['sourceHex'], recheck['sourceHex'])
            self.assertEqual(recheck['receivedAt'] - deferred['receivedAt'], 60)
            self.assertEqual(receive['sourceHex'], spec['second' if reverse else 'first']['sourceHex'])
            self.assertLess(labels.index('detach-to-parent'), labels.index('detached-ticket-stale'))
            self.assertLess(labels.index('same-tip-return'), labels.index('same-tip-old-ticket-stale'))

    def test_invalid_recipe_rejected(self):
        spec = recipe()
        for patch in ({'delay': True}, {'delay': 0}, {'delay': 61}, {'reverse': 1},
                      {'second': spec['first']}):
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                generated.plan(dict(spec, **patch))
        other = copy.deepcopy(spec)
        other['second']['sourceHex'] = other['second']['sourceHex'][:208] + '00000000' + other['second']['sourceHex'][216:]
        with self.assertRaises(ValueError):
            generated.plan(other)

    def test_pairing_and_acceptance_require_every_installed_state(self):
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp)
            native, local = base / 'native', base / 'local'
            native.mkdir(); local.mkdir()
            a, b = {'observed': 'first'}, {'observed': 'second'}
            for reverse in (False, True):
                spec = recipe(reverse)
                transcript(native, spec, 'native', 10001, a, b)
                transcript(local, spec, 'local', 20002, a, b)
                self.assertTrue(generated.compare(native, local, spec)['equal'])
                self.assertTrue(generated.crosscheck(native, spec, a, b)['equal'])
                with self.assertRaises(ValueError):
                    generated.crosscheck(native, spec, b, a)
                def corrupt(label, request, reply):
                    if label == 'reapply-first':
                        reply['state'] = {'observed': 'wrong'}
                transcript(local, spec, 'local', 20002, a, b, mutate=corrupt)
                with self.assertRaises(ValueError):
                    generated.crosscheck(local, spec, a, b)
                with self.assertRaises(ValueError):
                    generated.compare(native, local, spec)

    def test_rebound_receipt_cannot_hide_step_mutation(self):
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp)
            spec = recipe()
            def corrupt(label, request, reply):
                if label == 'foreign-bytes':
                    request['rank'] += 1
            transcript(base, spec, 'native', 10001, {}, {}, mutate=corrupt)
            with self.assertRaises(ValueError):
                generated.crosscheck(base, spec, {}, {})


if __name__ == '__main__':
    unittest.main()
