import copy
import unittest

import nu8_generated_forks as forks


class ForkReductionTest(unittest.TestCase):
    def test_pruning_keeps_target_inputs_and_private_retry(self):
        def frame(i):
            raw = bytearray(1488)
            raw[100:104] = (100000 + i).to_bytes(4, 'little')
            raw[-1] = i
            return forks.cases.block_frame(bytes(raw))

        blocks = {name: frame(i) for i, name in enumerate(forks.PRODUCTS)}
        for variant in ('full', 'fault'):
            with self.subTest(variant=variant):
                full = forks._script(blocks, variant)
                reduced = forks._script(blocks, 'reduced' if variant == 'full' else 'fault-reduced')
                removed = [step for step in full.steps if step not in reduced.steps]
                self.assertTrue(removed)
                self.assertTrue(all(step.request['op'] == 'announce' for step in removed))
                self.assertEqual([step for step in full.steps if step not in removed], reduced.steps)
                roster = {step.label: step for step in reduced.steps}
                blocked, retry = roster[forks.BUDGET], roster[forks.RETRY]
                self.assertEqual((blocked.name, blocked.progress, blocked.request['budget'], blocked.status),
                                 (forks.NOTES, 1, 1, 'blocked'))
                self.assertEqual((retry.name, retry.progress, retry.request['budget'], retry.status),
                                 (forks.NOTES, 2, 2, 'published'))
                if variant == 'fault':
                    # Walk the modeled owner retirements. A stale/duplicate
                    # request, advertised work or an inspection must not move
                    # the job targeted by the independent provider intervention.
                    generation = 599
                    for step in reduced.steps:
                        if step.label == forks.FAULT:
                            self.assertEqual(generation + step.progress, forks.fault_job('fault-reduced'))
                            break
                        op = step.request['op']
                        if (op == 'check' and step.status not in ('stale', 'duplicate', 'pending')) or op == 'detach':
                            generation += 1
                        if op == 'publish' and step.status != 'stale':
                            generation += max(1, step.progress + (step.status != 'published'))
                    else:
                        self.fail('pruning removed the targeted private replay')

    def test_reduction_cannot_replace_the_failure_or_continuation(self):
        witness = {'budget': {'published': False, 'blockedHeight': 603},
                   'fault': {'status': 'rejected', 'site': {'pool': 'orchard', 'role': 'binding'},
                             'published': False, 'stateSha256': 'incumbent'},
                   'healthy': {'status': 'published', 'stateSha256': 'notes'}}
        full = {'variant': 'fault', 'commands': 43, 'publication': witness, 'states': {'notes': 'notes'},
                'plans': {'retry': ['notes']}, 'fork': {'cut': 602}, 'modernAttempts': 16, 'pqExchanges': 5}
        reduced = copy.deepcopy(dict(full, variant='fault-reduced', commands=39))
        for target, key, wrong in [('fault', 'status', 'blocked'), ('fault', 'published', True),
                                   ('fault', 'site', {'pool': 'orchard', 'role': 'actionSignature'}),
                                   ('healthy', 'stateSha256', 'incumbent')]:
            with self.subTest(target=target, key=key):
                tampered = copy.deepcopy(reduced)
                tampered['publication'][target][key] = wrong
                with self.assertRaisesRegex(ValueError, 'preserved publication'):
                    forks.compare(full, tampered)
        del reduced['publication']['healthy']
        with self.assertRaisesRegex(ValueError, 'preserved publication'):
            forks.compare(full, reduced)


if __name__ == '__main__':
    unittest.main()
