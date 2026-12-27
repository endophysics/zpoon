from collections import Counter
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from nu8_resource_counts import check_blocks, expected_prefix, header_cost, header_exchange, intervals, local_cost, process
from nu8_resource_frames import header_frames
from nu8_selection_scenarios import wire
from nu8_resource_campaign import claim_session, worker_options
from nu8_resource_readback import check_wall, published, source_budget, spread


class CostControls(unittest.TestCase):
    def test_padding_and_distinct_second_hash(self):
        # 55 + marker + length fits one block; 56 needs two. The second
        # invocation is a fresh 32-byte message, not a byte suffix.
        for size in range(193):
            blocks = (size + 9 + 63) // 64
            row = Counter(shaBytes=size, shaCalls=1, shaBlocks=blocks, shaExpectedBlocks=blocks)
            check_blocks(row)
            with self.assertRaisesRegex(ValueError, 'padding'):
                check_blocks(row + Counter(shaBlocks=1, shaExpectedBlocks=1))
        double = Counter(shaBytes=88, shaCalls=2, shaBlocks=3, shaExpectedBlocks=3)
        check_blocks(double)
        double['shaBlocks'] -= 1
        with self.assertRaisesRegex(ValueError, 'SHA compressions'):
            check_blocks(double)

    def test_signature_widths_and_no_interval_reuse(self):
        for width, allowed in ((7811, 0), (7812, 1), (15623, 1), (15624, 2), (21*7812, 20)):
            raw = b'x' * (2 * width)
            job = dict(start=0, stop=width, script=raw[:width].hex(), budget=allowed,
                       events=[{'operation': 'verify'}] * allowed, dynamic=allowed)
            other = dict(job, start=width, stop=len(raw))
            self.assertEqual(intervals(raw, [job, other]), (len(raw), 2 * allowed))
            with self.assertRaisesRegex(ValueError, 'overlapping PQ'):
                intervals(raw, [job, dict(other, start=width-1, stop=len(raw)-1)])
        with self.assertRaisesRegex(ValueError, 'executed verification'):
            intervals(raw, [dict(job, events=job['events'][:-1])])

    def test_failed_counter_and_successful_bonsai(self):
        # One FORS forest and a failed first supplied counter; the verifier
        # cannot start a second counter search. No work is charged to a signer.
        short = Counter(bonsaiVerifies=1, bonsaiCtxBytes=6, bonsaiMessageBytes=32,
                        bonsaiSignatureBytes=7812, bonsaiKeyBytes=40, s256Calls=199,
                        s256Bytes=24654, sBlocks=398, b512Calls=3, b512Bytes=714, b512ExpectedBlocks=6)
        local_cost(short, 1, 0)
        with self.assertRaisesRegex(ValueError, 'Bonsai s256Calls'):
            local_cost(short, 1, 1)
        full = short.copy()
        full.update(s256Calls=451, s256Bytes=48366, sBlocks=902, b512Calls=3,
                    b512Bytes=3630, b512ExpectedBlocks=30)
        local_cost(full, 1, 1)
        with self.assertRaisesRegex(ValueError, 'Bonsai sBlocks'):
            local_cost(full + Counter(sBlocks=1), 1, 0)

    def test_batch_and_output_volume(self):
        # Two LF-terminated requests in one process, one true and one false.
        c = Counter(shieldedProcesses=1, shieldedInputBytes=6, shieldedOutputBytes=11)
        process(c, 'shielded', [{}, {}], [True, False], batch=True)
        with self.assertRaisesRegex(ValueError, 'OutputBytes'):
            process(c, 'shielded', [{}, {}], [True, True], batch=True)
        with self.assertRaisesRegex(ValueError, 'processes'):
            process(c, 'shielded', [{}, {}], [True, False])

    def test_child_pipes_absent_and_undercounted(self):
        for role in ('header', 'pq', 'shielded', 'recovery'):
            process(Counter(), role, [], [])
            for suffix in ('Processes', 'InputBytes', 'OutputBytes', 'ErrorBytes'):
                with self.subTest(role=role, suffix=suffix):
                    key = role + suffix
                    with self.assertRaisesRegex(ValueError, role):
                        process(Counter({key: 1}), role, [], [])
                    reached = Counter({role + 'Processes': 1, role + 'InputBytes': 3, role + 'OutputBytes': 5})
                    process(reached, role, [{}], [True])
                    reached[key] += 1 if suffix == 'ErrorBytes' else -1
                    with self.assertRaisesRegex(ValueError, role):
                        process(reached, role, [{}], [True])

    def test_header_local_cut_and_precedence(self):
        raw = bytes(100) + (8000).to_bytes(4, 'little')
        self.assertEqual(expected_prefix('candidate', raw, 800, 7200), (7, None, True))
        self.assertEqual(expected_prefix('candidate', raw, 799, 7200), (2, 'local-future', None))
        self.assertEqual(expected_prefix('target', raw, 799, 7200), (2, 'header context', None))
        self.assertEqual(expected_prefix('h600-sigops-excess', raw, 799, 7200), (1, 'sigops', None))

    def test_header_response_schema_and_refused_frame(self):
        raw = bytes(140) + b'\xfd\x40\x05' + bytes(1344)
        params = dict(equihashN=200, equihashK=9)
        request = dict(job=1, n=200, k=9, raw=raw.hex())
        reply = dict(request=request, valid=False)
        def check(value, valid=False):
            return header_exchange(raw + b'body', dict(generation=1, equihash=value), params, valid)
        widths = header_frames(check(reply))
        self.assertEqual(widths['headerResponse']['total'], len(wire(reply)))
        self.assertEqual(widths['headerRequest']['count'], 1)
        self.assertEqual(header_frames(None)['headerResponse']['count'], 0)
        for value in (None, {}, dict(reply, extra=0), dict(request=request), dict(reply, valid=0),
                      dict(reply, valid='false'), dict(reply, request=dict(request, job=True))):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, 'header'):
                check(value)
        with self.assertRaisesRegex(ValueError, 'unexpected header exchange'):
            check(None, None)

    def test_local_header_retains_work_without_native_pipe_bytes(self):
        raw = bytes(140) + b'\x24' + bytes(36)
        request = dict(job=19,n=48,k=5,raw=raw.hex())
        positive = dict(request=request,valid=True)
        measured = dict(decodedIndices=32,decodedBits=288,leafHashes=32,compressions=64,
                        xorBits=1488,duplicateComparisons=496,orderComparisons=31)
        local = dict(implementation='lean-equihash-counted',session=9,request=request,
                     profile=[48,5],result=positive,work=measured)
        attempt = dict(generation=19,localEquihash=local)
        pow_params = dict(equihashN=48,equihashK=5)
        widths = header_frames(header_exchange(raw + b'body', attempt, pow_params, True, 9, header_mode='local'), local)
        self.assertEqual(widths['headerRequest']['count'], 0)
        self.assertEqual(widths['headerResponse']['total'], 0)
        self.assertEqual(widths['localEquihashObservation']['count'], 1)
        with self.assertRaisesRegex(ValueError, 'completed Equihash work'):
            header_exchange(raw, dict(attempt,localEquihash=dict(local,work=dict(measured,leafHashes=2))),
                            pow_params, True, 9, header_mode='local')
        counts = Counter(localEquihashChecks=1, bEquihashCalls=32, bEquihashBytes=4608,
                         bEquihashExpectedBlocks=64, bBlocks=64)
        header_cost(counts, widths, local)
        with self.assertRaisesRegex(ValueError, 'compressions'):
            header_cost(counts - Counter(bBlocks=1), widths, local)
        with self.assertRaisesRegex(ValueError, 'header InputBytes'):
            header_cost(counts + Counter(headerInputBytes=1), widths, local)
        with self.assertRaisesRegex(ValueError, 'unexpected header exchange'):
            header_exchange(raw, dict(attempt, equihash=positive), pow_params, True, 9, header_mode='local')
        with self.assertRaisesRegex(ValueError, 'missing header exchange'):
            header_exchange(raw, dict(generation=19), pow_params, True, 9, header_mode='local')

        comparison = dict(attempt, equihash=positive,
                          equihashComparison=dict(implementation='native-equihash', result=positive))
        receipt = header_exchange(raw, comparison, pow_params, True, 9, header_mode='comparison')
        interfaces = header_frames(receipt, local)
        self.assertEqual(interfaces['headerRequest']['count'], 1)
        self.assertEqual(interfaces['localEquihashObservation']['count'], 1)
        with self.assertRaisesRegex(ValueError, 'strict header comparison'):
            header_exchange(raw, dict(comparison, equihashComparison=dict(implementation='native-equihash',
                            result=dict(positive, valid=False))), pow_params, True, 9, header_mode='comparison')
        with self.assertRaisesRegex(ValueError, 'missing header exchange'):
            header_exchange(raw, attempt, pow_params, True, 9, header_mode='comparison')

    def test_worker_options_dont_couple_header_and_bonsai(self):
        self.assertEqual(worker_options('selection', 'local', 'native'), ['--local-bonsai', '--legacy-h600'])
        self.assertEqual(worker_options('selection', 'local', 'local'),
                         ['--local-equihash', '--local-bonsai', '--legacy-h600'])
        self.assertEqual(worker_options('funded', 'native', 'comparison'), ['--compare-equihash'])

    def test_equal_timings_require_distinct_sessions(self):
        launches, times = set(), []
        for nonce in (7, 11):
            claim_session(launches, nonce)
            sample = dict(wallSeconds=2.0, frames=[dict(wallNs=2_000_000_000), dict(wallNs=0)])
            check_wall(sample)
            times.append(sample['wallSeconds'])
        self.assertEqual(spread(times), [2.0, 2.0, 2.0])
        with self.assertRaisesRegex(ValueError, 'duplicate execution'):
            claim_session(launches, 7)
        with self.assertRaisesRegex(ValueError, 'invalid execution'):
            claim_session(launches, True)

    def test_total_covers_serial_intervals_including_shutdown(self):
        for shutdown in (0, 17):
            total = 37_456_177_333 + shutdown
            frames = [dict(wallNs=37_000_000_000), dict(wallNs=456_177_333), dict(wallNs=shutdown)]
            check_wall(dict(frames=frames, wallSeconds=total / 1e9))
            check_wall(dict(frames=frames, wallSeconds=(total + 1) / 1e9, wallNs=total + 1))
            for value in (0, total - 1):
                with self.assertRaisesRegex(ValueError, 'below recorded intervals'):
                    check_wall(dict(frames=frames, wallSeconds=value / 1e9))
                with self.assertRaisesRegex(ValueError, 'below recorded intervals'):
                    check_wall(dict(frames=frames, wallNs=value, wallSeconds=total / 1e9))
            with self.assertRaisesRegex(ValueError, 'inconsistent'):
                check_wall(dict(frames=frames, wallNs=total, wallSeconds=0))

    def test_no_candidate_budget_or_partial_publication(self):
        candidate = {'sourceHex': 'ff' * 39, 'receivedAt': 11}
        self.assertEqual(source_budget(candidate), 3)
        with self.assertRaisesRegex(ValueError, 'candidate fields'):
            source_budget(dict(candidate, countBudget=4))
        prev = dict(tip='old', height=599, state={'coins': ['a']}, issued=[])
        failed = dict(prev, attempts=[{}, {}])
        published(failed, prev, 'modern-prefix-fails', True)
        with self.assertRaisesRegex(ValueError, 'private rebuild'):
            published(dict(failed, state={'coins': []}), prev, 'modern-prefix-fails', True)
        with self.assertRaisesRegex(ValueError, 'reached private prefix'):
            published(dict(failed, attempts=[]), prev, 'modern-prefix-fails', True)


if __name__ == '__main__':
    unittest.main()
