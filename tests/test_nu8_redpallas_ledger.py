"""Deterministic evidence-reader controls; no native or Lean code is executed."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools' / 'redpallas'))
from nu8_ledger import validate
from nu8_route_compare import Discrepancy, wire


# Literal wire snippets encode the source order, compact sorted objects and LF.
SAPLING = b'{"bundle":{"balance":-2},"pool":"sapling","scope":{"ordinal":"1"}}\n'
ORCHARD = b'{"bundle":{"balance":0},"pool":"orchard","scope":{"ordinal":"2"}}\n'
IRONWOOD = b'{"bundle":{"balance":0},"pool":"ironwood","scope":{"ordinal":"2"}}\n'


def reply(request, accepted):
    return b'{"calls":[{"accepted":' + accepted + b'}],"request":' + request[:-1] + b'}\n'


def info(data):
    return {'bytes': len(data), 'sha256': sha256(data).hexdigest()}


def recovery():
    raw, action = '11' * 32, 'ab' * 820
    q = f'{{"actions":["{action}"],"branchId":1,"rawSha256":"{raw}","recovery":"ironwood-v3"}}\n'.encode()
    r = (f'{{"ironwoodRecovery":[{{"action":"{action}","actionIndex":0,"branchId":1,"calls":[],'
         f'"rawSha256":"{raw}","sdkPlaintext":"{"cd" * 564}"}}],'
         f'"ok":true,"recoveredOutputs":[{{"outputIndex":0,"plaintextVersion":3,"recipient":"{"ab" * 43}","value":5}}]}}\n').encode()
    return q, r


class LedgerControls(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name) / 'step'
        self.folder.mkdir()
        self.attempts = []
        self.width = None
        self.rendezvous = False

    def read(self):
        return validate(self.folder, self.attempts, self.width, rendezvous=self.rendezvous).packets

    def reject(self, stage):
        with self.assertRaisesRegex(Discrepancy, f'native ledger: {stage}'):
            self.read()

    def process(self, query, stdout, delivered, start=10, complete=20, stderr=b''):
        data = dict(input=info(query), stdout=info(stdout), delivered=info(delivered), stderr=info(stderr),
                    exit=0, startedNs=start, nativeCompletedNs=complete)
        path = self.folder / ('process-' + data['input']['sha256'] + '.json')
        path.write_bytes(wire(data))
        if stderr:
            (self.folder / ('stderr-' + data['input']['sha256'])).write_bytes(stderr)
        return path

    def packet(self, q, original, delivered, start, complete, release, fault=None):
        p = dict(request=json.loads(q), original=json.loads(original), delivered=json.loads(delivered),
                 fault=fault, startedNs=start, nativeCompletedNs=complete, releaseNs=release)
        path = self.folder / ('packet-' + sha256(q).hexdigest() + '.json')
        path.write_bytes(wire(p))
        return path

    @staticmethod
    def task(slot, occurrence, q, r, *, family='shielded', start=1000, end=1200, join=1300,
             status='received', operations=1):
        return dict(family=family, slot=slot, occurrence=occurrence, input=0, operations=operations, status=status,
                    requestBytes=len(q), responseBytes=len(r), retainedBytes=len(r) if family == 'shielded' else 0,
                    dispatchNs=start, startNs=start, endNs=end, joinNs=join)

    def pair(self, *inputs, isolated=False):
        self.width = 4 if isolated else None
        self.attempts.append({'shielded': []})
        out = [reply(q, b'true') for q in inputs]
        if isolated:
            self.attempts[0]['parallel'] = dict(startedNs=1000, finishedNs=1400, tasks=[])
        else:
            process = self.process(b''.join(inputs), b''.join(out), b''.join(out))
        paths = []
        for slot, (q, r) in enumerate(zip(inputs, out, strict=True)):
            if isolated:
                process = self.process(q, r, r, start=10 + slot, complete=20 + slot)
                occurrence = int(json.loads(q)['scope']['ordinal'])
                self.attempts[0]['parallel']['tasks'].append(self.task(slot, occurrence, q, r))
            paths.append(self.packet(q, r, r, 10 + slot * isolated, 20 + slot * isolated, 22 + slot))
            self.attempts[0]['shielded'].append(dict(request=json.loads(q), response=json.loads(r)))
        return process, paths

    @staticmethod
    def replace(path, **updates):
        path.write_bytes(wire(json.loads(path.read_bytes()) | updates))

    def test_zero_work_and_zero_packets_do_not_excuse_missing_recovery(self):
        self.attempts = [{'status': 'timeDeferred'}]
        self.assertEqual(self.read(), [])
        q, r = recovery()
        self.attempts = [{'recovery': [dict(request=json.loads(q), response=json.loads(r), exit=0)]}]
        self.reject('missing process record')
        path = self.process(q, r, r)
        self.assertEqual(self.read(), [])
        self.replace(path, stdout=info(b''))
        self.reject('process stdout fingerprint')

    def test_serial_batch_contains_sapling_and_all_frames_in_worker_order(self):
        process, _ = self.pair(SAPLING, ORCHARD)
        self.assertEqual([p['request']['pool'] for p in self.read()], ['sapling', 'orchard'])
        self.replace(process, stdout=info(reply(ORCHARD, b'true') + reply(SAPLING, b'true')))
        self.reject('process stdout fingerprint')

    def test_process_omission_and_nonzero_exit_are_distinct(self):
        process, _ = self.pair(ORCHARD)
        self.replace(process, exit=17, stdout=info(b''))
        self.reject('process exit status')
        process.unlink()
        self.reject('missing process record')

    def test_input_identity_and_orphan_records_are_distinct(self):
        process, _ = self.pair(ORCHARD)
        orphan = process.with_name('process-' + '0' * 64 + '.json')
        orphan.write_bytes(process.read_bytes())
        self.reject('orphan process record')
        orphan.unlink()
        self.replace(process, input=info(ORCHARD[:-1]))
        self.reject('process input fingerprint')

    def test_faulted_delivery_is_not_the_original_stdout(self):
        original, delivered = reply(ORCHARD, b'true'), reply(ORCHARD, b'false')
        process = self.process(ORCHARD, original, delivered)
        self.packet(ORCHARD, original, delivered, 10, 20, 22, 'true-to-false')
        self.attempts = [{'shielded': [dict(request=json.loads(ORCHARD), response=json.loads(delivered))]}]
        self.assertEqual(self.read()[0]['fault'], 'true-to-false')
        self.replace(process, delivered=info(original))
        self.reject('process delivered fingerprint')

    def test_nonempty_stderr_requires_the_exact_sidecar_and_prevents_delivery(self):
        process, _ = self.pair(ORCHARD)
        stderr = b'native error\n'
        self.replace(process, stderr=info(stderr))
        self.reject('missing stderr sidecar')
        sidecar = self.folder / ('stderr-' + sha256(ORCHARD).hexdigest())
        sidecar.write_bytes(b'other error!\n')
        self.reject('process stderr fingerprint')
        sidecar.write_bytes(stderr)
        self.reject('unexpected stderr on successful process')

    def test_packet_filename_and_single_ownership(self):
        _, (packet,) = self.pair(ORCHARD)
        foreign = packet.with_name('packet-' + '0' * 64 + '.json')
        packet.rename(foreign)
        self.reject('missing packet')
        foreign.rename(packet)
        self.attempts.append(self.attempts[0])
        self.reject('duplicate packet ownership')

    def test_serial_release_order_and_process_timing(self):
        _, (first, last) = self.pair(SAPLING, ORCHARD)
        self.replace(first, releaseNs=24)
        self.reject('packet release order')
        self.replace(first, releaseNs=22)
        self.replace(last, nativeCompletedNs=19)
        self.reject('packet timing')

    def test_joined_step_precedes_next_process_even_across_idle_steps(self):
        self.pair(ORCHARD)
        with tempfile.TemporaryDirectory() as idle:
            boundary = validate(Path(idle), [], None, rendezvous=False, after_ns=11)
        with self.assertRaisesRegex(Discrepancy, 'native ledger: process order'):
            validate(self.folder, self.attempts, None, rendezvous=False, after_ns=boundary.end_ns)

    def test_fault_label_requires_an_actual_change(self):
        _, (packet,) = self.pair(ORCHARD)
        self.replace(packet, fault='true-to-false')
        self.reject('packet intervention marker')

    def test_isolated_tasks_bind_per_slot_and_lengths_not_relay_clock(self):
        self.pair(ORCHARD, IRONWOOD, isolated=True)
        tasks = self.attempts[0]['parallel']['tasks']
        self.assertEqual(len(self.read()), 2)
        tasks[0]['responseBytes'] += 1
        self.reject('parallel task lengths')
        tasks[0]['responseBytes'] -= 1
        tasks.reverse()
        self.reject('parallel task order')
        tasks.pop()
        self.reject('parallel task inventory')

    def test_isolated_wave_cannot_start_before_previous_release(self):
        process, (_, packet) = self.pair(ORCHARD, IRONWOOD, isolated=True)
        self.width = 1
        self.reject('process order')
        self.replace(process, startedNs=23, nativeCompletedNs=25)
        self.replace(packet, startedNs=23, nativeCompletedNs=25, releaseNs=26)
        later = self.attempts[0]['parallel']['tasks'][1]
        later.update(dispatchNs=1300, startNs=1310, endNs=1320, joinNs=1330)
        self.assertEqual(len(self.read()), 2)

    def test_recovery_is_a_separate_process_and_checks_per_action_echoes(self):
        self.pair(ORCHARD, isolated=True)
        q, r = recovery()
        a = self.attempts[0]
        a['recovery'] = [dict(request=json.loads(q), response=json.loads(r), exit=0)]
        task = self.task(0, 0, q, r, family='recovery', start=1300, end=1350, join=1375)
        a['parallel']['tasks'].append(task)
        process = self.process(q, r, r, start=23, complete=28)
        self.assertEqual(len(self.read()), 1)
        self.replace(process, startedNs=21)
        self.reject('process order')
        self.replace(process, startedNs=23)
        a['recovery'][0]['response']['ironwoodRecovery'][0]['actionIndex'] = 1
        self.reject('recovery Action correspondence')

    def test_two_recovery_rows_cannot_claim_one_process(self):
        q, r = recovery()
        trace = dict(request=json.loads(q), response=json.loads(r), exit=0)
        self.attempts = [{'recovery': [trace]}, {'recovery': [trace]}]
        self.process(q, r, r)
        self.reject('duplicate process ownership')

    def test_rendezvous_requires_one_empty_marker_and_later_release(self):
        process, (earlier, later) = self.pair(ORCHARD, IRONWOOD, isolated=True)
        self.rendezvous = True
        delivered = reply(IRONWOOD, b'false')
        self.replace(later, fault='later-mismatch', delivered=json.loads(delivered))
        self.replace(process, delivered=info(delivered))
        self.replace(earlier, releaseNs=25)
        self.attempts[0]['shielded'][1]['response'] = json.loads(delivered)
        self.attempts[0]['parallel']['tasks'][1].update(responseBytes=len(delivered), retainedBytes=len(delivered))
        marker = self.folder / 'later-ready'
        self.reject('rendezvous marker')
        marker.touch()
        self.assertEqual(len(self.read()), 2)
        self.replace(earlier, releaseNs=22)
        self.reject('rendezvous release order')
        self.rendezvous = False
        self.reject('rendezvous marker')
