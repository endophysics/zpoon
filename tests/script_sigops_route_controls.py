"""Semantic rechecker faults over a fresh, complete P2SH campaign, not new executions."""
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from historical_capture import records
from observations import identity
from script_sigops_exchange import wire
from script_sigops_route import check_evidence


class SavedRoute(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.directory = Path(temp.name).resolve() / 'p2sh'
        shutil.copytree(ROUTE, cls.directory)
        cls.report = cls.directory / 'report.json'
        cls.original = cls.report.read_bytes().replace(str(ROUTE).encode(), str(cls.directory).encode())
        cls.report.write_bytes(cls.original)
        # The relocated unmodified case must work before injecting any fault.
        check_evidence(cls.directory)

    @contextmanager
    def fault(self, reason):
        saved = json.loads(self.original)
        changed = {}

        def replace(name, data):
            path = self.directory / name
            changed[path] = path.read_bytes()
            path.write_bytes(data)

        try:
            yield saved, replace
            # Refresh every affected seal. A digest check alone must not kill these faults.
            seals = [r[k] for r in saved['sessions'] + saved['probes'] for k in ('stdin', 'stdout', 'stderr')]
            for probe in saved['probes']:
                seals.extend(probe['inputs'])
            for seal in seals:
                path = Path(seal['path'])
                if path in changed:
                    seal.update(identity(path))
            self.report.write_bytes(wire(saved))
            with self.assertRaisesRegex(ValueError, reason):
                check_evidence(self.directory)
        finally:
            for path, data in changed.items():
                path.write_bytes(data)
            self.report.write_bytes(self.original)

    def test_unchanged_execution(self):
        observed = check_evidence(self.directory)
        self.assertEqual((observed['profile'], observed['height']), ('configured-regtest-nu61', 396))
        self.assertEqual(observed['cases'], ['header', 'offsetting', 'script', 'unrelated'])

    def test_missing_native_requests(self):
        with self.fault('native: missing or different hello') as (_, replace):
            replace('native.stdin.raw', b'')

    def test_missing_parent_exchanges(self):
        for name, command in (('prefix', 'hello'), ('worker', 'initialize')):
            with self.subTest(name=name), self.fault(f'{name}: missing or different {command}') as (report, replace):
                replace(name + '.stdin.raw', b'')
                replace(name + '.stdout.raw', b'')
                next(s for s in report['sessions'] if s['label'] == name).update(
                    calls={}, replies={}, jobsSubmitted=0, receiptsObserved=0)

    def test_job_and_receipt_accounting(self):
        for i, key, delta in ((0, 'jobsSubmitted', 0), (1, 'receiptsObserved', -1), (2, 'jobsSubmitted', 1)):
            with self.subTest(key=key), self.fault('session.' + key) as (report, _):
                session = report['sessions'][i]
                session[key] = session[key] + delta if delta else 0

    def fail_script(self, height, tx):
        with self.fault(f'H{height}: wrong verification status for job 1/{tx}') as (report, replace):
            # Keep source, count and the intended poison delta. Alter native
            # output, worker input and every related probe input together.
            names = ['native.stdout.raw', 'worker.stdin.raw']
            for label in report['cases']:
                for role in (('healthy', 'poison') if height == 396 else ('successor',)):
                    names.append(f'{label}.{role}.jsonl')
            for name in names:
                lines = (self.directory / name).read_bytes().splitlines(keepends=True)
                hits = 0
                for i, line in enumerate(lines):
                    if b'"receipts"' not in line:
                        continue
                    row = json.loads(line)
                    for receipt in row['receipts']:
                        job = receipt['job']
                        if (job['height'], job['kind'], job['txIndex']) == (height, 1, tx):
                            receipt.update(ok=False, code='script')
                            hits += 1
                            lines[i] = wire(row)
                self.assertEqual(hits, 1)
                replace(name, b''.join(lines))

    def test_failed_positive_script(self):
        self.fail_script(396, 1)

    def test_failed_successor_script(self):
        self.fail_script(397, 0)

    def test_foreign_execute_context(self):
        with self.fault('native: missing or different execute') as (_, replace):
            name = 'native.stdin.raw'
            rows = records((self.directory / name).read_bytes())
            batch, = (r for r in rows if r['command'] == 'execute' and r['jobs'][0]['height'] == 396)
            batch['jobs'][2]['profileSha256'] = '00' * 32
            replace(name, b''.join(map(wire, rows)))

    def test_unrelated_snapshot_field(self):
        with self.fault('complete worker snapshot installed.*chainWork') as (report, replace):
            for label in report['cases']:
                name = label + '.stdout.jsonl'
                rows = records((self.directory / name).read_bytes())
                for snapshot in (rows[1]['nextSnapshot'], rows[2]['beforeSnapshot']):
                    state = snapshot[0]['state']
                    state['chainWork'] = str(int(state['chainWork']) + 1)
                replace(name, b''.join(map(wire, rows)))

    def test_route_case_inventory(self):
        for replacement in ([], ['header'], ['foreign']):
            with self.subTest(replacement=replacement), self.fault('duplicate route cases') as (report, _):
                report['cases'][1:2] = replacement

    def test_probe_interval_and_finalize(self):
        for field in ('input', 'healthy'):
            name = f'header.{field}.jsonl'
            with self.subTest(field=field), self.fault(name + ': different scheduled input') as (_, replace):
                rows = records((self.directory / name).read_bytes())
                if field == 'input':
                    rows[0]['limit'] -= 1
                else:
                    rows[0]['receipts'].reverse()
                replace(name, b''.join(map(wire, rows)))

    def test_session_termination_and_order(self):
        with self.fault('trailing session data') as (_, replace):
            path = self.directory / 'native.stdout.raw'
            replace(path.name, path.read_bytes() + wire(dict(schemaVersion=2, outcome='closed')))
        with self.fault('prefix: missing or different project') as (_, replace):
            path = self.directory / 'prefix.stdin.raw'
            lines = path.read_bytes().splitlines(keepends=True)
            lines[1], lines[2] = lines[2], lines[1]
            replace(path.name, b''.join(lines))

    def test_probe_disposition(self):
        with self.fault('retained route.probes.*exitCode') as (report, _):
            report['probes'][0]['exitCode'] = 1


if __name__ == '__main__':
    ROUTE = Path(sys.argv.pop(1)).resolve(strict=True)
    unittest.main()
