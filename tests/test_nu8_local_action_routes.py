"""Distinguish local Action sites from native authorization in the NU8 route oracle."""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import nu8_local_action_routes as routes
import nu8_local_sapling_provider as provider


class HistoricalActionRoutes(unittest.TestCase):
    def test_guard_and_original_site_inventory(self):
        jobs = [dict(kind=k, height=h) for k, h in
                [(11, 419), (6, 420), (15, 420), (17, 420), (19, 420), (11, 422), (18, 422)]]
        self.assertEqual([j['kind'] for j in jobs if provider.original_action(j, 420)], [15, 11])
        self.assertEqual([j['kind'] for j in jobs if provider.covered_historical(j, False, 420)],
                         [15, 19, 11, 18])
        self.assertEqual([j['kind'] for j in jobs if provider.covered_historical(j, True, None)], [6])
        candidate = {'finalize': {'receipts': [{'job': j} for j in jobs]}}
        residual = routes.residual(candidate, 420)['finalize']['receipts']
        self.assertEqual([r['job'] for r in residual], [jobs[0], jobs[3]])

    def test_installed_receipts_cannot_add_native_authorization(self):
        covered = [dict(kind=15, height=420), dict(kind=11, height=422)]
        providers = [dict(provider='historical', mode='--sapling-tree-lines'),
                     dict(provider='historical', mode='--note-tree-lines'),
                     dict(provider='shielded', request=[dict(recovery='ironwood-v3')], exit=0)]
        rows = [dict(ironwoodProofMode='local-action-authorization', finished=True,
                     receiptJobs=[dict(kind=12, height=j['height'])],
                     localAction=[dict(job=j, revision='PostNu6_3', signaturePolicy='local-redpallas')])
                for j in covered]
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp)
            (out / 'providers.jsonl').write_bytes(b''.join(map(routes.wire, providers)))
            trace = out / 'stderr.log'
            trace.write_bytes(b''.join(map(routes.wire, rows)))
            routes.provider_checks(out, 420, covered)
            for i, kind in ((0, 15), (0, 19), (1, 18)):
                with self.subTest(kind=kind):
                    changed = rows.copy()
                    extra = dict(kind=kind, height=covered[i]['height'])
                    changed[i] = rows[i] | {'receiptJobs': [*rows[i]['receiptJobs'], extra]}
                    trace.write_bytes(b''.join(map(routes.wire, changed)))
                    with self.assertRaisesRegex(ValueError, 'historical authorization reappeared'):
                        routes.provider_checks(out, 420, covered)

            trace.write_bytes(b''.join(map(routes.wire, rows)))

            def check_forwarded(kinds):
                forwarded = dict(provider='historical', command='execute', kinds=kinds, blocked=False)
                (out / 'providers.jsonl').write_bytes(b''.join(map(routes.wire, [*providers, forwarded])))
                routes.provider_checks(out, 420, covered)

            check_forwarded([12])  # Orchard tree append remains native.
            for kind in (18, 19):
                with self.subTest(unblocked=kind):
                    with self.assertRaisesRegex(ValueError, 'native signature-only request'):
                        check_forwarded([12, kind])
