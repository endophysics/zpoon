import hashlib
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

TOOLS = Path(__file__).resolve().parents[1] / 'tools'
sys.path.insert(0, str(TOOLS))

from bonsai_session import Session
from nu8_reports import (FRAME_BYTES, PROTOCOL, IncompleteReport, ReportReader, WorkerExit,
                         canonical_sha, captured, decode_frame, identical, logical_file)
from v7_digest_json import encoded


def physical(body, *, invocation=0, width=4096, committed=None, pieces=None):
    owner = body.get('owner', [body.get('session'), body.get('generation')])
    header = dict(protocol=PROTOCOL, invocation=invocation)
    if committed is None:
        committed = body['status'] == 'ok' and body['progress'] > 0
    outcome = dict(header, event='outcome', owner=owner, status=body['status'],
                   progress=body['progress'], committed=committed)
    if 'operation' in body:
        outcome['operation'] = body['operation']
    first = encoded(outcome)
    yield first
    contents = json.dumps(body, ensure_ascii=False, separators=(',', ':'), sort_keys=True).encode()
    offset = 0
    frame = len(first)
    peak = 0
    for data in (pieces if pieces is not None else (contents[i:i+width] for i in range(0, len(contents), width))):
        wire = encoded(dict(header, event='chunk', offset=offset, hex=data.hex()))
        yield wire
        offset += len(data)
        peak, frame = max(peak, len(data)), max(frame, len(wire))
    yield encoded(dict(header, event='complete', bytes=offset,
                       highWater=dict(outputPayloadBytes=peak, outputFrameBytes=frame, inputFrameBytes=0)))


class Reports(unittest.TestCase):
    def setUp(self):
        self.body = {'session': 7, 'generation': 2, 'status': 'ok', 'progress': 1,
                     'observed': {'typed': [dict(script='51', kind='legacy', value=i) for i in range(161)],
                                  'nullifiers': [[i, i] for i in range(173)],
                                  'lockboxes': [7, 11], 'note': 'é 🐝 \\"\r\n'}}

    def selected_opening(self, height, *, selector=False, hybrid=False):
        work = dict(genesisTip='01' * 32, genesisRawSha256='23' * 32, header=height, scriptInputs=1,
                    saplingRecovered=3, orchardRecovered=1, ironwoodRecovered=1, sproutGroth16=4)
        owner = dict(owner=[7, height, 0]) if selector else dict(session=7, generation=0)
        return dict(owner, status='checked' if selector else 'initialized', progress=0, height=height,
                    tip='ab' * 32, phase='historical', attempts=[],
                    executionProfile='hybrid' if hybrid else 'local', executionProfileSha256='cd' * 32,
                    nu8Activation=600, joinSplitSignatureDeployment='modern', shaMode='local', blakeMode='local',
                    historicalLocalWork=work, **(dict(historicalExternalPhgr=0, historicalExternalJobs=[]) if hybrid
                                                 else dict(historicalLocalPhgr=1, sproutPhgrMode='local')))

    def verify_selected(self, *bodies, requests=None):
        def wire(body, i):
            installs = body['status'] in ('ok', 'published') and body['progress'] > 0
            details = dict(retained=len(body['attempts']), dropped=0, retainedBytes=0, spoolBytes=0)
            return physical(dict(body, diagnostics=body.get('diagnostics', details)), invocation=i, committed=installs)
        raw = b''.join(frame for i, body in enumerate(bodies) for frame in wire(body, i))
        for report in captured(BytesIO(raw), requests=requests):
            report.logical.close()

    def submitted_block(self, parent, marker, received):
        # The short header exercises the one-byte CompactSize form; the
        # longer one exercises the offset beyond a multi-byte CompactSize.
        solution = (b'\x01' + bytes([marker]) if marker == 0 else b'\xfd\x40\x05' + bytes(1344))
        header = bytes(4) + bytes.fromhex(parent)[::-1] + bytes(104) + solution
        child = hashlib.sha256(hashlib.sha256(header).digest()).digest()[::-1].hex()
        return dict(sourceHex=(header + b'\x01').hex(), receivedAt=received), child

    def selector_crossing(self, *, hybrid=False):
        start = self.selected_opening(598, selector=True, hybrid=hybrid)
        mode = start['executionProfile']
        ticket = dict(owner=[7, 600, 4], rank=2, cut=598, length=0, modern=True)
        prior = dict(owner=ticket['owner'], status='checked', rank=2, height=598, progress=0,
                     tip=start['tip'], phase='historical', attempts=[], ticket=ticket)
        first, first_id = self.submitted_block(start['tip'], 0, 20)
        second, second_id = self.submitted_block(first_id, 1, 21)
        raw = [hashlib.sha256(bytes.fromhex(block['sourceHex'])).hexdigest() for block in (first, second)]
        sites = [[3, 1, 0], [3, 1, 1]]
        old = dict(session=7, generation=600, parent=start['tip'], profile=start['executionProfileSha256'],
                   raw=raw[0], receivedAt=20, height=599, phase='historical', block=first_id, status='ok',
                   execution=mode, signatureDeployment='modern', receiptKinds=[0, 1, 3, 3, 4],
                   receiptJobs=[[0, 0, 0], [1, 1, 0], *sites, [4, 0, 0]],
                   externalJobs=[])
        if hybrid:
            edge = {k: old[k] for k in ('height', 'parent', 'block', 'raw', 'profile')}
            old['externalJobs'] = [dict(edge, job=site) for site in sites]
        new = dict(session=7, generation=601, parent=old['block'], profile=old['profile'],
                   raw=raw[1], receivedAt=21, height=600, phase='modern', block=second_id,
                   status='ok', execution=mode, signatureDeployment='modern', externalOperations=[])
        plan = dict(op='publish', owner=ticket['owner'], baseHeight=598, parent=start['tip'], count=2,
                    budget=2, inputs=[dict(raw=row['raw'], parent=row['parent'], receivedAt=row['receivedAt'])
                                      for row in (old, new)])
        installed = dict(owner=[7, 602, 4], status='published', rank=2, height=600, progress=2,
                         phase='modern', tip=new['block'], operation='publish', attempts=[old, new], attemptPlan=plan)
        return start, prior, installed, old, new

    def test_typed_selector_refusal_preserves_reached_prefix(self):
        start, prior, installed, old, new = self.selector_crossing()
        bodies = [dict(body, causeSchema=1) for body in self.crossing_setup(start, prior, old, new)]
        cause = dict(category='rejected', code='local-action-spend', pool='ironwood',
                     revision='postNu63', txIndex=3, itemIndex=0)
        refused = dict(new, status='rejected', reason='free text', cause=cause)
        stopped = dict(installed, status='rejected', progress=1, height=598, phase='historical',
                       tip=start['tip'], attempts=[old, refused], causeSchema=1)
        self.verify_selected(*bodies, stopped)
        with self.assertRaisesRegex(IncompleteReport, 'cause'):
            self.verify_selected(*bodies, dict(stopped, status='blocked'))
        self.verify_selected(*bodies, dict(stopped, attempts=[old, dict(refused, reason='attempt budget')]))
        for rule in (dict(code='missing-input', txIndex=2, itemIndex=1), dict(code='subsidy', txIndex=0),
                     dict(code='duplicate', txIndex=4), dict(code='shielded anchor', pool='orchard')):
            indexed = dict(refused, cause=dict(rule, category='rejected'))
            self.verify_selected(*bodies, dict(stopped, attempts=[old, indexed]))
            for field in rule.keys() - {'code'}:
                incomplete = {k: v for k, v in indexed['cause'].items() if k != field}
                with self.subTest(rule=rule, field=field), self.assertRaisesRegex(IncompleteReport, 'cause'):
                    self.verify_selected(*bodies, dict(stopped, attempts=[old, dict(refused, cause=incomplete)]))
        for bad in (None, dict(cause, code='unknown'), dict(cause, pool='sapling'),
                    dict(cause, itemIndex=False), dict(cause, category='operational', code='provider'),
                    {k: v for k, v in cause.items() if k != 'itemIndex'}):
            with self.subTest(bad=bad), self.assertRaisesRegex(IncompleteReport, 'cause'):
                self.verify_selected(*bodies, dict(stopped, attempts=[old, dict(refused, cause=bad)]))
        with self.assertRaisesRegex(IncompleteReport, 'schema'):
            self.verify_selected(*bodies, installed)
        with self.assertRaisesRegex(IncompleteReport, 'cause'):
            self.verify_selected(*bodies, dict(installed, causeSchema=1, attempts=[old, dict(new, cause=cause)]))

    def test_typed_report_cannot_use_unframed_legacy_path(self):
        raw = json.dumps(dict(self.body, causeSchema=1, cause={'category': 'rejected', 'code': 'unknown'}))
        with self.assertRaisesRegex(ValueError, 'typed cause requires framed output'):
            list(captured(BytesIO((raw + '\n').encode())))

    def test_typed_preflight_distinguishes_quota_from_operating_failure(self):
        start = self.selected_opening(599)
        start.update(causeSchema=1, cause=None)
        refused = dict(status='operational', progress=0, generation=0, session=start['session'],
                       height=599, phase='historical', tip=start['tip'], attempts=[], causeSchema=1,
                       reason='provider', cause=dict(category='quota', code='spend-auth-fallback',
                                                   requested=2, available=1, reached=0))
        self.verify_selected(start, refused)
        with self.assertRaisesRegex(IncompleteReport, 'cause'):
            self.verify_selected(start, dict(refused, cause=dict(refused['cause'], available=-1)))
        with self.assertRaisesRegex(IncompleteReport, 'cause'):
            self.verify_selected(start, dict(refused, cause=dict(category='quota', code='provider')))

    def test_framed_crossing_binds_owner_and_successful_prefix(self):
        start, prior, installed, old, new = self.selector_crossing()
        # The prior owner was reached by two private checks; keep every
        # invocation in the capture rather than seeding the reader with it.
        bodies = self.crossing_setup(start, prior, old, new)
        plan = installed['attemptPlan']
        command = dict(op='publish', owner=plan['owner'], ticket=plan['owner'], budget=2, observe=True)
        self.verify_selected(*bodies, installed)
        for changed in (dict(old, session=8), dict(old, generation=598), dict(old, parent='00' * 32),
                        dict(old, height=600), dict(old, receivedAt=3), dict(old, raw='00' * 32),
                        dict(old, profile='00' * 32), dict(old, phase='modern'),
                        dict(old, signatureDeployment='legacy'), dict(old, status='provider')):
            with self.subTest(changed=changed), self.assertRaises(IncompleteReport) as err:
                self.verify_selected(*bodies, dict(installed, attempts=[changed, new]))
            self.assertTrue(err.exception.committed)
        for rows in ([new, old], [old, old], [old], [old, new, new],
                     [old, dict(new, externalOperations=['equihash'])]):
            with self.assertRaises(IncompleteReport):
                self.verify_selected(*bodies, dict(installed, attempts=rows))
        commands = self.crossing_commands(bodies, old, new) + [command]
        self.verify_selected(*bodies, installed, requests=commands)
        foreign = dict(bodies[2], attempts=[dict(bodies[2]['attempts'][0], block='00' * 32)])
        with self.assertRaisesRegex(IncompleteReport, 'foreign NU8 attempt block identity'):
            self.verify_selected(*bodies[:2], foreign, *bodies[3:], installed, requests=commands)
        with self.assertRaisesRegex(IncompleteReport, 'command publication owner'):
            self.verify_selected(*bodies, installed,
                                 requests=self.crossing_commands(bodies, old, new) + [dict(command, owner=[7, 598, 0])])
        # The private prefix can succeed without entering the validator
        # for the next edge when the selector's actual budget is exhausted.
        blocked = dict(installed, status='blocked', progress=1, height=598, phase='historical', tip=start['tip'],
                       attempts=[old], attemptPlan=dict(plan, budget=1))
        self.verify_selected(*bodies, blocked)
        with self.assertRaisesRegex(IncompleteReport, 'missing reached'):
            self.verify_selected(*bodies, dict(blocked, attemptPlan=plan))

    def crossing_setup(self, start, prior, old, new):
        # Receive then check each candidate, advancing the revision on each
        # reception and the generation on each completed private check.
        replies = [start]
        for i, row in enumerate((old, new)):
            rev, gen = 2 * i, 598 + i
            pending = dict(owner=[7, gen, rev + 1], status='pending', rank=i + 1,
                           height=598, tip=start['tip'], phase='historical', progress=0, attempts=[])
            plan = dict(owner=pending['owner'], op='check', baseHeight=row['height'] - 1, parent=row['parent'],
                        count=1, budget=1, inputs=[dict(raw=row['raw'], parent=row['parent'],
                                                      receivedAt=row['receivedAt'])])
            replies += [pending, dict(pending, owner=[7, gen + 1, rev + 2], status='checked', attemptPlan=plan,
                                      attempts=[dict(row, generation=gen)])]
        return [*replies, prior]

    def crossing_commands(self, bodies, old, new):
        commands = []
        for i, row in enumerate((old, new)):
            block, _ = self.submitted_block(row['parent'], i, row['receivedAt'])
            commands += [dict(op='receive', owner=bodies[2*i]['owner'], parent=i, notice=block),
                         dict(op='check', owner=bodies[2*i + 1]['owner'], rank=i + 1, block=block, budget=1)]
        return commands + [dict(op='plan', owner=bodies[-2]['owner'])]

    def test_hybrid_phgr_inventory_is_ordered_by_occurrence(self):
        start, _, installed, old, _ = self.selector_crossing(hybrid=True)
        sites = old['externalJobs']
        startup = dict(height=10, parent='02' * 32, block='03' * 32, raw='04' * 32, profile=old['profile'])
        jobs = [dict(startup, job=[3, 1, js]) for js in range(40)]
        start['historicalExternalJobs'] = jobs
        start['historicalExternalPhgr'] = len(jobs)
        # Use the historical result itself as a private check with a fresh owner.
        plan = dict(op='check', owner=start['owner'], baseHeight=598, parent=start['tip'], count=1,
                    budget=1, inputs=installed['attemptPlan']['inputs'][:1])
        old = dict(old, generation=598)
        checked = dict(owner=[7, 599, 1], status='checked', rank=1, height=598, phase='historical',
                       tip=start['tip'], progress=0, attempts=[old], attemptPlan=plan)
        self.verify_selected(start, checked)
        for changed in (sites[::-1], [sites[0], sites[0]], [dict(sites[0], job=[3, 9, 0]), sites[1]],
                        [dict(sites[0], raw=startup['raw']), sites[1]], sites[:1], sites + sites[:1]):
            with self.subTest(jobs=changed), self.assertRaisesRegex(IncompleteReport, 'historical'):
                self.verify_selected(start, dict(checked, attempts=[dict(old, externalJobs=changed)]))
        for changed in (jobs[::-1], jobs[:-1], [*jobs[:-1], jobs[-2]], [*jobs[:-1], dict(jobs[-1], raw='05' * 32)]):
            with self.assertRaisesRegex(IncompleteReport, 'historical'):
                self.verify_selected(dict(start, historicalExternalJobs=changed), checked)

    def test_acceptance_rejects_foreign_sources_and_historical_rows(self):
        start = self.selected_opening(599)
        block, child = self.submitted_block(start['tip'], 1, 9)
        raw = hashlib.sha256(bytes.fromhex(block['sourceHex'])).hexdigest()
        row = dict(session=7, generation=0, parent=start['tip'], height=600, phase='modern',
                   profile=start['executionProfileSha256'], raw=raw, receivedAt=9, block=child, status='ok',
                   scope=dict(session=7, generation=0, fingerprint=raw, block=child),
                   diagnosticsOmitted='limit', execution='local', signatureDeployment='modern', externalOperations=[])
        plan = dict(op='switch', owner=[7, 0], baseHeight=599, parent=start['tip'], count=1, budget=None,
                    inputs=[dict(raw=raw, receivedAt=9)])
        diagnostics = dict(retained=0, dropped=1, retainedBytes=0, spoolBytes=30)
        installed = dict(session=7, generation=1, status='ok', progress=1, height=600, phase='modern',
                         tip=row['block'], attempts=[row], attemptPlan=plan, diagnostics=diagnostics)
        command = dict(op='switch', session=7, generation=0, detach=[], blocks=[block])
        self.verify_selected(start, installed, requests=[command])
        with self.assertRaisesRegex(IncompleteReport, 'command source mismatch'):
            foreign = dict(block, sourceHex=block['sourceHex'][:-2] + '02')
            self.verify_selected(start, installed, requests=[dict(command, blocks=[foreign])])
        for changed in (dict(row, phase='historical'), dict(row, receiptJobs=[]),
                        dict(row, scope=dict(row['scope'], generation=11))):
            with self.assertRaises(IncompleteReport):
                self.verify_selected(start, dict(installed, attempts=[changed]))
        with self.assertRaisesRegex(IncompleteReport, 'historical attempt in acceptance'):
            self.verify_selected(dict(start, height=598), dict(installed,
                                 attemptPlan=dict(plan, baseHeight=598)))

    def test_fragmented_utf8_and_escaping(self):
        # Single-byte payload fragments split UTF-8, escapes, keys and numbers.
        for width in (1, 67, 4096):
            report, = captured(BytesIO(b''.join(physical(self.body, width=width))))
            self.assertTrue(identical(report.body, self.body))
            self.assertEqual(canonical_sha(report.body), hashlib.sha256(encoded(self.body)).hexdigest())
            self.assertEqual(report.body['observed']['typed'][150]['value'], 150)
            self.assertEqual(report.body['observed']['nullifiers'][-1], [172, 172])
            self.assertLessEqual(report.high_water['outputPayloadBytes'], width)

    def test_incomplete_report_is_not_a_verdict(self):
        for committed in (False, True):
            with self.subTest(committed=committed):
                body = self.body if committed else dict(self.body, status='rejected')
                pieces = list(physical(body, committed=committed))
                with self.assertRaises(IncompleteReport) as err:
                    list(captured(BytesIO(b''.join(pieces[:-1]) + b'{"event":')))
                self.assertIs(err.exception.committed, committed)
                self.assertEqual(err.exception.owner, (7, 2))
                self.assertIn('do not resubmit' if committed else 'no publication committed', str(err.exception))

    def test_acceptance_rejects_contradictory_commit_before_using_body(self):
        for status, bit in (('ok', False), ('rejected', True), ('operational', True)):
            body = dict(self.body, status=status)
            frames = list(physical(body, committed=bit))
            for capture in (frames[0], b''.join(frames)):
                with self.subTest(status=status, committed=bit, complete=len(capture) != len(frames[0])):
                    with self.assertRaisesRegex(IncompleteReport, 'contradictory acceptance publication') as err:
                        list(captured(BytesIO(capture)))
                    self.assertEqual(err.exception.owner, (7, 2))
                    self.assertIsNone(err.exception.committed)

    def test_bound_acceptance_zero_progress_uses_submitted_command(self):
        detach = dict(op='switch', session=7, generation=1, detach=[0], blocks=[])
        empty = dict(detach, detach=[])
        observe = dict(op='observe', session=7, generation=2)
        for command, bit in ((detach, True), (empty, False), (observe, False)):
            with self.subTest(command=command):
                first = next(physical(dict(self.body, progress=0), committed=bit))
                def interrupted():
                    raise ValueError('stdout closed')
                with self.assertRaises(IncompleteReport) as err:
                    ReportReader().take(decode_frame(first), interrupted, acceptance_request=command)
                self.assertEqual(err.exception.owner, (7, 2))
                self.assertIs(err.exception.committed, bit)
                with self.assertRaisesRegex(IncompleteReport, 'publication unknown') as err:
                    list(captured(BytesIO(first)))
                self.assertIsNone(err.exception.committed)
                wrong = next(physical(dict(self.body, progress=0), committed=not bit))
                with self.assertRaisesRegex(IncompleteReport, 'contradictory acceptance publication for') as err:
                    ReportReader().take(decode_frame(wrong), interrupted, acceptance_request=command)
                self.assertIsNone(err.exception.committed)

    def test_bound_acceptance_rejects_wrong_command_owner_or_progress(self):
        switch = dict(op='switch', session=7, generation=1, detach=[], blocks=[{}, {}])
        for command, body in ((switch, self.body), (dict(switch, blocks=[{}], generation=0), self.body),
                              (dict(switch, blocks=[{}], session=8), self.body)):
            first = next(physical(body))
            with self.subTest(command=command):
                with self.assertRaisesRegex(IncompleteReport, 'acceptance command .*mismatch') as err:
                    ReportReader().take(decode_frame(first), self.fail, acceptance_request=command)
                self.assertIsNone(err.exception.committed)

    def test_bound_session_retains_zero_progress_commit_on_worker_exit(self):
        startup = dict(session=7, generation=0, status='initialized', progress=0)
        detached = dict(startup, generation=1, status='ok')
        command = dict(op='switch', session=7, generation=0, detach=[11], blocks=[])
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / 'boot').write_bytes(b''.join(physical(startup)))
            (root / 'undo').write_bytes(b''.join(physical(detached, invocation=1, committed=True)))
            code = '''import sys
from pathlib import Path
root = Path(sys.argv[1])
sys.stdout.buffer.write((root / "boot").read_bytes())
sys.stdout.buffer.flush()
for line in sys.stdin.buffer:
    if b'"op":"switchEnd"' in line:
        break
else:
    raise RuntimeError("no complete switch")
sys.stdout.buffer.write((root / "undo").read_bytes())
sys.exit(9)
'''
            with Session([sys.executable, '-c', code, root], step_timeout=3) as worker:
                worker.receive()
                self.assertTrue(identical(worker.exchange_json(command, bind_acceptance=True), detached))
                with self.assertRaises(WorkerExit) as err:
                    worker.finish()
                self.assertIs(err.exception.committed, True)
                self.assertEqual(err.exception.owner, (7, 1))

    def test_campaign_requires_framed_reports_unless_explicitly_legacy(self):
        from nu8_acceptance_campaign import expected_files, recorded_reports, reply_capture

        startup = dict(session=7, generation=0, status='initialized', progress=0)
        detached = dict(startup, generation=1, status='ok')
        command = dict(op='switch', session=7, generation=0, detach=[11], blocks=[])
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            legacy = lambda key: logical_file(folder / (key + '.json'))
            (folder / 'start.json').write_bytes(encoded(startup))
            (folder / 'detach.json').write_bytes(encoded(detached))
            self.assertIn(reply_capture('start'), expected_files({'start': []}))
            self.assertNotIn(reply_capture('start'), expected_files({'start': []}, legacy_reports=True))
            with self.assertRaises(FileNotFoundError):
                with recorded_reports(folder, 'start', legacy):
                    self.fail('missing framed evidence silently treated as legacy')
            with recorded_reports(folder, 'start', legacy, legacy_reports=True) as take:
                self.assertTrue(identical(take('start', None), startup))
            transcript = folder / reply_capture('start')
            transcript.write_bytes(b''.join(physical(startup)) +
                                   b''.join(physical(detached, invocation=1, committed=True)))
            with self.assertRaisesRegex(ValueError, 'legacy mode cannot discard framed evidence'):
                with recorded_reports(folder, 'start', legacy, legacy_reports=True):
                    self.fail('accepted framed evidence as legacy')
            with recorded_reports(folder, 'start', self.fail) as take:
                self.assertTrue(identical(take('start', None), startup))
                self.assertTrue(identical(take('detach', command), detached))
            with self.assertRaisesRegex(ValueError, 'surplus framed report'):
                with recorded_reports(folder, 'start', self.fail) as take:
                    take('start', None)
            with self.assertRaisesRegex(ValueError, 'contradictory acceptance publication for switch'):
                with recorded_reports(folder, 'start', self.fail) as take:
                    take('start', None)
                    take('detach', dict(command, detach=[]))
            (folder / 'detach.json').write_bytes(encoded(dict(detached, height=599)))
            with self.assertRaisesRegex(ValueError, 'framed/logical report mismatch'):
                with recorded_reports(folder, 'start', self.fail) as take:
                    take('start', None)
                    take('detach', command)

    def test_detach_outcome_survives_interrupted_observation(self):
        for status, committed, owner in (('checked', True, [7, 4, 9]), ('wrongContext', False, [7, 3, 9])):
            with self.subTest(status=status):
                body = dict(owner=owner, status=status, operation='detach', progress=0)
                frames = list(physical(body, committed=committed))
                report, = captured(BytesIO(b''.join(frames)))
                self.assertEqual(report.outcome['operation'], 'detach')
                self.assertIs(report.outcome['committed'], committed)
                with self.assertRaises(IncompleteReport) as err:
                    list(captured(BytesIO(frames[0])))
                self.assertEqual(err.exception.owner, tuple(owner))
                self.assertIs(err.exception.committed, committed)

    def test_selector_commit_contradiction_is_not_rollback_advice(self):
        for operation, status, committed, progress in (
                ('publish', 'published', False, 1), ('detach', 'checked', False, 0),
                ('detach', 'wrongContext', True, 0), ('detach', 'published', True, 0),
                ('detach', 'checked', True, 1), ('publish', 'checked', False, 0),
                (None, 'published', False, 1)):
            with self.subTest(operation=operation, status=status, committed=committed, progress=progress):
                body = dict(owner=[7, 4, 9], status=status, progress=progress)
                if operation is not None:
                    body['operation'] = operation
                frames = list(physical(body, committed=committed))
                for wire in (frames[0], b''.join(frames)):
                    with self.assertRaisesRegex(IncompleteReport, 'publication unknown') as err:
                        list(captured(BytesIO(wire)))
                    self.assertIsNone(err.exception.committed)
                    self.assertEqual(err.exception.owner, (7, 4, 9))

    def test_outcome_and_body_cannot_disagree_on_detach(self):
        body = dict(owner=[7, 4, 9], status='checked', operation='detach', progress=0)
        changed = dict(body)
        del changed['operation']
        frames = physical(body, committed=True, pieces=[encoded(changed).rstrip(b'\n')])
        with self.assertRaisesRegex(IncompleteReport, 'outcome/body mismatch') as err:
            list(captured(BytesIO(b''.join(frames))))
        self.assertIsNone(err.exception.committed)

    def test_old_selector_checked_capture_is_readable_but_has_no_safe_retry_claim(self):
        body = dict(owner=[7, 4, 9], status='checked', progress=0)
        frames = list(physical(body))
        report, = captured(BytesIO(b''.join(frames)))
        self.assertTrue(identical(report.body, body))
        with self.assertRaisesRegex(IncompleteReport, 'publication unknown') as err:
            list(captured(BytesIO(frames[0])))
        self.assertIsNone(err.exception.committed)

    def test_nonzero_shutdown_keeps_completed_commit(self):
        blob = b''.join(physical(self.body, committed=True))
        with tempfile.TemporaryDirectory() as d:
            capture = Path(d) / 'capture'
            capture.write_bytes(blob)
            code = 'import sys; sys.stdout.buffer.write(open(sys.argv[1],"rb").read()); sys.exit(7)'
            with Session([sys.executable, '-c', code, capture]) as worker:
                self.assertTrue(identical(worker.receive(), self.body))
                with self.assertRaises(WorkerExit) as err:
                    worker.finish()
                self.assertTrue(err.exception.committed)
                self.assertIn('after complete NU8 report', str(err.exception))

    def test_caller_frame_resource_is_operational(self):
        data = b''.join(physical(self.body, committed=True))
        with self.assertRaises(IncompleteReport) as err:
            list(captured(BytesIO(data), frame_bytes=256))
        self.assertTrue(err.exception.committed)
        report, = captured(BytesIO(data))
        self.assertTrue(identical(report.body, self.body))

    def test_child_exit_before_terminal_preserves_only_acknowledged_commit(self):
        frames = list(physical(self.body, invocation=1, committed=True))
        boot = b''.join(physical(dict(self.body, status='initialized', progress=0)))
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / 'boot').write_bytes(boot)
            code = '''import sys
root = sys.argv[1]
with open(root + "/boot", "rb") as source:
    sys.stdout.buffer.write(source.read())
sys.stdout.buffer.flush()
sys.stdin.buffer.readline()
with open(root + "/partial", "rb") as source:
    sys.stdout.buffer.write(source.read())
sys.exit(1)
'''
            for outcome_began in (False, True):
                (root / 'partial').write_bytes(b''.join(frames[:-1]) if outcome_began else b'')
                with Session([sys.executable, '-c', code, root], stdout_path=root / 'capture') as worker:
                    worker.receive()
                    with self.assertRaises(IncompleteReport) as err:
                        worker.exchange(encoded({'op': 'publish'}))
                    self.assertIs(err.exception.committed, True if outcome_began else None)
                    self.assertEqual(err.exception.invocation, 1)
                self.assertEqual((root / 'capture').read_bytes(), boot + (root / 'partial').read_bytes())

    def test_foreign_completion_keeps_commit_boundary(self):
        frames = list(physical(self.body, width=256, committed=True))
        foreign = json.loads(frames[-1])
        foreign['invocation'] += 1
        with self.assertRaises(IncompleteReport) as err:
            list(captured(BytesIO(b''.join(frames[:-1]) + encoded(foreign))))
        self.assertIs(err.exception.committed, True)

    def test_trailing_or_duplicate_logical_content_never_completes(self):
        logical = json.dumps(self.body, ensure_ascii=False).encode()
        for data in (logical + b'{}', logical[:-1] + b',"session":7}'):
            with self.assertRaises(IncompleteReport):
                list(captured(BytesIO(b''.join(physical(self.body, pieces=[
                    data[i:i+500] for i in range(0, len(data), 500)])))))

    def test_supervisor_reports_real_buffer_and_bounded_diagnostics(self):
        pre = dict(self.body, status='operational', progress=0)
        end = dict(self.body, generation=3)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            for i, body in enumerate((pre, end)):
                (path / str(i)).write_bytes(b''.join(physical(body, invocation=i, committed=bool(i))))
            code = ('import os,sys,shutil; root=sys.argv[1]; '
                    "os.write(2,b'x'*100); "
                    "shutil.copyfileobj(open(root+'/0','rb'),sys.stdout.buffer); sys.stdout.buffer.flush(); "
                    "sys.stdin.buffer.readline(); "
                    "shutil.copyfileobj(open(root+'/1','rb'),sys.stdout.buffer)")
            with patch('bonsai_session.MAX_STDERR', 24), Session(
                    [sys.executable, '-c', code, d], stdout_path=path / 'capture', stderr_path=path / 'error',
                    streaming_start=True) as worker:
                self.assertEqual(worker.receive()['status'], 'operational')
                self.assertFalse(worker.outcome['committed'])
                self.assertTrue(identical(worker.exchange(encoded({'op': 'observe'})), end))
                self.assertTrue(worker.outcome['committed'])
                worker.finish()
                stats = worker.observation
                self.assertEqual(stats['stderrDroppedBytes'], 76)
                self.assertGreater(stats['stdoutBufferBytes'], 0)
                self.assertLessEqual(stats['stdoutBufferBytes'], FRAME_BYTES + 65536)
            self.assertEqual((path / 'error').read_bytes(), b'x' * 24)
            self.assertEqual(stats['stdoutBytes'], (path / 'capture').stat().st_size)

    def test_early_reply_during_write_uses_disk_not_the_pipe_buffer(self):
        startup = dict(self.body, generation=0, status='initialized', progress=0)
        refusal = dict(self.body, generation=0, status='operational', progress=0, note='x' * 200000)
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / 'startup').write_bytes(b''.join(physical(startup)))
            (root / 'refusal').write_bytes(b''.join(physical(refusal, invocation=1)))
            code = '''import sys, shutil
root = sys.argv[1]
def emit(name):
    with open(root + name, "rb") as source:
        shutil.copyfileobj(source, sys.stdout.buffer)
    sys.stdout.buffer.flush()
emit("/startup")
sys.stdin.buffer.read(1)
emit("/refusal")
sys.stdin.buffer.readline()
'''
            # The worker deliberately cannot consume the large request until
            # its refusal has fully drained. The supervisor must not deadlock
            # or buffer an entire physical report while writing that request.
            with Session([sys.executable, '-c', code, root], step_timeout=5) as worker:
                worker.receive()
                received = worker.exchange(encoded({'sourceHex': '00' * 200000}))
                self.assertTrue(identical(received, refusal))
                self.assertFalse(worker.outcome['committed'])
                self.assertGreater(worker.observation['stdoutPendingSpoolBytes'], FRAME_BYTES)
                self.assertLessEqual(worker.observation['stdoutBufferBytes'], FRAME_BYTES + 65536)
                worker.finish()

    def test_staged_switch_keeps_one_owner_and_invocation(self):
        initial = dict(self.body, status='initialized', progress=0, generation=0)
        with tempfile.TemporaryDirectory() as d:
            boot = Path(d) / 'boot'
            boot.write_bytes(b''.join(physical(initial)))
            result = Path(d) / 'result'
            result.write_bytes(b''.join(physical(self.body, committed=True, invocation=1)))
            transcript = Path(d) / 'requests'
            code = ('import json,sys; '
                    "sys.stdout.buffer.write(open(sys.argv[1],'rb').read()); sys.stdout.buffer.flush(); "
                    "sent=open(sys.argv[3],'wb'); "
                    'exec("for frame in sys.stdin.buffer:\\n sent.write(frame)\\n if json.loads(frame)[\'op\']==\'switchEnd\': break"); '
                    "sent.close(); sys.stdout.buffer.write(open(sys.argv[2],'rb').read())")
            with Session([sys.executable, '-c', code, boot, result, transcript]) as worker:
                boot = worker.receive()
                self.assertEqual(boot['generation'], 0)
                self.assertEqual(worker.exchange_json(dict(op='switch', session=7, generation=0,
                                                            detach=[4, 3], blocks=[{'sourceHex': '00', 'receivedAt': 0}]))['generation'], 2)
                self.assertEqual(worker.outcome['invocation'], 1)
                worker.finish()
            rows = [json.loads(row) for row in transcript.read_bytes().splitlines()]
            self.assertEqual([row['op'] for row in rows],
                             ['switchBegin', 'switchDetach', 'switchDetach', 'switchBlock', 'switchEnd'])
            self.assertEqual([(row['session'], row['generation']) for row in rows], [(7, 0)] * 5)
            self.assertEqual([rows[1]['handle'], rows[2]['handle']], [4, 3])

    def test_noncanonical_switch_reaches_worker_verbatim(self):
        startup = dict(self.body, generation=0, status='initialized', progress=0)
        refused = dict(startup, status='operational')
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / 'startup').write_bytes(b''.join(physical(startup)))
            (root / 'reply').write_bytes(b''.join(physical(refused, invocation=1)))
            code = '''import sys
root = sys.argv[1]
def emit(name):
    with open(root + name, "rb") as source:
        sys.stdout.buffer.write(source.read())
    sys.stdout.buffer.flush()
emit("/startup")
with open(root + "/received", "wb") as target:
    target.write(sys.stdin.buffer.readline())
emit("/reply")
'''
            request = b'{"op":"switch", "session":7,"generation":0,"detach":[],"blocks":[]}\n'
            with Session([sys.executable, '-c', code, root]) as worker:
                worker.receive()
                self.assertEqual(worker.exchange(request)['status'], 'operational')
                worker.finish()
            self.assertEqual((root / 'received').read_bytes(), request)

    def test_spooled_provider_requires_successful_complete_output(self):
        exchange = TOOLS / 'nu8_transport_exchange.py'
        with tempfile.TemporaryDirectory() as d:
            source, out = Path(d) / 'source', Path(d) / 'response'
            data = (b'{"message":"' + 'é'.encode() * 40001 + b'\\n"}\n')
            source.write_bytes(data)
            echo = 'import sys; sys.stdout.buffer.write(sys.stdin.buffer.read())'

            def invoke(option, code, limit=len(data)):
                p = subprocess.run([sys.executable, '-I', '-S', '-B', exchange, option, '2000', str(limit), '1024',
                                    source, out, sys.executable, '-c', code], capture_output=True, timeout=5)
                self.assertEqual(p.stdout, b'')
                self.assertEqual(p.stderr, b'')
                return p.returncode

            self.assertEqual(invoke('--spool', echo + '; sys.exit(1)'), 13)
            self.assertEqual(out.stat().st_size, 0)
            self.assertEqual(invoke('--spool', echo, len(data) - 1), 14)
            self.assertEqual(out.stat().st_size, 0)
            self.assertEqual(invoke('--json-spool', 'import sys; sys.stdin.buffer.read(); print(\'{"a":1,"a":2}\')'), 16)
            self.assertEqual(out.stat().st_size, 0)
            self.assertEqual(invoke('--json-spool', echo), 0)
            self.assertEqual(out.read_bytes(), data)

    def test_spooled_pq_keeps_identity_and_exact_reply(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            exchange = TOOLS / 'nu8_transport_exchange.py'
            executable, lock, source, out = (root / x for x in ('pq', 'lock', 'request', 'reply'))
            executable.write_text(f'#!{sys.executable}\nimport sys\nsys.stdout.buffer.write(sys.stdin.buffer.read())\n')
            executable.chmod(0o700)
            lock.write_bytes(b'locked provider dependencies\n')
            source.write_bytes(b'{"verdict":false}\n')
            binary = hashlib.sha256(executable.read_bytes()).hexdigest()
            dependencies = hashlib.sha256(lock.read_bytes()).hexdigest()

            def run(key):
                return subprocess.run([sys.executable, '-I', '-S', '-B', exchange, '--pq-spool', '4096',
                                       source, out, executable, binary, key, lock], capture_output=True, timeout=7)

            failed = run('0' * 64)
            self.assertEqual((failed.returncode, failed.stdout), (10, b''))
            self.assertFalse(out.exists())
            success = run(dependencies)
            self.assertEqual((success.returncode, success.stdout), (0, b''))
            self.assertEqual(out.read_bytes(), source.read_bytes())


if __name__ == '__main__':
    unittest.main()
