"""Read historical-report-v1 without collecting physical frames or logical history."""
from hashlib import sha256
import re
from typing import NamedTuple

from joinsplit_reference import BRANCHES, branch_at, transaction
from mixed_block_reference import original_transactions
from report_transport import (FRAME_BYTES, READ_BYTES, UNBOUND_REQUEST, IncompleteReport, ProtocolError,
                              cause_schema, check_historical_cause, loads,
                              Report, WorkerExit, array, decode_frame, identical, iter_wire, nat, read_report, require)

PROTOCOL = 'historical-report-v1'
REPORT_FIELDS = {'attempts', 'diagnostics', 'publication', 'causeSchema'}
SINGLE_CHECK = ('advance', 'resume', 'deliver')
LIVE_COMPLETION = ('resume', 'deliver')
SUBMISSION = ('prepare', *LIVE_COMPLETION)
REPLACEMENT = ('switch', 'switchCommit', 'trial')
REPLAY = (*SINGLE_CHECK, *REPLACEMENT)
STAGE_MEMBER = ('switchAppend', 'switchCommit', 'switchAbort')
SELECTION = {
    'workOpen': ('checked', 'wrongContext'),
    'workAnnounce': ('announced',),
    'workPolicy': ('checked',),
    'workReceive': ('pending', 'duplicate', 'unknownParent', 'unsupported', 'wrongContext'),
    'workRewind': ('checked', 'unknownParent', 'activeExcluded', 'missingAnchor', 'outsideAnchor',
                   'pruned', 'horizon', 'wrongContext', 'mismatch'),
    'workPlan': ('checked', 'empty', 'activeExcluded'),
    'workCheck': ('checked', 'duplicate', 'unknownParent', 'pending', 'rejected', 'timeDeferred', 'unsupported'),
    'workPublish': ('published', 'mismatch', 'unknownParent', 'rejected', 'timeDeferred', 'unsupported'),
}
PASSIVE = ('reportStatus', 'witness', 'witnessSource', 'seedAudit')
OPERATIONS = frozenset((*PASSIVE, *REPLACEMENT, *STAGE_MEMBER, *SUBMISSION, *SINGLE_CHECK, *SELECTION,
                        'snapshot', 'switchBegin', 'detach'))


class ReportDeliveryFailure(IncompleteReport):
    """The worker explicitly reported failure delivering its logical report."""


class CaptureFailure(IncompleteReport):
    """The report is complete and validated, but the consumer's capture failed."""

    def __init__(self, report, error):
        self.report = report
        super().__init__(report.outcome['invocation'], report.outcome, f'local capture failed: {error}',
                         commitment=report.commitment)


def checked_attempts(body):
    """Visit checked occurrences of a validated report, including private work."""
    return (row for row in body['attempts'] if row.get('kind') == 'attempt' and row['status'] == 'checked')


def _check_commitment(outcome, request, stage, before_height, height=None):
    """Only trust a commitment bit once the outcome is possible for this command."""
    op = outcome.get('operation')
    owner = outcome['owner']
    status, progress = outcome['status'], outcome['progress']
    if op is None:
        require(status in ('initialized', 'refused', 'blocked', 'report'), 'missing historical operation')
    elif op in SELECTION and len(owner) == 2:
        require(status in ('stale', 'blocked', 'report', *SELECTION[op]), 'invalid historical selection outcome')
    else:
        require(op in OPERATIONS and (status in ('ok', 'refused', 'report')
                or (len(owner) == 2 and status in ('stale', 'blocked'))), 'invalid historical operation outcome')
        require(status != 'ok' or op not in SELECTION, 'invalid historical selection outcome')
    if op in SINGLE_CHECK:
        require(progress <= 1 and (status != 'ok' or progress == 1) and (status != 'refused' or progress == 0),
                'invalid historical single-check outcome')
    require(not progress or (op in REPLAY and status in ('ok', 'refused', 'report'))
            or (op == 'workPublish' and len(owner) == 2 and status != 'stale'), 'unexpected historical progress')

    blocks = undo = None
    if op == 'switchCommit' and stage is not None:
        blocks, undo = stage['blockCount'], stage['undoCount']
        if status == 'ok':
            require(stage['next'] == blocks + undo, 'historical commit skipped staged input')
    if isinstance(request, dict):
        scoped = op is not None and op not in (*PASSIVE, 'snapshot')
        successful = (status == 'ok' or (op in SELECTION and status not in ('stale', 'blocked', 'refused', 'report')))
        if scoped and (successful or progress):
            require(identical(request.get('generation'), owner[0]), 'wrong historical request generation')
            if op in SELECTION:
                require(identical(request.get('revision'), owner[1]), 'wrong historical request revision')
        if op in STAGE_MEMBER and status == 'ok':
            require(stage is not None, 'missing historical staging owner')
            require(identical(request.get('owner'), owner), 'wrong historical request owner')
        if op == 'workPublish' and (successful or progress):
            require(identical(request.get('owner'), owner), 'wrong historical request owner')
        if status == 'ok' and op in LIVE_COMPLETION:
            completion = request.get('completion')
            require(isinstance(completion, dict) and identical(completion.get('owner'), owner[0]),
                    'wrong historical completion owner')
        if op in SINGLE_CHECK or op in ('detach', 'switch', 'trial'):
            sent = request.get('blocks')
            if isinstance(sent, list):
                blocks = len(sent)
            if status == 'ok' and op in (*SINGLE_CHECK, 'detach'):
                require(blocks == int(op == 'advance'), 'invalid historical single-check request')
            if op in ('detach', 'switch', 'trial') and isinstance(request.get('undo'), list):
                if status == 'ok':
                    require(all(map(nat, request['undo'])), 'invalid historical undo handle')
                undo = len(request['undo'])
        if op == 'workPublish' and nat(request.get('budget')):
            require(progress <= request['budget'], 'historical replay exceeds its budget')
        if status == 'ok' and op in (*REPLACEMENT, 'detach'):
            require(blocks is not None and undo is not None, 'missing historical replacement extent')

    if blocks is not None and op in REPLACEMENT:
        require(progress <= blocks and (status != 'ok' or progress == blocks)
                and (status != 'refused' or not progress or progress < blocks),
                'historical replacement progress differs from its block count')
    if status == 'ok' and before_height is not None:
        if undo is not None:
            require(undo <= before_height, 'historical rewind exceeds its installed height')
        if height is not None and (undo is not None or op in SINGLE_CHECK):
            require(height == before_height - (undo or 0) + progress,
                    'historical replacement height differs from its input extent')
    if op == 'workPublish':
        expected = status == 'published'
    elif op in REPLAY and progress:
        expected = status == 'ok'
    elif op == 'workRewind' and status == 'checked':
        if height is None or before_height is None:
            return None
        require(height <= before_height, 'historical rewind increased its height')
        expected = height < before_height
    elif op in ('detach', 'switch', 'switchCommit') and status == 'ok':
        if undo is None:
            return None
        expected = bool(undo)
    else:
        expected = False
    require(outcome['committed'] == expected, 'contradictory historical publication outcome')
    # A missing operation may legitimately report a malformed/oversize input,
    # but it cannot say what happened to the sent command without the body.
    return None if request is UNBOUND_REQUEST or (op is None and status != 'initialized') else expected


def _check_local_sites(attempt, job):
    mode, local = attempt['mode'], attempt['localAuthorization']
    require(isinstance(mode, dict) and type(mode.get('localSapling')) is bool
            and mode.get('action') in ('native', 'local-ironwood', 'compare-ironwood', 'local-action-authorization'),
            'unknown historical authorization mode')
    require(isinstance(local, dict) and local.keys() == {'sapling', 'action'},
            'missing historical local authorization')
    sapling, action = local['sapling'], local['action']
    require(array(sapling) if mode['localSapling'] else sapling is None, 'missing or unexpected local Sapling inventory')
    full = mode['action'] == 'local-action-authorization'
    if mode['action'] == 'native':
        require(action is None, 'unexpected local Action inventory')
    else:
        require(isinstance(action, dict) and action.keys() == {'fullCoverage', 'sites'}
                and identical(action['fullCoverage'], full) and array(action['sites']),
                'missing or mismatched local Action inventory')

    def check_sites(sites, pools):
        previous = (-1, -1)
        for site in sites:
            site_job = site.get('job') if isinstance(site, dict) else None
            require(isinstance(site_job, dict) and all(identical(site_job.get(k), job[k])
                    for k in ('height', 'parentHash', 'blockHash', 'profileSha256', 'rawSha256')),
                    'local authorization has a different block occurrence')
            tx, kind = site_job.get('txIndex'), site_job.get('kind')
            require(nat(tx) and nat(kind) and kind in pools and previous < (tx, kind),
                    'misordered or mismatched local authorization site')
            if kind != 6:
                require(site.get('pool') == pools[kind] and identical(site.get('txIndex'), tx)
                        and ('signaturePolicy' not in site if not full else
                             site.get('signaturePolicy') == 'local-redpallas'),
                        'mismatched local Action authorization site')
            previous = tx, kind

    if sapling is not None:
        check_sites(sapling, {6: 'sapling'})
    if action is not None:
        check_sites(action['sites'], {11: 'orchard', 15: 'ironwood'})


class _Deployment(NamedTuple):
    profile: str
    activations: dict
    signatures: str | None
    execution: str | None
    sdk: str | None

    def check_mode(self, mode):
        require(isinstance(mode, dict) and mode.get('executionProfile') == self.execution
                and mode.get('joinSplitSignatureDeployment') == self.sdk
                and mode.get('sproutPhgrMode') == ('local' if self.execution == 'local' else None),
                'historical execution or proof owner changed')
        if self.execution:
            require(mode.get('shaMode') == mode.get('blakeMode') == mode.get('sproutGroth16Mode') == 'local'
                    and mode.get('verdicts') == 'local', 'missing local historical producers')

    @classmethod
    def from_startup(cls, body):
        state = body.get('state')
        profile = state.get('profile') if isinstance(state, dict) else None
        consensus = profile.get('consensus') if isinstance(profile, dict) else None
        active = consensus.get('activations') if isinstance(consensus, dict) else None
        signatures = body.get('joinSplitSignatureMode')
        deployment = cls.configured(profile.get('profileSha256') if isinstance(profile, dict) else None,
                                    active, signatures, body.get('executionProfile'),
                                    body.get('joinSplitSignatureDeployment'))
        deployment.check_mode(body)
        return deployment

    @classmethod
    def configured(cls, digest, active, signatures, execution, sdk):
        require(isinstance(active, dict) and type(digest) is str
                and signatures in (None, 'local'), 'missing local historical genesis profile')
        # Retain only the schedule inputs. Earlier profiles can omit NU6.3.
        heights = {k: active[k] if k in ('overwinter', 'sapling', 'blossom', 'heartwood', 'canopy', 'nu5')
                   else active.get(k) for k, _ in BRANCHES}
        require(all(h is None or nat(h) for h in heights.values()), 'invalid historical activation')
        require((execution is None and sdk is None) or
                (execution in ('local', 'hybrid') and signatures == 'local' and sdk in ('modern', 'legacy')),
                'incomplete historical execution profile')
        require(sdk != 'legacy' or branch_at(heights, 0)[1] == 'pre-canopy', 'unsupported genesis signature authority')
        return cls(digest, heights, signatures, execution, sdk)


def _check_action_site(site, index, pool, actions):
    rows = site.get('rows') if site is not None else None
    require(site is not None and site['txIndex'] == index and site['pool'] == pool
            and identical(site.get('actionCount'), len(actions)) and array(rows) and len(rows) == len(actions),
            'missing or misbound Orchard/Ironwood Action inventory')
    for i, (row, action) in enumerate(zip(rows, actions)):
        require(isinstance(row, dict) and identical(row.get('ordinal'), i)
                and row.get('cv') == action.cv.hex() and row.get('nullifier') == action.nullifier.hex()
                and row.get('rk') == action.rk.hex() and row.get('cmx') == action.cmx.hex(),
                'different original Orchard/Ironwood Action')


class _Recovery(NamedTuple):
    count: int
    version: int
    layout: int
    branch: int
    raw: bytes
    start: int | None


def _source_jobs(attempt, deployment):
    """Yield coordinates and payload constraints, one original transaction at a time."""
    def active(name):
        start = deployment.activations[name]
        return start is not None and start <= attempt['height']

    sapling, history, orchard, ironwood = map(active, ('sapling', 'heartwood', 'nu5', 'nu6_3'))
    branch, revision = branch_at(deployment.activations, attempt['height'])
    require(deployment.sdk != 'legacy' or revision == 'pre-canopy', 'unsupported signature authority at checked era')
    local = attempt['localAuthorization']
    actions, proofs = iter(local['action']['sites']), iter(local['sapling'])
    has_joinsplits = False
    raw = bytes.fromhex(attempt['sourceHex'])
    yield (0, 0, 0), raw[36:68][::-1].hex()
    for index, tx in enumerate(original_transactions(raw)):
        layout = tx['scriptVersion']
        require(tx.get('consensusBranchId', branch) == branch, 'wrong original transaction branch')
        if index == 0:
            if 'orchard' in tx:
                require(layout == 5 and orchard and not ironwood, 'ineligible local Orchard coinbase recovery')
            if 'ironwood' in tx:
                require(layout == 6 and ironwood, 'ineligible local Ironwood coinbase recovery')
        yield (1, index, 0), (layout, branch, len(tx['inputs']) if index else 0)
        if tx['joinSplits']:
            has_joinsplits = True
            require(layout == (4 if sapling else 3 if active('overwinter') else 2),
                    'wrong JoinSplit grammar for the original era')
            if deployment.execution:
                start, stop = tx['joinSplitSpan']
                calls = transaction(raw[start:stop], layout, branch, revision)
                require(len(calls['statements']) == len(tx['joinSplits']), 'different JoinSplit inventory')
                yield (2, index, 0), calls['signature']
                for j, statement in enumerate(calls['statements']):
                    yield (5 if sapling else 3, index, j), statement['observation']
            else:
                yield (2, index, 0), None
                for j in range(len(tx['joinSplits'])):
                    yield (5 if sapling else 3, index, j), None
        if tx['saplingSpends'] or tx['saplingCommitments']:
            site = next(proofs, None)
            require(site is not None and site['job']['txIndex'] == index, 'missing local Sapling occurrence')
            if index == 0:
                require(history and not tx['saplingSpends'], 'ineligible local Sapling coinbase recovery')
                yield (10, 0, 0), _Recovery(len(tx['saplingCommitments']), 2 if active('canopy') else 1,
                                             layout, branch, raw, tx.get('saplingStart'))
        for pool, kind in (('orchard', 14), ('ironwood', 17)):
            if pool in tx:
                original = tx[pool]['wireActions']
                _check_action_site(next(actions, None), index, pool, original)
                if index == 0:
                    yield (kind, 0, 0), _Recovery(len(original), 2 if kind == 14 else 3, layout, branch,
                                                   raw, tx[pool].get('actionsStart'))
    require(next(actions, None) is None and next(proofs, None) is None, 'surplus local authorization occurrence')
    if has_joinsplits:
        yield (8, 0, 0), None
    yield (4, 0, 0), None
    if sapling:
        yield (7, 0, 0), None
    if orchard:
        yield (12, 0, 0), None
    if ironwood:
        yield (16, 0, 0), None
    if orchard:
        yield (13, 0, 0), raw[68:100][::-1].hex()
    if history:
        yield (9, 0, 0), None


def _check_recovery(row, header, kind, expected):
    count, version, layout, branch, raw, start = expected
    has_notes = layout != 4
    outputs = row.get('recoveredOutputs')
    field = {10: 'saplingRecovery', 14: 'orchardPlaintexts', 17: 'ironwoodRecovery'}[kind]
    notes = row.get(field)
    require(identical(row['job'], header | {'kind': kind}) and array(outputs) and len(outputs) == count
            and (array(notes) and len(notes) == count if has_notes else field not in row),
            'missing or misbound local recovery inventory')
    # V4 Sapling carries only the payout; modern receipts also carry plaintext.
    traces = iter(notes) if has_notes else None
    for i, output in enumerate(outputs):
        require(isinstance(output, dict) and identical(output.get('outputIndex'), i)
                and identical(output.get('plaintextVersion'), version) and type(output.get('recipient')) is str
                and re.fullmatch('[0-9a-f]{86}', output['recipient'])
                and nat(output.get('value')) and output['value'] < 2**64, 'misbound local recovery output')
        if traces is None:
            continue
        note = next(traces)
        if kind != 14:
            require(isinstance(note, dict) and note.get('rawSha256') == header['rawSha256']
                    and identical(note.get('branchId'), branch) and array(note.get('calls'))
                    and identical(note.get('outputIndex' if kind == 10 else 'actionIndex'), i),
                    'misbound local recovery trace')
            width = 756 if kind == 10 else 820
            at = start + i * width
            if kind == 10:
                require(identical(note.get('format'), layout) and identical(note.get('start'), at),
                        'misbound Sapling recovery span')
            require(note.get('output' if kind == 10 else 'action') == memoryview(raw)[at:at + width].hex(),
                    'different original recovery bytes')
            note = note.get('sdkPlaintext')
        require(type(note) is str and len(note) == 1128 and re.fullmatch('[0-9a-f]+', note)
                and note[:2] == f'{version:02x}' and output['recipient'][:22] == note[2:24]
                and output['value'].to_bytes(8, 'little').hex() == note[24:40], 'misbound local recovery plaintext')


def _sent_receipt(receipt):
    # The job decoder defaults omitted frontiers to empty, and the reporter
    # omits empty ones. No other change to a supplied receipt is implicit.
    job = receipt.get('job') if isinstance(receipt, dict) else None
    optional = ('orchardFrontier', 'ironwoodFrontier')
    if isinstance(job, dict) and any(job.get(k) == '' for k in optional):
        return receipt | {'job': {k: v for k, v in job.items() if k not in optional or v != ''}}
    return receipt


def _check_direct_input(attempt, request, ordinal):
    op = attempt.get('operation')
    if op == 'workCheck':
        frame = request.get('block')
    elif op in LIVE_COMPLETION:
        frame = request['completion']['response']
    else:
        blocks = request.get('blocks')
        require(array(blocks) and ordinal < len(blocks), 'missing historical candidate')
        frame = blocks[ordinal]
    require(isinstance(frame, dict) and isinstance(frame.get('request'), dict)
            and identical(frame.get('receivedAt'), attempt['receivedAt'])
            and frame['request'].get('sourceHex') == attempt['sourceHex']
            and isinstance(frame.get('finalize'), dict), 'historical input differs from transmitted candidate')
    sent, supplied = frame['finalize'].get('receipts'), attempt['supplied']
    require(array(sent) and len(sent) == len(supplied)
            and all(identical(_sent_receipt(a), b) for a, b in zip(sent, supplied)),
            'historical input differs from transmitted receipts')


_TRACE_OWNERS = {'scriptExecution': 1, 'saplingRecovery': 10, 'orchardPlaintexts': 14, 'ironwoodRecovery': 17,
                 'blockCommitment': 13, 'sproutSignature': 2}


def _check_local_schedule(attempt, header, deployment):
    mode = attempt['mode']
    if deployment is None and 'verdicts' not in mode and 'orchardRecovery' not in mode:
        return
    require(deployment is not None and deployment.profile == attempt['profileSha256'],
            'missing or mismatched local historical deployment')
    require(all(mode.get(k) == 'local' for k in ('verdicts', 'treeOperations', 'coinbaseRecovery',
                                                  'orchardRecovery', 'sproutGroth16Mode', 'hash'))
            and mode['localSapling'] and mode.get('localSprout') is True
            and mode['action'] == 'local-action-authorization' and mode.get('script') == 'combined',
            'inconsistent local historical profile')
    # The publication checker enters with the installed inventory. Its replay
    # adapter removes local rows internally. Every fresh entry has wire rows only.
    replay = attempt.get('operation') == 'workPublish'
    external = () if deployment.execution == 'local' else (3,) if deployment.signatures == 'local' else (2, 3)
    supplied = iter(attempt['supplied'])
    expected = _source_jobs(attempt, deployment)
    for row in attempt['normalized']:
        job = row.get('job') if isinstance(row, dict) else None
        require(isinstance(job, dict) and row.get('ok') is True and row.get('code') == 'ok' and nat(job.get('kind'))
                and all(identical(job.get(k), header[k]) for k in
                        ('height', 'parentHash', 'blockHash', 'profileSha256', 'rawSha256')),
                'local historical row has a different block occurrence or result')
        kind = job['kind']
        coords, payload = next(expected, (None, None))
        require(identical((kind, job.get('txIndex'), job.get('joinSplitIndex')), coords),
                'wrong original Script, recovery or commitment job schedule')
        if replay or kind in external:
            require(identical(next(supplied, None), row), 'missing or different historical input job')
        outputs = row.get('recoveredOutputs')
        require(all(field not in row or kind == owner for field, owner in _TRACE_OWNERS.items())
                and ('sproutProof' not in row or kind in (3, 5))
                and (kind in (10, 14, 17) or 'recoveredOutputs' not in row or (array(outputs) and not len(outputs))),
                'unexpected local evidence on a different job')
        if kind == 0:
            require(row.get('merkleRoot') == payload and row.get('mutated') is False,
                    'missing or different local transaction root')
        elif kind == 1:
            trace = row.get('scriptExecution')
            layout, branch, spends = payload
            require(isinstance(trace, dict) and identical(trace.get('job'), job) and array(trace.get('inputs'))
                    and identical(trace.get('version'), layout) and identical(trace.get('branch'), branch)
                    and array(job.get('previousOutputs')) and len(trace['inputs']) == len(job['previousOutputs']) == spends
                    and all(isinstance(item, dict) and identical(item.get('inputIndex'), i)
                            and array(item.get('events')) and array(item.get('sha256d'))
                            for i, item in enumerate(trace['inputs'])), 'missing or misbound local Script execution')
        elif kind in (2, 3, 5) and deployment.execution:
            field = 'sproutSignature' if kind == 2 else 'sproutProof'
            require(identical(row.get(field), payload) and identical(row.get('proofs'), 0 if kind == 2 else 1),
                    'missing or misbound original JoinSplit operation')
        elif kind == 13:
            require(row.get('blockCommitment') == payload, 'missing or different local block commitment')
        elif kind in (10, 14, 17):
            _check_recovery(row, header, kind, payload)
    require(next(expected, None) is None, 'incomplete original Script, recovery or commitment job schedule')
    require(next(supplied, UNBOUND_REQUEST) is UNBOUND_REQUEST, 'surplus historical input job')


def _source_sha256(source_hex):
    digest = sha256()
    for offset in range(0, len(source_hex), READ_BYTES):
        digest.update(bytes.fromhex(source_hex[offset:offset + READ_BYTES]))
    return digest.hexdigest()


def _receipt_digest(rows, *, sent=False):
    """Hash one ordered JSONL stream, including all attachments, without copying a report."""
    digest = sha256()
    for row in rows:
        for chunk in iter_wire(_sent_receipt(row) if sent else row):
            digest.update(chunk)
    return digest.digest()


class _Candidate(NamedTuple):
    source: str
    time: int
    receipts: bytes

    @classmethod
    def staged(cls, frame):
        require(isinstance(frame, dict) and isinstance(frame.get('request'), dict)
                and isinstance(frame['request'].get('sourceHex'), str) and nat(frame.get('receivedAt'))
                and isinstance(frame.get('finalize'), dict) and array(frame['finalize'].get('receipts')),
                'missing historical staged candidate')
        return cls(_source_sha256(frame['request']['sourceHex']), frame['receivedAt'],
                   _receipt_digest(frame['finalize']['receipts'], sent=True))


class _Tip(NamedTuple):
    parent: int
    depth: int
    candidate: _Candidate | None


class _Bindings:
    """Only live staged blocks and the selection book's per-rank identities, never decoded history."""

    def __init__(self):
        self.staged = []
        self.pending = {}
        self.tips = {0: _Tip(0, 0, None)}
        self.active = 0

    def replacement(self, rank):
        require(nat(rank) and rank in self.tips, 'unknown historical replay rank')
        # A rank uniquely identifies (parent, original bytes). Follow both
        # parent chains to the common prefix, including after a rewind.
        current = self.active
        suffix = []
        while current != rank:
            tip = self.tips[rank]
            if self.tips[current].depth > tip.depth:
                current = self.tips[current].parent
            else:
                suffix.append(tip.candidate)
                rank = tip.parent
        suffix.reverse()
        return suffix

    def check_notice(self, rank, source, time):
        require(nat(rank) and rank in self.pending, 'missing historical reception')
        parent, digest, received = self.pending[rank]
        require(parent in self.tips and digest == source and received <= time < 2**64,
                'different historical reception')
        return parent

    def record(self, op, body, request, stage, checked_tip):
        status, rank = body['status'], body.get('rank')
        if stage is None or (op == 'switchBegin' and status == 'ok'):
            self.staged.clear()
        if op == 'switchAppend' and status == 'ok' and 'block' in request:
            self.staged.append(_Candidate.staged(request['block']))
        if op == 'workReceive' and status == 'pending':
            parent, time = request.get('parent'), request.get('receivedAt')
            require(nat(rank) and rank == len(self.pending) + len(self.tips)
                    and nat(parent) and parent < rank and nat(time) and type(request.get('sourceHex')) is str,
                    'invalid historical reception')
            self.pending[rank] = parent, _source_sha256(request['sourceHex']), time
        elif op == 'workCheck' and status == 'checked':
            require(checked_tip is not None, 'missing historical checked tip')
            self.tips[rank] = checked_tip
            del self.pending[rank]
        elif (op == 'workPublish' and status == 'published') or (op == 'workRewind' and status == 'checked'):
            require(nat(rank) and rank in self.tips, 'unknown historical selected rank')
            self.active = rank


def _check_evidence(body, outcome, request, planned, deployment, bindings):
    owner = outcome['owner']
    before = owner[0]
    op, status = outcome.get('operation'), outcome['status']
    progress = outcome['progress']
    retired = body['generation'] - before
    require(retired >= 0, 'historical generation went backwards')
    checked = 0
    last_tip = last_height = decision = selected = refusal = submission = None
    failed_cause = None
    torn = False
    checked_tip = expected = None
    rank = body.get('rank')
    if bindings is not None:
        if op == 'switchCommit':
            expected = bindings.staged
        elif op == 'workPublish' and (rank is not None or progress or status in ('published', 'mismatch')):
            require(identical(planned, (owner, rank)), 'missing or different historical replay plan')
            expected = bindings.replacement(rank)
    for i, row in enumerate(body['attempts']):
        require(isinstance(row, dict) and decision is None and not torn, 'misordered historical attempt evidence')
        if row == {'incomplete': 'spool'}:
            require(not outcome['committed'] and body['status'] == 'report', 'torn historical publication evidence')
            torn = True
            continue
        require(all(identical(row.get(k), outcome.get(k)) for k in ('invocation', 'owner', 'operation')),
                'historical attempt evidence has a different command owner')
        kind = row.get('kind')
        if kind == 'submission':
            require(i == 0 and op in SUBMISSION, 'misordered historical submission')
            submission = row
        elif kind == 'attempt':
            failed_cause = check_historical_cause(
                row, 'causeSchema' in body and row.get('status') == 'refused', row.get('reason'))
            require(op in (*REPLAY, 'workCheck', 'workPublish') and refusal is None
                    and identical(row.get('generation'), before + checked)
                    and nat(row.get('height')) and type(row.get('parent')) is str
                    and type(row.get('profileSha256')) is str and type(row.get('sourceHex')) is str
                    and nat(row.get('receivedAt')) and array(row.get('supplied')),
                    'invalid historical attempt occurrence')
            require(last_tip is None or (row['parent'] == last_tip and row['height'] == last_height + 1),
                    'historical attempts do not extend the same private path')
            require('localAuthorization' in row, 'missing historical local authorization')
            if deployment is not None:
                deployment.check_mode(row.get('mode'))
                require(row['mode'].get('joinSplitSignatures') == deployment.signatures,
                        'inconsistent local historical profile: signature owner changed')
            normalized = row.get('normalized')
            ordinal = checked
            source = _source_sha256(row['sourceHex']) if bindings is not None or row.get('status') == 'checked' else None
            if row.get('status') == 'checked':
                require(array(normalized) and len(normalized) > 0 and row.get('reason') == 'ok',
                        'missing normalized historical receipts')
                header = normalized[0]
                job = header.get('job') if isinstance(header, dict) else None
                require(isinstance(job, dict) and header.get('ok') is True and identical(job.get('kind'), 0)
                        and identical(job.get('height'), row['height']) and job.get('parentHash') == row['parent']
                        and job.get('profileSha256') == row['profileSha256']
                        and type(job.get('blockHash')) is str and type(job.get('rawSha256')) is str,
                        'historical receipts have a different block occurrence')
                require(source == job['rawSha256'], 'historical receipts have different original bytes')
                _check_local_sites(row, job)
                _check_local_schedule(row, job, deployment)
                checked += 1
                last_tip, last_height = job['blockHash'], row['height']
            else:
                require(row.get('status') == 'refused' and 'normalized' in row and normalized is None
                        and row['localAuthorization'] is None, 'refused historical attempt claims successful authorization')
                refusal = row.get('reason')
                require(type(refusal) is str and refusal and refusal != 'ok', 'missing historical refusal reason')
            if bindings is not None:
                if op in ('switchCommit', 'workPublish'):
                    require(expected is not None and ordinal < len(expected)
                            and expected[ordinal] == _Candidate(source, row['receivedAt'], _receipt_digest(row['supplied'])),
                            'different staged or selected historical candidate')
                else:
                    _check_direct_input(row, request, ordinal)
                    if op == 'workCheck':
                        parent = bindings.check_notice(rank, source, row['receivedAt'])
                        if normalized is not None:
                            candidate = _Candidate(source, row['receivedAt'], _receipt_digest(normalized))
                            checked_tip = _Tip(parent, bindings.tips[parent].depth + 1, candidate)
        else:
            require(kind == 'decision' and all(identical(row.get(k), outcome[k])
                    for k in ('status', 'progress', 'committed')), 'invalid historical publication decision')
            decision = row
            selected = row.get('selected')
            require(isinstance(selected, dict) and selected.keys() == {'invocation', 'generation', 'height', 'tip', 'head'}
                    and identical(selected['invocation'], outcome['invocation'])
                    and all(identical(selected[k], body[k]) for k in ('generation', 'height', 'tip'))
                    and nat(selected['height']) and type(selected['tip']) is str
                    and (selected['head'] is None or nat(selected['head']))
                    and ('head' not in body or identical(selected['head'], body['head'])),
                    'historical publication decision selects a different controller')
    if expected is not None and status in ('ok', 'published', 'mismatch'):
        require(checked == len(expected), 'incomplete staged or selected historical path')
    diag = body['diagnostics']
    require(torn == (status == 'report') and diag['dropped'] == int(torn)
            and diag['retainedBytes'] == diag['spoolBytes'], 'missing historical spool failure evidence')
    if op == 'workCheck':
        require(checked + (refusal is not None) <= 1, 'too many historical private checks')
    elif op in LIVE_COMPLETION and status == 'refused' and body.get('code') == 'stale':
        # The live-owner gate can withhold an already checked occurrence.
        require(checked <= 1 and progress == 0, 'invalid stale historical completion')
    else:
        require(checked == progress, 'historical progress does not match the checked attempts')
    if op in SUBMISSION:
        if status == 'ok' or checked or refusal is not None:
            require(submission is not None, 'missing historical submission')
        if submission is not None:
            if op in LIVE_COMPLETION:
                completion = request.get('completion') if isinstance(request, dict) else None
                token = submission.get('pendingOwner')
                require(nat(token) and (request is UNBOUND_REQUEST or (
                        isinstance(completion, dict) and identical(token, completion.get('owner')))),
                        'historical submission has a different completion owner')
            else:
                require('pendingOwner' in submission and submission['pendingOwner'] is None,
                        'historical preparation has a completion owner')

    selection = 'rank' in body or (op in SELECTION and len(owner) == 2)
    if selection:
        require(len(owner) == 2 and 'rank' in body and (body['rank'] is None or nat(body['rank']))
                and nat(body.get('revision')), 'missing historical selection rank or revision')
        rank, revision = body['rank'], body['revision']
        revised = status != 'report' and ((op == 'workCheck' and retired == 1)
                  or (op == 'workPolicy' and status == 'checked') or (op == 'workReceive' and status == 'pending'))
        require(revision == owner[1] + revised, 'wrong historical selection revision')
        if op in ('workCheck', 'workRewind') and rank is not None and isinstance(request, dict):
            require(identical(rank, request.get('rank')), 'wrong historical selection rank')
        if op == 'workPublish' and (retired or progress) and status != 'report':
            require(nat(rank) and (planned is None or identical((owner, rank), planned)),
                    'wrong historical publication rank')
        if op == 'workOpen' and status == 'checked':
            require(identical(rank, 0), 'wrong historical selection root rank')
        if op == 'workPlan' and status == 'checked':
            require(nat(rank), 'missing historical plan rank')
        if op == 'workCheck' and not torn:
            if retired:
                require(retired == 1 and nat(rank) and (checked == 1 if status == 'checked' else refusal is not None),
                        'missing historical private check or refusal')
                if refusal is not None:
                    require(isinstance(body.get('failure'), dict) and type(body['failure'].get('reason')) is str
                            and body['failure']['reason'], 'missing historical selection failure reason')
            else:
                require(status != 'checked' and not checked and refusal is None and (rank is None or 'failure' not in body),
                        'historical private check did not retire its owner')
        if op == 'workRewind' and status == 'checked':
            require(retired == 1 and nat(rank), 'invalid historical rewind count or rank')
        elif op not in ('workCheck', 'workPublish') and not torn:
            require(retired == 0, 'unexpected historical selection retirement')
        if op == 'workPublish' and not torn:
            if status in ('published', 'mismatch'):
                require(retired == max(progress, 1) and refusal is None, 'invalid historical replay cardinality')
            elif retired or progress:
                require(retired == progress + 1 and refusal is not None, 'missing historical replay refusal')
                if isinstance(request, dict) and identical(request.get('budget'), progress):
                    require((failed_cause['code'] == 'attempt-budget' if failed_cause is not None
                             else refusal == 'resource'), 'wrong historical replay budget refusal')
            else:
                require(refusal is None and (status == 'stale' or rank is None),
                        'historical replay refusal did not retire its owner')
        needs_decision = retired or revised or op == 'workPlan' or (op == 'workOpen' and status == 'checked')
        reason = refusal if op == 'workCheck' and refusal is not None else status
        if status == 'blocked' and op == 'workPlan' and 'failure' in body:
            reason = 'record'
        if decision is not None:
            require(all(identical(decision.get(k), body[k]) and k in decision for k in ('rank', 'revision')),
                    'historical selection decision has a different rank or revision')
    else:
        reason = body.get('code')
        needs_decision = retired or op in SUBMISSION
        if status == 'ok':
            expected_retirement = max(progress, 1) if op in (*REPLAY, 'detach') else 0
            require(retired == expected_retirement, 'wrong historical operation retirement count')
        if op in REPLAY and status == 'refused':
            # A preflight refusal can have the same retirement count as a
            # first checker refusal. Only require the row when distinguishable.
            preflight = ('stale', 'record', 'unavailable') if op in REPLACEMENT else ('stale', 'record')
            if op in LIVE_COMPLETION:
                preflight += ('receipt',)
            if progress or reason not in preflight:
                require(refusal is not None, 'missing historical replay refusal')
            if refusal is not None:
                require(refusal == reason and retired == progress + 1, 'wrong historical replay refusal reason or count')
        elif not torn:
            require(refusal is None, 'unexpected historical refusal evidence')
    require((decision is not None) == bool(needs_decision and not torn),
            'missing historical publication decision' if outcome['committed'] else
            'wrong historical decision count')
    if decision is not None:
        require(type(reason) is str and reason and decision.get('reason') == reason,
                'wrong historical decision reason')
    if outcome['committed']:
        require(refusal is None and identical(selected, body['publication']), 'missing historical publication decision')
        require(selected['generation'] == before + max(checked, 1), 'different historical publication generation')
        if checked:
            require((last_height, last_tip, before + checked) == (selected['height'], selected['tip'], selected['head']),
                    'historical publication differs from its final checked attempt')
    return checked_tip


class HistoricalReader:
    @classmethod
    def typed_sink(cls, profile_bytes, *, execution, sdk):
        """Consume a contiguous sink on a fresh typed handle, not a CLI startup.

        Use exactly the profile bytes and the local or hybrid authority passed
        to Config.ofProfile. No genesis acknowledgement is emitted by openGenesis.
        """
        doc = loads(profile_bytes)
        require(isinstance(doc, dict) and doc.get('schemaVersion') == 2 and 'profileSha256' not in doc
                and isinstance(doc.get('consensus'), dict) and execution in ('local', 'hybrid')
                and sdk in ('legacy', 'modern'), 'invalid typed historical configuration')
        reader = cls()
        reader.invocation = 1
        reader.height = reader.revision = 0
        reader.cause_schema = 1
        reader.deployment = _Deployment.configured(sha256(profile_bytes).hexdigest(),
                                                  doc['consensus'].get('activations'), 'local', execution, sdk)
        reader.bindings = _Bindings()
        return reader

    def __init__(self):
        self.invocation = self.generation = 0
        self.cause_schema = None
        self.height = None
        self.deployment = None
        self.bindings = None
        self.last = None
        self.interrupted = None
        self.stage = None
        self.revision = None
        self.planned = None
        self.delivery_warning = None

    @staticmethod
    def _frame(stream, save, *, optional=False):
        raw = stream.readline(FRAME_BYTES + 1)
        if save is not None and raw:
            save(raw)
        if optional and not raw:
            return None
        require(len(raw) <= FRAME_BYTES, 'historical physical frame too large')
        return decode_frame(raw)

    def _late_error(self, row):
        # A flush can fail after the peer received the full completion line.
        # Only an exact late acknowledgement of that report may precede the
        # next invocation or EOF; a different frame is not a delivery warning.
        if (self.last is None or self.last['invocation'] + 1 != self.invocation
                or not isinstance(row, dict) or row.get('event') != 'error' or type(row.get('message')) is not str
                or not identical(row, dict(self.last, event='error', message=row['message']))):
            return False
        require(self.delivery_warning is None or self.delivery_warning['invocation'] != self.last['invocation'],
                'duplicate historical delivery warning')
        self.delivery_warning = row
        return True

    def read(self, stream, request=UNBOUND_REQUEST, *, capture=None):
        """Read one expected invocation; request=None binds initialization."""
        outcome = commitment = capture_error = None
        invocation = self.invocation

        def save(raw):
            nonlocal capture_error
            if capture_error is None:
                try:
                    if capture.write(raw) != len(raw):
                        raise OSError('short historical capture write')
                except OSError as exc:
                    capture_error = exc

        def frame():
            return self._frame(stream, save if capture is not None else None)

        def check(value, size, event, fields):
            require(isinstance(value, dict) and value.keys() == {'protocol', 'event', 'invocation', *fields}
                    and value['protocol'] == PROTOCOL and value['event'] == event
                    and identical(value['invocation'], invocation) and size <= FRAME_BYTES,
                    f'invalid historical {event} frame or invocation')

        def acknowledge(value, size, event, fields=()):
            op_fields = ('operation',) if 'operation' in value else ()
            check(value, size, event, ('owner', 'status', 'progress', 'committed', *op_fields, *fields))
            owner = value['owner']
            require(type(owner) is list and len(owner) in (1, 2) and all(map(nat, owner))
                    and (owner[0] == self.generation if self.interrupted is None
                         else owner[0] >= self.generation) and type(value['status']) is str
                    and nat(value['progress']) and type(value['committed']) is bool
                    and (not op_fields or type(value['operation']) is str), 'invalid historical outcome')
            op = value.get('operation')
            if request is None:
                require(invocation == 0 and op is None and owner == [0] and value['status'] == 'initialized',
                        'invalid historical startup')
            else:
                require(value['status'] != 'initialized', 'unexpected historical startup')
                if request is not UNBOUND_REQUEST and op is not None:
                    require(op == request.get('op'), 'historical outcome answered a different operation')
            if op == 'switchBegin' and value['status'] == 'ok':
                require(owner == [owner[0], invocation], 'wrong staging begin owner')
            if self.stage is not None and op in STAGE_MEMBER:
                require(identical(owner, self.stage['owner']), 'wrong historical staging owner')
            if self.revision is not None:
                require(owner == [owner[0], self.revision], 'wrong historical selection revision')
            return _check_commitment(value, request, self.stage, self.height)

        def terminal(row, size):
            nonlocal commitment
            if isinstance(row, dict) and row.get('event') == 'error':
                commitment = None
                committed = acknowledge(row, size, 'error', ('message',))
                require(type(row['message']) is str, 'invalid historical delivery error')
                if outcome is not None and not all(identical(row.get(k), outcome.get(k)) for k in
                                                   ('owner', 'status', 'progress', 'committed', 'operation')):
                    commitment = None
                    raise ProtocolError('historical terminal/outcome mismatch')
                self.invocation += 1
                self.generation = row['owner'][0]
                self.interrupted = dict(row, committed=committed)
                self.height = self.stage = self.revision = self.planned = None
                raise ReportDeliveryFailure(invocation, row, row['message'], commitment=committed)

        try:
            row, volume = frame()
            if self._late_error(row):
                row, volume = frame()
            terminal(row, volume)
            require(isinstance(row, dict), 'historical outcome is not an object')
            commitment = acknowledge(row, volume, 'outcome')
            outcome = row
            body, high, owned, volume = read_report(frame, check, volume, terminal=terminal)
            try:
                require(nat(body.get('generation')) and body.get('status') == outcome['status']
                        and identical(body.get('progress'), outcome['progress']), 'historical outcome/body mismatch')
                if request is None:
                    require(body['status'] == 'initialized' and body['generation'] == 0, 'invalid historical genesis')
                _check_commitment(outcome, request, self.stage, self.height, body.get('height'))
                publication = body.get('publication')
                require('publication' in body and (publication is not None) == outcome['committed'],
                        'historical publication/outcome mismatch')
                if publication is not None:
                    require(isinstance(publication, dict) and set(publication) == {
                        'invocation', 'generation', 'height', 'tip', 'head'}
                        and identical(publication['invocation'], invocation)
                        and all(identical(publication[k], body[k]) for k in ('generation', 'height', 'tip'))
                        and (publication['head'] is None or nat(publication['head']))
                        and ('head' not in body or identical(publication['head'], body['head'])),
                        'historical publication has a different identity')
                require(array(body.get('attempts')) and 'diagnostics' in body, 'missing historical attempt evidence')
                # File-backed random access revisits an already validated capture
                # without reconstructing the session or retaining request objects.
                bindings = self.bindings if isinstance(request, dict) else None
                schema = cause_schema(body, self.cause_schema)
                checked_tip = _check_evidence(body, outcome, request, self.planned, self.deployment, bindings)
                stage = body.get('stage', self.stage)
                if 'stage' in body:
                    require(stage is None or (isinstance(stage, dict)
                            and stage.keys() == {'owner', 'next', 'blockCount', 'undoCount'}
                            and type(stage['owner']) is list and len(stage['owner']) == 2
                            and all(map(nat, stage['owner'])) and stage['owner'][0] == body['generation']
                            and all(nat(stage[k]) for k in ('next', 'blockCount', 'undoCount'))
                            and stage['next'] <= stage['blockCount'] + stage['undoCount']),
                            'invalid historical staging status')
                op = outcome.get('operation')
                if body['status'] == 'ok' and isinstance(request, dict):
                    if op == 'switchBegin':
                        expected = dict(owner=outcome['owner'], next=0,
                                        blockCount=request.get('blockCount'), undoCount=request.get('undoCount'))
                        require(stage is not None and identical(stage, expected), 'wrong historical staging extent')
                    elif op == 'switchAppend':
                        ordinal = self.stage['next']
                        kind = 'undo' if ordinal < self.stage['undoCount'] else 'block'
                        expected = dict(self.stage, next=ordinal + 1)
                        require(identical(request.get('ordinal'), ordinal) and kind in request and identical(stage, expected),
                                'wrong historical staging prefix')
                    elif op in ('switchCommit', 'switchAbort'):
                        require(stage is None and 'stage' in body, 'historical stage did not close')
                if (self.revision is not None or (outcome.get('operation') == 'workOpen' and body['status'] == 'checked')
                        or (outcome.get('operation') == 'reportStatus' and body.get('revision') is not None)):
                    if 'revision' in body:
                        require(nat(body['revision']), 'invalid historical selection revision')
                        self.revision = body['revision']
                if invocation == 0 and (body.get('verdicts') == 'local' or 'executionProfile' in body):
                    self.deployment = _Deployment.from_startup(body)
                    self.bindings = _Bindings()
                if bindings is not None:
                    bindings.record(op, body, request, stage, checked_tip)
                self.stage = stage
            except BaseException:
                owned.close()
                commitment = None
                raise
        except ReportDeliveryFailure:
            raise
        except (OSError, ValueError, RecursionError, KeyError) as exc:
            raise IncompleteReport(invocation, outcome, exc, commitment=commitment) from exc
        report = Report(body, volume, outcome, high, owned, outcome['committed'])
        self.invocation += 1
        self.cause_schema = schema
        self.generation = body['generation']
        if outcome.get('operation') == 'workPlan':
            self.planned = (outcome['owner'], body['rank']) if outcome['status'] == 'checked' else None
        elif outcome.get('operation') == 'workPublish' and (body.get('rank') is not None or outcome['status'] == 'report'):
            self.planned = None
        if outcome.get('operation') not in ('witness', 'witnessSource', 'seedAudit') and nat(body.get('height')):
            self.height = body['height']
        self.last = outcome
        self.interrupted = None
        if capture is not None and capture_error is None:
            try:
                capture.flush()
            except OSError as exc:
                capture_error = exc
        if capture_error is not None:
            raise CaptureFailure(report, capture_error) from capture_error
        return report

    def finish(self, stream, *, capture=None):
        late = None

        def save(raw):
            nonlocal late
            late = raw

        frame = self._frame(stream, save if capture is not None else None, optional=True)
        if frame is not None:
            require(self._late_error(frame[0]) and not stream.read(1), 'surplus historical replies')
            if capture is not None:
                try:
                    if capture.write(late) != len(late):
                        raise OSError('short historical capture write')
                    capture.flush()
                except OSError as exc:
                    raise IncompleteReport(self.last['invocation'], self.last, f'local capture failed: {exc}',
                                           commitment=self.last['committed']) from exc

    def exited(self, status):
        if status:
            if self.interrupted is not None:
                raise ReportDeliveryFailure(self.interrupted['invocation'], self.interrupted,
                                            f'worker exit {status}', commitment=self.interrupted['committed'])
            if self.last is None:
                raise IncompleteReport(self.invocation, None, f'worker exit {status}')
            raise WorkerExit(self.last, f'worker exit {status}', commitment=self.last['committed'])
