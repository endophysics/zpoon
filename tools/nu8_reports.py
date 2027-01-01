"""NU8 report-v1 outcome validation and capture compatibility."""
from report_transport import (FRAME_BYTES, HEX, LEGACY_FRAME_BYTES, LEGACY_TOTAL_BYTES, PAYLOAD_BYTES,
                              UNBOUND_REQUEST, ProtocolError, Report, ReportFile, SpoolArray,
                              array, canonical_sha, decode_frame, identical, iter_wire, logical_file, nat,
                              read_report, require, IncompleteReport as _IncompleteReport, WorkerExit as _WorkerExit)

PROTOCOL = 'nu8-report-v1'


def _commitment(outcome):
    if outcome is None:
        return None
    # Old selector `checked` frames could be successful detachments whose
    # producer reported false. Without the operation, don't infer rollback.
    if len(outcome['owner']) == 3:
        if outcome['status'] == 'checked' and 'operation' not in outcome:
            return None
    elif outcome['status'] == 'ok' and outcome['progress'] == 0:
        # A successful detach-only switch and an observation both have zero
        # progress. The command, not the chunk stream, distinguishes them.
        return None
    return outcome['committed']


class IncompleteReport(_IncompleteReport):
    label = 'NU8'

    def __init__(self, invocation, outcome, error, *, commitment=UNBOUND_REQUEST):
        super().__init__(invocation, outcome, error, commitment=_commitment(outcome) if commitment is UNBOUND_REQUEST else commitment)


class WorkerExit(_WorkerExit):
    label = 'NU8'

    def __init__(self, outcome, error, *, commitment=UNBOUND_REQUEST):
        super().__init__(outcome, error, commitment=_commitment(outcome) if commitment is UNBOUND_REQUEST else commitment)


def check_acceptance_outcome(outcome, request=UNBOUND_REQUEST):
    """Check a framed acceptance acknowledgement against its logical command.

    Omit `request` to check facts available from the frame alone. Pass `None`
    for startup, or pass the submitted logical command (not its staging parts).
    The return value is the publication advice supported by that evidence.
    """
    require(outcome is not None and len(outcome['owner']) == 2, 'expected a framed acceptance outcome')
    status, progress, committed = (outcome[k] for k in ('status', 'progress', 'committed'))
    if status != 'ok':
        require(not committed, 'contradictory acceptance publication outcome')
        if status in ('initialized', 'cancelled'):
            require(progress == 0, 'unexpected progress without an acceptance attempt')
    elif progress:
        require(committed, 'contradictory acceptance publication outcome')

    if request is UNBOUND_REQUEST:
        return _commitment(outcome)
    session, generation = outcome['owner']
    if request is None:
        require(status == 'initialized' and generation == 0, 'invalid acceptance startup outcome')
        return False
    require(status != 'initialized', 'initialization does not answer an acceptance command')
    if status != 'ok':
        # Failed or stale work can retain a charged progress prefix or keep the
        # server's owner instead of the foreign owner supplied by the request.
        return False

    require(isinstance(request, dict), 'invalid successful acceptance command')
    op, issued = request.get('op'), request.get('generation')
    require(identical(request.get('session'), session) and nat(issued), 'acceptance command owner mismatch')
    if op == 'switch':
        blocks, detach = request.get('blocks'), request.get('detach')
        require(array(blocks) and array(detach), 'invalid successful acceptance switch request')
        reached, advance, installs = len(blocks), max(1, len(blocks)), bool(blocks or detach)
    elif op == 'resume':
        reached, advance, installs = 1, 1, True
    else:
        require(op in ('prepare', 'observe', 'batchMode'), 'unknown successful acceptance command')
        reached, advance, installs = 0, int(op == 'batchMode'), False
    require(progress == reached and generation == issued + advance, 'acceptance command progress or owner mismatch')
    require(committed == installs, 'contradictory acceptance publication for ' + op)
    return committed


_STARTUP = frozenset(('executionProfile', 'joinSplitSignatureDeployment', 'shaMode', 'blakeMode',
                      'sproutPhgrMode', 'historicalLocalWork', 'historicalLocalPhgr'))


def _execution(body, deployment, opening):
    """Bind every spooled attempt to the selection announced before the first command."""
    if _STARTUP.intersection(body):
        mode, sdk = body.get('executionProfile'), body.get('joinSplitSignatureDeployment')
        require(opening and mode in ('local', 'hybrid') and sdk in ('modern', 'legacy')
                and body.get('shaMode') == body.get('blakeMode') == 'local', 'NU8 startup selection')
        if mode == 'local':
            require(body.get('sproutPhgrMode') == 'local' and nat(body.get('historicalLocalPhgr')),
                    'missing local PHGR authority')
        else:
            require('sproutPhgrMode' not in body and 'historicalLocalPhgr' not in body,
                    'hybrid startup claimed local PHGR')
        work = body.get('historicalLocalWork')
        require(isinstance(work, dict) and all(type(work.get(k)) is str and len(work[k]) == 64
                and HEX.fullmatch(work[k]) for k in ('genesisTip', 'genesisRawSha256'))
                and all(nat(work.get(k)) for k in ('header', 'scriptInputs', 'saplingRecovered',
                        'orchardRecovered', 'ironwoodRecovered', 'sproutGroth16')), 'NU8 startup local work')
        deployment = mode, sdk
    attempts = body.get('attempts', [])
    require(array(attempts), 'NU8 attempt inventory')
    for row in attempts:
        require(isinstance(row, dict), 'NU8 attempt record')
        if deployment is None:
            require('execution' not in row and 'signatureDeployment' not in row, 'unannounced NU8 selection')
            continue
        require((row.get('execution'), row.get('signatureDeployment')) == deployment,
                'changed NU8 execution selection')
        if 'externalJobs' in row or 'receiptKinds' in row:
            kinds, jobs = row.get('receiptKinds'), row.get('externalJobs')
            require('externalOperations' not in row and array(kinds) and array(jobs), 'historical inventory')
            external = iter(jobs)
            for kind in kinds:
                require(nat(kind) and kind <= 19, 'invalid historical job kind')
                if deployment[0] == 'hybrid' and kind == 3:
                    require(identical(next(external, None), kind), 'missing historical PHGR job')
            require(next(external, UNBOUND_REQUEST) is UNBOUND_REQUEST, 'surplus historical job')
        elif 'externalOperations' in row:
            require(identical(row['externalOperations'], []), 'external modern operation')
        else:
            require(row.get('status') != 'ok', 'missing successful NU8 attempt inventory')
    return deployment


class ReportReader:
    def __init__(self, *, frame_bytes=FRAME_BYTES):
        require(nat(frame_bytes) and frame_bytes > 0, 'report frame resource must be positive')
        self.frame_bytes = frame_bytes
        self.invocation = 0
        self.session = None
        self.streamed = None
        self.deployment = None

    def take(self, first, read_frame, *, raw=None, acceptance_request=UNBOUND_REQUEST):
        row, volume = first
        version = row.get('protocol') if isinstance(row, dict) else None
        if isinstance(version, str) and version.startswith('nu8-report-'):
            require(version == PROTOCOL, 'unsupported NU8 report protocol')
        streamed = version == PROTOCOL
        require(self.streamed is None or streamed == self.streamed, 'changed NU8 report protocol mid-session')
        self.streamed = streamed
        if not streamed:
            require(acceptance_request is UNBOUND_REQUEST, 'acceptance command requires framed output')
            return Report(row, volume, logical=raw)
        outcome = None
        commitment = None
        try:
            def check(value, size, event, fields):
                require(isinstance(value, dict) and set(value) == {'protocol', 'event', 'invocation', *fields}
                        and value['protocol'] == PROTOCOL and value['event'] == event
                        and nat(value['invocation']) and value['invocation'] == self.invocation
                        and size <= self.frame_bytes, f'invalid NU8 {event} frame or invocation')

            operation_fields = ('operation',) if 'operation' in row else ()
            check(row, volume, 'outcome', ('owner', 'status', 'progress', 'committed', *operation_fields))
            require(type(row['owner']) is list and len(row['owner']) in (2, 3) and all(map(nat, row['owner']))
                    and type(row['status']) is str and nat(row['progress']) and type(row['committed']) is bool,
                    'invalid NU8 outcome')
            owner = row['owner']
            require(self.session is None or self.session == (owner[0], len(owner)), 'changed NU8 session owner')
            # Retain the checked owner even if the outcome contradicts itself,
            # but withhold publication advice until the outcome is consistent.
            outcome = dict(row, committed=None)
            operation = row.get('operation')
            status = row['status']
            if operation_fields:
                require(len(owner) == 3 and operation in ('detach', 'publish'),
                        'unknown selector publication operation')
            if len(owner) == 3:
                published = status == 'published'
                if operation == 'detach':
                    require(not published and row['progress'] == 0, 'invalid selector detach outcome')
                elif operation == 'publish':
                    require(status != 'checked', 'invalid selector publish outcome')
                require(row['committed'] == (published or (operation == 'detach' and status == 'checked')),
                        'contradictory selector publication outcome')
                require(acceptance_request is UNBOUND_REQUEST, 'acceptance command received a selector outcome')
                commitment = _commitment(row)
            else:
                commitment = check_acceptance_outcome(row, acceptance_request)
            outcome = row
            body, high, owned, volume = read_report(read_frame, check, volume)
            logical_owner = body.get('owner') if len(owner) == 3 else [body.get('session'), body.get('generation')]
            if not (identical(logical_owner, owner) and body.get('status') == outcome['status']
                    and identical(body.get('progress'), outcome['progress'])
                    and ('operation' in body) == bool(operation_fields) and body.get('operation') == operation):
                owned.close()
                commitment = None
                raise ProtocolError('NU8 report outcome/body mismatch')
            try:
                self.deployment = _execution(body, self.deployment, self.invocation == 0)
            except ProtocolError:
                owned.close()
                raise
        except (OSError, ValueError, RecursionError) as exc:
            raise IncompleteReport(self.invocation, outcome, exc, commitment=commitment) from exc
        self.session = owner[0], len(owner)
        self.invocation += 1
        return Report(body, volume, outcome, high, owned, commitment)


def captured(stream, *, frame_bytes=FRAME_BYTES, legacy_limit=LEGACY_TOTAL_BYTES, allow_legacy=True):
    """Read exact physical report evidence, or its explicitly bounded legacy form."""
    reader = ReportReader(frame_bytes=frame_bytes)
    legacy_bytes = 0

    def frame():
        raw = stream.readline(frame_bytes + 1)
        require(len(raw) <= frame_bytes, 'NU8 physical frame too large')
        return decode_frame(raw)

    while True:
        bound = (frame_bytes if reader.streamed or not allow_legacy else LEGACY_FRAME_BYTES if reader.streamed is False
                 else max(frame_bytes, LEGACY_FRAME_BYTES))
        raw = stream.readline(bound + 1)
        if not raw:
            return
        require(len(raw) <= bound, 'worker frame too large')
        report = reader.take(decode_frame(raw), frame, raw=raw)
        if report.outcome is None:
            require(allow_legacy, 'expected framed NU8 report, not a legacy logical line')
            require(report.wire_bytes <= LEGACY_FRAME_BYTES, 'legacy output frame too large')
            legacy_bytes += report.wire_bytes
            require(legacy_limit is None or legacy_bytes <= legacy_limit, 'legacy output limit exceeded')
        yield report


def report_file(path, *, frame_bytes=FRAME_BYTES):
    with path.open('rb') as stream:
        yield from captured(stream, frame_bytes=frame_bytes)


