"""NU8 report-v1 outcome validation and capture compatibility."""
from hashlib import sha256
from report_transport import (FRAME_BYTES, HEX, LEGACY_FRAME_BYTES, LEGACY_TOTAL_BYTES, PAYLOAD_BYTES,
                              UNBOUND_REQUEST, ProtocolError, Report, ReportFile, SpoolArray,
                              cause_schema, check_cause, check_historical_cause,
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
                      'sproutPhgrMode', 'historicalLocalWork', 'historicalLocalPhgr',
                      'historicalExternalPhgr', 'historicalExternalJobs', 'executionProfileSha256', 'nu8Activation'))


def _digest(text):
    return type(text) is str and len(text) == 64 and HEX.fullmatch(text) is not None


def _job(job):
    return type(job) is list and len(job) == 3 and all(map(nat, job)) and job[0] <= 19


_JOB_SCOPE = ('height', 'parent', 'block', 'raw', 'profile')


def _ordered_phgr(last, height, job):
    _, tx, js = job
    require((height, tx) >= last[:2] and js == (last[2] + 1 if (height, tx) == last[:2] else 0),
            'out-of-order or duplicate historical PHGR occurrence')
    return height, tx, js


def _opening(body, owner):
    mode, sdk = body.get('executionProfile'), body.get('joinSplitSignatureDeployment')
    profile, activation, height = (body.get(k) for k in ('executionProfileSha256', 'nu8Activation', 'height'))
    require(mode in ('local', 'hybrid') and sdk in ('modern', 'legacy')
            and body.get('shaMode') == body.get('blakeMode') == 'local'
            and _digest(profile) and nat(height) and nat(activation) and height < activation,
            'NU8 startup selection')
    require(body['status'] == ('initialized' if len(owner) == 2 else 'checked') and body['progress'] == 0
            and owner[1:] == ([0] if len(owner) == 2 else [height, 0]), 'NU8 startup owner or phase')
    if mode == 'local':
        require(body.get('sproutPhgrMode') == 'local' and nat(body.get('historicalLocalPhgr'))
                and not {'historicalExternalPhgr', 'historicalExternalJobs'}.intersection(body),
                'missing local PHGR authority')
    else:
        jobs = body.get('historicalExternalJobs')
        require('sproutPhgrMode' not in body and 'historicalLocalPhgr' not in body
                and array(jobs) and identical(body.get('historicalExternalPhgr'), len(jobs)),
                'missing or inconsistent historical startup PHGR residual')
        last, edge = (0, 0, -1), None
        for row in jobs:
            require(isinstance(row, dict) and set(row) == {*_JOB_SCOPE, 'job'}
                    and nat(row['height']) and 0 < row['height'] <= height and _job(row['job'])
                    and row['job'][0] == 3 and row['profile'] == profile
                    and all(_digest(row[k]) for k in ('parent', 'block', 'raw')),
                    'invalid historical startup PHGR occurrence')
            current = (row['parent'], row['block'], row['raw'])
            if row['height'] == last[0]:
                require(current == edge, 'foreign historical startup PHGR scope')
            elif row['height'] == last[0] + 1 and edge is not None:
                require(row['parent'] == edge[1], 'foreign historical startup PHGR parent')
            last, edge = _ordered_phgr(last, row['height'], row['job']), current
    work = body.get('historicalLocalWork')
    require(isinstance(work, dict) and all(_digest(work.get(k)) for k in ('genesisTip', 'genesisRawSha256'))
            and all(nat(work.get(k)) for k in ('header', 'scriptInputs', 'saplingRecovered',
                    'orchardRecovered', 'ironwoodRecovered', 'sproutGroth16')), 'NU8 startup local work')
    return mode, sdk, profile, activation


def _inventory(row, mode, historical):
    ok = row['status'] == 'ok'
    if historical:
        require('externalOperations' not in row, 'modern inventory on historical attempt')
        if not ok:
            require(not {'externalJobs', 'receiptJobs', 'receiptKinds'}.intersection(row),
                    'historical receipt inventory on refused attempt')
            return
        kinds, receipts, jobs = (row.get(k) for k in ('receiptKinds', 'receiptJobs', 'externalJobs'))
        require(all(map(array, (kinds, receipts, jobs))) and len(kinds) == len(receipts) and len(kinds) > 0,
                'missing historical job inventory')
        external, last = iter(jobs), (0, 0, -1)
        for kind, job in zip(kinds, receipts):
            require(_job(job) and identical(kind, job[0]), 'invalid historical job occurrence')
            if kind == 3:
                last = _ordered_phgr(last, 0, job)
                if mode == 'hybrid':
                    actual = next(external, None)
                    require(isinstance(actual, dict) and set(actual) == {*_JOB_SCOPE, 'job'}
                            and identical(actual['job'], job)
                            and all(identical(actual[k], row.get(k)) for k in _JOB_SCOPE),
                            'missing or foreign historical PHGR job')
        require(next(external, UNBOUND_REQUEST) is UNBOUND_REQUEST, 'surplus historical job')
    else:
        require(not {'externalJobs', 'receiptJobs', 'receiptKinds'}.intersection(row),
                'historical inventory on modern attempt')
        if ok or 'externalOperations' in row:
            require(identical(row.get('externalOperations'), []), 'missing or external modern operation')


def _source(source, accepted):
    require(isinstance(source, dict) and nat(source.get('receivedAt')), 'invalid NU8 request source')
    request = source.get('request', source)
    text = request.get('sourceHex') if isinstance(request, dict) else None
    require(type(text) is str and len(text) % 2 == 0 and (not text or HEX.fullmatch(text)),
            'invalid NU8 request source bytes')
    digest = sha256()
    header = sha256() if accepted else None
    end = 0
    if accepted:
        # The 140-byte fixed header is followed by a CompactSize and the
        # Equihash solution. Hash just that original extent, not the block.
        require(len(text) >= 284, 'missing NU8 request header')
        tag = int(text[280:282], 16)
        width = 0 if tag < 253 else 2 << (tag - 253)
        start = 141 + width
        size = tag if width == 0 else int.from_bytes(bytes.fromhex(text[282:2 * start]), 'little')
        require((width == 0 or size >= {2: 253, 4: 2**16, 8: 2**32}[width])
                and 2 * (start + size) < len(text), 'invalid NU8 request header extent')
        end = start + size
    for i in range(0, len(text), 8192):
        part = bytes.fromhex(text[i:i + 8192])
        digest.update(part)
        if i // 2 < end:
            header.update(memoryview(part)[:end - i // 2])
    if not accepted:
        return digest.hexdigest(), source['receivedAt'], None, None
    block = sha256(header.digest()).digest()[::-1].hex()
    parent = bytes.fromhex(text[8:72])[::-1].hex()
    return digest.hexdigest(), source['receivedAt'], block, parent


def _plan_request(plan, request, selector, body, prior):
    """Bind available command evidence without reconstructing a staged switch."""
    previous, prior_height, prior_tip, ticket = prior
    op = plan['op']
    if selector:
        if op == 'publish':
            require(identical(ticket, (previous, plan['baseHeight'], body.get('rank'))),
                    'selector publication ticket mismatch')
    elif op == 'resume' or plan['baseHeight'] == prior_height:
        require(plan['baseHeight'] == prior_height and plan['parent'] == prior_tip,
                'acceptance attempt parent mismatch')
    if request is UNBOUND_REQUEST:
        return None
    require(isinstance(request, dict) and request.get('op') == op, 'NU8 command/attempt mismatch')
    if selector:
        require(identical(request.get('owner'), previous) and identical(request.get('budget'), plan['budget']),
                'selector command attempt owner or budget mismatch')
        if op == 'publish':
            require(identical(request.get('ticket'), previous), 'selector command ticket mismatch')
            return None
        require(identical(request.get('rank'), body.get('rank')), 'selector command rank mismatch')
    else:
        require(identical([request.get('session'), request.get('generation')], previous),
                'acceptance command attempt owner mismatch')
        if op == 'switch':
            detach, blocks = request.get('detach'), request.get('blocks')
            require(array(detach) and array(blocks) and len(blocks) == plan['count']
                    and prior_height - len(detach) == plan['baseHeight'], 'acceptance switch attempt cut or count mismatch')
            return iter(blocks)
    return iter((request.get('block'),))


def _ticket(body, selector):
    if not selector or body.get('ticket') is None:
        return None
    ticket = body['ticket']
    require(isinstance(ticket, dict), 'invalid selector ticket')
    key, cut, rank = (ticket.get(k) for k in ('owner', 'cut', 'rank'))
    require(type(key) is list and len(key) == 3 and all(map(nat, key)) and nat(cut) and nat(rank),
            'invalid selector ticket coordinates')
    return key.copy(), cut, rank


_RESOLVER_TX = {
    'resolution-branch', 'duplicate', 'creator-overwrite', 'coinbase-shape', 'coinbase-spend', 'legacy-previous',
    'legacy-amounts', 'zip219', 'bundle-registry', 'transaction-fee', 'voluntary-removal', 'transaction-balance',
    'shielded-linkage', 'bundle-range', 'bundle-direction', 'transparent-delta', 'coinbase-payload',
    'legacy-claim', 'coinbase-height', 'subsidy', 'coinbase-deposits', 'coinbase-fee-collection',
    'coinbase-delta', 'coinbase-claim-range', 'output-domain',
}
_RESOLVER_INPUT = {'null-input', 'missing-input', 'input-kind', 'immature-coinbase'}
_MODERN_RULES = _RESOLVER_TX | _RESOLVER_INPUT | {
    'resolution-empty', 'reserve-balance', 'pool-balance',
    'Orchard restriction', 'RedJubjub signature', 'RedPallas signature', 'Sapling proof', 'activation',
    'bip34', 'blockSize', 'branch', 'coinbase', 'coinbaseExpiry', 'commitment', 'commitment encoding',
    'companion', 'description', 'difficulty', 'duplicate nullifier', 'empty', 'equihash',
    'equihash solution length', 'expiry', 'fdldfOpening', 'flags', 'format', 'header-context', 'header-time',
    'header-version', 'height', 'history header commitment', 'history leaf metadata', 'invalid-note',
    'ironwoodLimit', 'legacy script', 'legacyScript', 'local-action-binding', 'local-action-proof',
    'local-action-randomized-key', 'local-action-source', 'local-action-spend', 'local-sapling-binding',
    'local-sapling-output-proof', 'local-sapling-source', 'local-sapling-spend', 'local-sapling-spend-proof',
    'map', 'merkle', 'metadata', 'nonfinal', 'orchard', 'orchardLimit', 'payload', 'payout', 'policy',
    'pqOutput', 'pqScript', 'pqScriptSize', 'proof of work', 'proofLength', 'registry',
    'sapling', 'saplingLimit', 'shape', 'sharedLimit', 'shielded aggregate proof', 'shielded anchor',
    'shielded authorization', 'shielded input', 'sigops', 'target', 'tree capacity', 'tree construction',
    'work',
}
_SELECTOR_STATUS = {
    'announced', 'pending', 'checked', 'rejected', 'timeDeferred', 'blocked', 'unsupported',
    'unknownParent', 'wrongContext', 'stale', 'duplicate', 'missingAnchor', 'outsideAnchor',
    'pruned', 'horizon', 'empty', 'activeExcluded', 'mismatch', 'published',
}
_MODERN_FAILURE = {
    'timeDeferred': ('deferred',), 'rejected': ('malformed', 'rejected'),
    'unsupported': ('unsupported', 'context'), 'operational': ('operational', 'quota'),
    'provider': ('operational',), 'stale': ('ownership',),
}


def _modern_cause(row, *, opening=False):
    status = row.get('status')
    require(type(status) is str, 'invalid NU8 cause status')
    success = status == 'ok' or (opening and status in ('initialized', 'cancelled'))
    cause = check_cause(row, not success, _MODERN_RULES)
    if cause is not None:
        require(cause['category'] in _MODERN_FAILURE.get(status, ()), 'conflicting NU8 cause status')
        code = cause['code']
        if code.startswith(('local-action-', 'local-sapling-')) or code in _RESOLVER_TX:
            require('txIndex' in cause, 'missing local cause occurrence')
        if code.startswith('local-action-'):
            require('pool' in cause, 'missing Action cause pool')
        if code in _RESOLVER_INPUT or code in (
                'local-sapling-spend-proof', 'local-sapling-output-proof', 'local-sapling-spend',
                'local-action-spend', 'legacyScript', 'pqScript', 'legacy script', 'invalid-note',
                'commitment encoding'):
            require('itemIndex' in cause, 'missing original cause site')
    return cause


def _selector_refusal(cause, historical):
    category, code = cause['category'], cause['code']
    if category == 'deferred':
        return ('timeDeferred',)
    if category == 'rejected':
        return ('rejected',)
    if not historical:
        if category == 'malformed':
            return ('rejected',)
        if category == 'context':
            return ({'unknown-parent': 'unknownParent', 'pending': 'pending'}.get(code, 'wrongContext'),)
        if category == 'ownership':
            return ('stale',)
        if category == 'unsupported':
            return ('unsupported',)
    else:
        # Legacy projection, admission and completion group several distinct
        # failures under a single machine label. Keep their real alternatives.
        if category == 'context' and code == 'wrong-context':
            return ('unknownParent', 'blocked')
        if category == 'unsupported':
            return ('unsupported', 'blocked', 'rejected')
    return ('blocked',)


def _attempt_cause(row, body, selector):
    if 'causeSchema' not in body:
        require('cause' not in row, 'unversioned NU8 cause')
        return
    historical = row.get('phase') == 'historical'
    if historical:
        cause = check_historical_cause(row, row.get('status') != 'ok', row.get('status'))
    else:
        cause = _modern_cause(row)
        if not selector and cause is not None and row.get('diagnosticsOmitted') != 'spool':
            require(identical(cause, body.get('cause')), 'foreign terminal NU8 cause')
    if selector and cause is not None:
        allowed = ('blocked',) if row.get('diagnosticsOmitted') == 'spool' else _selector_refusal(cause, historical)
        require(body.get('status') in allowed, 'conflicting selector cause and terminal status')


def _attempts(body, owner, prior, deployment, request):
    rows = body.get('attempts', [] if deployment is None else None)
    require(array(rows), 'NU8 attempt inventory')
    if deployment is None:
        require('attemptPlan' not in body, 'unannounced NU8 attempt plan')
        for row in rows:
            require(isinstance(row, dict) and 'execution' not in row and 'signatureDeployment' not in row,
                    'unannounced NU8 selection')
            _attempt_cause(row, body, len(owner) == 3)
        return None

    mode, sdk, profile, activation = deployment
    selector = len(owner) == 3
    require('diagnostics' in body, 'missing NU8 attempt diagnostics')
    height, tip, phase = (body.get(k) for k in ('height', 'tip', 'phase'))
    progress, status = body['progress'], body['status']
    published = status == ('published' if selector else 'ok')
    operation = body.get('operation')
    require(nat(height) and _digest(tip) and phase == ('historical' if height < activation else 'modern'),
            'invalid NU8 installed phase or tip')
    plan = body.get('attemptPlan')
    current = owner.copy(), height, tip, _ticket(body, selector)
    if prior is None:
        require(not rows and 'attemptPlan' not in body, 'attempts before NU8 command')
        return current

    previous, prior_height, prior_tip, _ = prior
    advance = owner[1] - previous[1]
    require(status != 'initialized' and advance >= 0 and (not selector or 0 <= owner[2] - previous[2] <= 1),
            'stale NU8 report owner')
    if plan is None:
        entered_check = (selector and advance == 1 and operation is None and body.get('rank') is not None
                         and body.get('detail') != 'cancelled')
        require('attemptPlan' not in body and not rows and progress == 0 and advance <= 1
                and not (selector and published) and not entered_check, 'missing NU8 attempt plan')
        if isinstance(request, dict):
            if not selector and published:
                require(request.get('op') not in ('switch', 'resume'), 'missing acceptance command attempt plan')
            if selector and status == 'checked':
                require(request.get('op') != 'check', 'missing selector check attempt plan')
        require(status != 'stale' or owner == previous, 'stale command changed the NU8 owner')
        installs = selector and operation == 'detach' and status == 'checked'
        require(installs or (height, tip) == (prior_height, prior_tip), 'attempt-free NU8 response changed the tip')
        return current

    require(isinstance(plan, dict) and set(plan) == {'op', 'owner', 'baseHeight', 'parent', 'count', 'inputs', 'budget'}
            and identical(plan['owner'], previous), 'NU8 attempt plan owner mismatch')
    op, base, parent, count, inputs, budget = (plan[k] for k in ('op', 'baseHeight', 'parent', 'count', 'inputs', 'budget'))
    check = op == 'check'
    require(op in (('check', 'publish') if selector else ('resume', 'switch'))
            and (not selector or operation == (None if check else op))
            and nat(base) and _digest(parent) and nat(count) and array(inputs)
            and (nat(budget) if selector else budget is None)
            and (op not in ('check', 'resume') or count == 1)
            and (check or base <= prior_height), 'invalid NU8 attempt plan')
    expected_sources = _plan_request(plan, request, selector, body, prior)
    successes = int(status == 'checked') if check else progress
    require((not check or progress == 0) and successes <= count
            and (check or not published or successes == count)
            and len(inputs) == min(count, successes + 1), 'NU8 attempt plan/progress mismatch')
    require(advance == (1 if check else max(1, count) if published else successes + 1)
            and (not selector or owner[2] == previous[2] + int(check)), 'NU8 attempt generation or revision mismatch')
    require(successes <= len(rows) <= min(count, successes + int(check or not published)),
            'NU8 attempt rows do not cover progress')

    attempts = iter(rows)
    omitted = 0
    for index, source in enumerate(inputs):
        raw, received = (source.get('raw'), source.get('receivedAt')) if isinstance(source, dict) else (None, None)
        require(_digest(raw) and nat(received) and received < 2**64, 'invalid NU8 plan source')
        good = index < successes
        source_block = None
        if expected_sources is not None:
            request_raw, request_received, source_block, source_parent = _source(next(expected_sources, None), good)
            require((raw, received) == (request_raw, request_received), 'NU8 command source mismatch')
            require(not good or source_parent == parent, 'NU8 command header parent mismatch')
        if selector:
            require(source.get('parent') == parent, 'selector attempt parent mismatch')
        if index >= len(rows):
            # A deployment or budget preflight can refuse the next edge
            # without entering either validator or emitting a provider row.
            require((selector and (status in ('unsupported', 'stale') or status == 'blocked' and index == budget))
                    or (not selector and status == 'stale' and progress == 0), 'missing reached NU8 attempt')
            continue
        row = next(attempts)
        historical = base + index + 1 < activation
        require(selector or not historical, 'historical attempt in acceptance response')
        require(isinstance(row, dict) and (row.get('execution'), row.get('signatureDeployment')) == (mode, sdk)
                and identical(row.get('session'), owner[0])
                and identical(row.get('generation'), previous[1] + index)
                and identical(row.get('height'), base + index + 1)
                and row.get('parent') == parent and row.get('profile') == profile
                and row.get('raw') == raw and identical(row.get('receivedAt'), received)
                and row.get('phase') == ('historical' if historical else 'modern'),
                'NU8 attempt owner, source, parent, profile, height or phase mismatch')
        _attempt_cause(row, body, selector)
        detail = row.get('diagnosticsOmitted')
        require(('diagnosticsOmitted' not in row or detail in ('limit', 'spool'))
                and type(row.get('status')) is str and bool(row['status'])
                and (row['status'] == 'ok' and detail != 'spool') == good
                and (not selector or index < budget or historical and not good and row['status'] == 'resource'),
                'NU8 attempt status does not cover progress or budget')
        if not selector and not good and detail != 'spool':
            require(row['status'] == status, 'NU8 refusal does not match the terminal attempt')
        omitted += detail is not None
        _inventory(row, mode, historical)
        if 'earlySource' in row:
            require(row['earlySource'] == raw, 'NU8 early source mismatch')
        if 'scope' in row:
            scope = row['scope']
            require(not historical and isinstance(scope, dict) and identical(scope.get('session'), owner[0])
                    and identical(scope.get('generation'), previous[1] + index) and scope.get('fingerprint') == raw
                    and _digest(scope.get('block')) and (row['status'] != 'ok' or scope['block'] == row.get('block')),
                    'foreign modern attempt scope')
        if row['status'] == 'ok':
            require(_digest(row.get('block')) and (source_block is None or row['block'] == source_block),
                    'missing or foreign NU8 attempt block identity')
            if good:
                parent = row['block']
    require(body['diagnostics']['dropped'] == omitted, 'NU8 diagnostics omission mismatch')
    if check or not published:
        require((height, tip) == (prior_height, prior_tip), 'failed or private NU8 attempt changed installed tip')
    else:
        require((height, tip) == (base + successes, parent), 'NU8 publication does not match completed attempts')
    return current


class ReportReader:
    def __init__(self, *, frame_bytes=FRAME_BYTES):
        require(nat(frame_bytes) and frame_bytes > 0, 'report frame resource must be positive')
        self.frame_bytes = frame_bytes
        self.invocation = 0
        self.session = None
        self.cause_schema = None
        self.streamed = None
        self.deployment = None
        self.prior = None

    def take(self, first, read_frame, *, raw=None, acceptance_request=UNBOUND_REQUEST,
             selector_request=UNBOUND_REQUEST):
        row, volume = first
        version = row.get('protocol') if isinstance(row, dict) else None
        if isinstance(version, str) and version.startswith('nu8-report-'):
            require(version == PROTOCOL, 'unsupported NU8 report protocol')
        streamed = version == PROTOCOL
        require(self.streamed is None or streamed == self.streamed, 'changed NU8 report protocol mid-session')
        self.streamed = streamed
        if not streamed:
            require(not isinstance(row, dict) or ('causeSchema' not in row and 'cause' not in row),
                    'typed cause requires framed output')
            require(acceptance_request is UNBOUND_REQUEST and selector_request is UNBOUND_REQUEST,
                    'bound command requires framed output')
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
                if self.deployment is not None and selector_request is not UNBOUND_REQUEST and row['committed']:
                    require(isinstance(selector_request, dict) and selector_request.get('op') == operation
                            and identical(selector_request.get('owner'), self.prior[0])
                            and (operation != 'publish' or identical(selector_request.get('ticket'), self.prior[0])),
                            'selector command publication owner mismatch')
                commitment = _commitment(row)
            else:
                require(selector_request is UNBOUND_REQUEST, 'selector command received an acceptance outcome')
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
                deployment = self.deployment
                if _STARTUP.intersection(body):
                    require(self.invocation == 0, 'changed NU8 startup selection')
                    deployment = _opening(body, owner)
                request = selector_request if len(owner) == 3 else acceptance_request
                schema = cause_schema(body, self.cause_schema)
                if schema and len(owner) == 2:
                    _modern_cause(body, opening=True)
                else:
                    require('cause' not in body, 'unexpected NU8 terminal cause')
                if schema and len(owner) == 3:
                    require(status in _SELECTOR_STATUS, 'unknown selector status')
                self.prior = _attempts(body, owner, self.prior, deployment, request)
                self.cause_schema = schema
                self.deployment = deployment
            except ProtocolError:
                owned.close()
                raise
        except (OSError, ValueError, RecursionError) as exc:
            raise IncompleteReport(self.invocation, outcome, exc, commitment=commitment) from exc
        self.session = owner[0], len(owner)
        self.invocation += 1
        return Report(body, volume, outcome, high, owned, commitment)


def captured(stream, *, frame_bytes=FRAME_BYTES, legacy_limit=LEGACY_TOTAL_BYTES, allow_legacy=True, requests=None):
    """Read physical evidence and, if supplied, bind each post-startup logical request.

    Without requests the selected reports still bind prior owners, retained
    parents, input digests and progress. Matching an independently submitted
    source (including the child header for private checks) requires requests.
    """
    reader = ReportReader(frame_bytes=frame_bytes)
    legacy_bytes = 0
    commands = None if requests is None else iter(requests)

    def frame():
        raw = stream.readline(frame_bytes + 1)
        require(len(raw) <= frame_bytes, 'NU8 physical frame too large')
        return decode_frame(raw)

    while True:
        bound = (frame_bytes if reader.streamed or not allow_legacy else LEGACY_FRAME_BYTES if reader.streamed is False
                 else max(frame_bytes, LEGACY_FRAME_BYTES))
        raw = stream.readline(bound + 1)
        if not raw:
            require(commands is None or next(commands, UNBOUND_REQUEST) is UNBOUND_REQUEST,
                    'surplus captured NU8 request')
            return
        require(len(raw) <= bound, 'worker frame too large')
        first = decode_frame(raw)
        accept = select = UNBOUND_REQUEST
        if commands is not None:
            owner = first[0].get('owner') if isinstance(first[0], dict) else None
            require(type(owner) is list and len(owner) in (2, 3), 'request capture requires framed NU8 outcome')
            if reader.invocation > 0:
                command = next(commands, UNBOUND_REQUEST)
                require(command is not UNBOUND_REQUEST, 'missing captured NU8 request')
                if len(owner) == 3:
                    select = command
                else:
                    accept = command
            elif len(owner) == 2:
                accept = None
        report = reader.take(first, frame, raw=raw, acceptance_request=accept, selector_request=select)
        if report.outcome is None:
            require(allow_legacy, 'expected framed NU8 report, not a legacy logical line')
            require(report.wire_bytes <= LEGACY_FRAME_BYTES, 'legacy output frame too large')
            legacy_bytes += report.wire_bytes
            require(legacy_limit is None or legacy_bytes <= legacy_limit, 'legacy output limit exceeded')
        yield report


def report_file(path, *, frame_bytes=FRAME_BYTES):
    with path.open('rb') as stream:
        yield from captured(stream, frame_bytes=frame_bytes)


