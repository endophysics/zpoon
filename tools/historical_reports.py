"""Read historical-report-v1 without collecting physical frames or logical history."""
from hashlib import sha256

from report_transport import (FRAME_BYTES, READ_BYTES, UNBOUND_REQUEST, IncompleteReport, ProtocolError,
                              Report, WorkerExit, array, decode_frame, identical, nat, read_report, require)

PROTOCOL = 'historical-report-v1'
REPORT_FIELDS = {'attempts', 'diagnostics', 'publication'}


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


def _check_commitment(outcome, request, height=None, before_height=None):
    """Withhold advice for an ambiguous zero-edge rewind until it is bound."""
    op = outcome.get('operation')
    status, progress = outcome['status'], outcome['progress']
    if status == 'published':
        require(op == 'workPublish', 'publication status for a different operation')
    if op in ('advance', 'resume', 'deliver'):
        require(progress <= 1 and (status != 'ok' or progress == 1), 'invalid historical single-check outcome')
    if status == 'stale':
        require(progress == 0, 'stale historical command made progress')
    forward = op in ('advance', 'resume', 'deliver', 'trial', 'switch', 'switchCommit')
    rewind = ((op == 'workRewind' and status == 'checked')
              or (op in ('detach', 'switch', 'switchCommit') and status == 'ok'))
    require(not progress or (forward or op == 'workPublish'), 'unexpected historical progress')
    if op == 'workPublish':
        expected = status == 'published'
    elif forward and progress:
        expected = status == 'ok'
    elif rewind:
        if nat(height) and nat(before_height):
            expected = height < before_height
        elif op in ('detach', 'switch') and isinstance(request, dict) and isinstance(request.get('undo'), list):
            expected = bool(request['undo'])
        else:
            return None
    else:
        expected = False
    require(outcome['committed'] == expected, 'contradictory historical publication outcome')
    return expected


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


def _source_sha256(source_hex):
    digest = sha256()
    for offset in range(0, len(source_hex), READ_BYTES):
        digest.update(bytes.fromhex(source_hex[offset:offset + READ_BYTES]))
    return digest.hexdigest()


def _check_evidence(body, outcome):
    before = outcome['owner'][0]
    op = outcome.get('operation')
    checked = 0
    last_tip = last_height = selected = None
    refused = torn = False
    for i, row in enumerate(body['attempts']):
        require(isinstance(row, dict) and selected is None and not torn, 'misordered historical attempt evidence')
        if row == {'incomplete': 'spool'}:
            require(not outcome['committed'] and body['status'] == 'report', 'torn historical publication evidence')
            torn = True
            continue
        require(all(identical(row.get(k), outcome.get(k)) for k in ('invocation', 'owner', 'operation')),
                'historical attempt evidence has a different command owner')
        kind = row.get('kind')
        if kind == 'submission':
            require(i == 0 and op in ('prepare', 'resume', 'deliver'), 'misordered historical submission')
        elif kind == 'attempt':
            require(not refused and identical(row.get('generation'), before + checked)
                    and nat(row.get('height')) and type(row.get('parent')) is str
                    and type(row.get('profileSha256')) is str and type(row.get('sourceHex')) is str
                    and nat(row.get('receivedAt')) and array(row.get('supplied')),
                    'invalid historical attempt occurrence')
            require(last_tip is None or (row['parent'] == last_tip and row['height'] == last_height + 1),
                    'historical attempts do not extend the same private path')
            require('localAuthorization' in row, 'missing historical local authorization')
            normalized = row.get('normalized')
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
                require(_source_sha256(row['sourceHex']) == job['rawSha256'],
                        'historical receipts have different original bytes')
                _check_local_sites(row, job)
                checked += 1
                last_tip, last_height = job['blockHash'], row['height']
            else:
                require(row.get('status') == 'refused' and normalized is None and row['localAuthorization'] is None,
                        'refused historical attempt claims successful authorization')
                refused = True
        else:
            require(kind == 'decision' and all(identical(row.get(k), outcome[k])
                    for k in ('status', 'progress', 'committed')), 'invalid historical publication decision')
            selected = row.get('selected')
            require(isinstance(selected, dict) and selected.keys() == {'invocation', 'generation', 'height', 'tip', 'head'}
                    and identical(selected['invocation'], outcome['invocation'])
                    and all(identical(selected[k], body[k]) for k in ('generation', 'height', 'tip'))
                    and (selected['head'] is None or nat(selected['head']))
                    and ('head' not in body or identical(selected['head'], body['head'])),
                    'historical publication decision selects a different controller')
    require(body['diagnostics']['dropped'] == int(torn), 'missing historical spool failure evidence')
    if op == 'workCheck':
        require(checked <= 1 and (body['status'] != 'checked' or checked == 1), 'missing historical private check')
    elif op in ('resume', 'deliver') and body['status'] == 'refused' and body.get('code') == 'stale':
        # The live-owner gate can withhold an already checked occurrence.
        require(checked <= 1 and outcome['progress'] == 0, 'invalid stale historical completion')
    else:
        require(checked == outcome['progress'], 'historical progress does not match the checked attempts')
    if outcome['committed']:
        require(not refused and identical(selected, body['publication']), 'missing historical publication decision')
        require(selected['generation'] == before + max(checked, 1), 'different historical publication generation')
        if checked:
            require((last_height, last_tip, before + checked) == (selected['height'], selected['tip'], selected['head']),
                    'historical publication differs from its final checked attempt')


class HistoricalReader:
    def __init__(self):
        self.invocation = self.generation = 0
        self.height = None
        self.last = None
        self.interrupted = None
        self.stage = None
        self.revision = None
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
                require(invocation == 0 and op is None and not value['committed'], 'invalid historical startup')
            elif request is not UNBOUND_REQUEST and (op is not None or value['committed'] or value['status'] == 'ok'):
                require(op == request.get('op'), 'historical outcome answered a different operation')
            if op == 'switchBegin' and value['status'] == 'ok':
                require(owner == [owner[0], invocation], 'wrong staging begin owner')
            if self.stage is not None and op in ('switchAppend', 'switchCommit', 'switchAbort'):
                require(identical(owner, self.stage), 'wrong historical staging owner')
            if self.revision is not None:
                require(owner == [owner[0], self.revision], 'wrong historical selection revision')
            return _check_commitment(value, request)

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
                self.height = self.stage = self.revision = None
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
                _check_commitment(outcome, request, body.get('height'), self.height)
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
                _check_evidence(body, outcome)
                if 'stage' in body:
                    stage = body['stage']
                    require(stage is None or (isinstance(stage, dict)
                            and stage.keys() == {'owner', 'next', 'blockCount', 'undoCount'}
                            and type(stage['owner']) is list and len(stage['owner']) == 2
                            and all(map(nat, stage['owner'])) and stage['owner'][0] == body['generation']
                            and all(nat(stage[k]) for k in ('next', 'blockCount', 'undoCount'))
                            and stage['next'] <= stage['blockCount'] + stage['undoCount']),
                            'invalid historical staging status')
                    self.stage = stage['owner'] if stage is not None else None
                if (self.revision is not None or (outcome.get('operation') == 'workOpen' and body['status'] == 'checked')
                        or (outcome.get('operation') == 'reportStatus' and body.get('revision') is not None)):
                    if 'revision' in body:
                        require(nat(body['revision']), 'invalid historical selection revision')
                        self.revision = body['revision']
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
        self.generation = body['generation']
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
