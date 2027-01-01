"""Read historical-report-v1 without collecting physical frames or logical history."""
from report_transport import (FRAME_BYTES, UNBOUND_REQUEST, IncompleteReport, ProtocolError,
                              Report, WorkerExit, array, decode_frame, identical, nat, read_report, require)

PROTOCOL = 'historical-report-v1'
REPORT_FIELDS = {'attempts', 'diagnostics', 'publication'}


class ReportDeliveryFailure(IncompleteReport):
    """The worker explicitly reported failure delivering its logical report."""


class HistoricalReader:
    def __init__(self):
        self.invocation = self.generation = 0
        self.last = None
        self.interrupted = None
        self.stage = None
        self.revision = None
        self.delivery_warning = None

    @staticmethod
    def _frame(stream, capture, *, optional=False):
        raw = stream.readline(FRAME_BYTES + 1)
        if capture is not None:
            capture.write(raw)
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
        outcome = commitment = None
        invocation = self.invocation

        def frame():
            return self._frame(stream, capture)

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
            return value['committed']

        def terminal(row, size):
            nonlocal commitment
            if isinstance(row, dict) and row.get('event') == 'error':
                committed = acknowledge(row, size, 'error', ('message',))
                require(type(row['message']) is str, 'invalid historical delivery error')
                if outcome is not None and not all(identical(row.get(k), outcome.get(k)) for k in
                                                   ('owner', 'status', 'progress', 'committed', 'operation')):
                    commitment = None
                    raise ProtocolError('historical terminal/outcome mismatch')
                self.invocation += 1
                self.generation = row['owner'][0]
                self.interrupted = row
                self.stage = self.revision = None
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
                publication = body.get('publication')
                require('publication' in body and (publication is not None) == commitment,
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
        if capture is not None:
            capture.flush()
        report = Report(body, volume, outcome, high, owned, commitment)
        self.invocation += 1
        self.generation = body['generation']
        self.last = outcome
        self.interrupted = None
        return report

    def finish(self, stream, *, capture=None):
        frame = self._frame(stream, capture, optional=True)
        if frame is not None:
            require(self._late_error(frame[0]) and not stream.read(1), 'surplus historical replies')
        if capture is not None:
            capture.flush()

    def exited(self, status):
        if status:
            if self.interrupted is not None:
                raise ReportDeliveryFailure(self.interrupted['invocation'], self.interrupted,
                                            f'worker exit {status}', commitment=self.interrupted['committed'])
            if self.last is None:
                raise IncompleteReport(self.invocation, None, f'worker exit {status}')
            raise WorkerExit(self.last, f'worker exit {status}', commitment=self.last['committed'])
