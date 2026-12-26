"""One strict comparator for live, detached, and adversarial observations."""

import json
from . import reference as ref


class Mismatch(ValueError):
    def __init__(self, lane, case, stage, message):
        super().__init__(f'{lane}/{case}/{stage}: {message}')
        self.lane, self.case, self.stage = lane, case, stage


def wire(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def jsonl(rows):
    return b''.join(map(wire, rows))


def decode(blob):
    def object_pairs(pairs):
        result = dict(pairs)
        ref.require(len(result) == len(pairs), 'duplicate JSON object key')
        return result

    def no_constant(name):
        raise ValueError(f'not a JSON number: {name}')

    return json.loads(blob.decode('utf-8'), object_pairs_hook=object_pairs, parse_constant=no_constant)


def decode_jsonl(blob, lane):
    if not blob.endswith(b'\n'):
        raise Mismatch(lane, 'stream', 'transport', 'missing JSONL final newline')
    result = []
    for i, line in enumerate(blob.splitlines(), start=1):
        try:
            row = decode(line)
            ref.require(type(row) is dict, 'expected a JSON object')
        except ValueError as error:
            raise Mismatch(lane, str(i), 'transport', str(error)) from error
        result.append(row)
    return result


def require_roster(cases, blob):
    rows = decode_jsonl(blob, 'roster')
    if len(rows) != len(cases):
        raise Mismatch('roster', 'stream', 'inventory', f'{len(rows)} rows; expected {len(cases)}')
    for case, row in zip(cases, rows, strict=True):
        if row != case.roster():
            raise Mismatch('roster', case.name, 'inventory', f'receipt does not contain required occurrence {case.name}')


def require_requests(cases, blob, lane):
    # Bind the actual ordered bytes sent to each worker. The manifest alone does
    # not suffice: bugs can omit/reuse requests while claiming the right roster.
    if blob != jsonl(case.request for case in cases):
        raise Mismatch(lane, 'stream', 'requests', 'request bytes differ from selected roster')


def expected_response(case, expected, ledger, lane):
    response = expected[case.name]
    op = case.request['op']
    if lane == 'lean':
        return response
    if lane == 'sdk-public' and op == 'hash':
        return {'encoding': response['encoding']}
    if lane in ('sdk-public', 'sdk-tap') and op == 'fixed':
        name = case.request['name']
        fixed = dict(response, coordinates=ref.coords(ledger[name]))
        if lane == 'sdk-public':
            if name in ('value', 'randomness'):
                fixed['orchardValueEncoding'] = fixed['encoding']
            if name in ('spend-auth', 'randomness'):
                fixed['orchardRoleEncoding'] = fixed['encoding']
            if name in ('note-r', 'note-q', 'ivk-r', 'ivk-q', 'merkle-q'):
                fixed['sinsemillaEncoding'] = fixed['encoding']
        return fixed
    if lane == 'sdk-tap' and op == 'combine':
        return dict(response, reorderedEncoding=response['encoding'])
    ref.require(lane == 'sdk-tap', f'unknown lane: {lane}')
    return response


def compare_rows(cases, rows, expected, ledger, lane):
    if len(rows) != len(cases):
        raise Mismatch(lane, 'stream', 'inventory', f'{len(rows)} responses; expected {len(cases)}')
    for case, row in zip(cases, rows, strict=True):
        target = expected_response(case, expected, ledger, lane)
        if 'error' in target and row != target:
            raise Mismatch(lane, case.name, 'error', 'invalid domain was not rejected by the domain boundary')
        if row.keys() != target.keys():
            raise Mismatch(lane, case.name, 'shape', f'keys {sorted(row)} != {sorted(target)}')
        for stage, value in target.items():
            if row[stage] != value:
                raise Mismatch(lane, case.name, stage, f'{row[stage]!r} != {value!r}')


def compare_stream(cases, blob, expected, ledger, lane):
    rows = decode_jsonl(blob, lane)
    compare_rows(cases, rows, expected, ledger, lane)
    return rows