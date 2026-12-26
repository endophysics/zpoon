"""Read back one route step's retained native process, packet and worker ledgers."""
from hashlib import file_digest, sha256
import json
from pathlib import Path
import re

from nu8_route_compare import nat, require, wire


_HEX = re.compile(r'[0-9a-f]+')


def _check(ok, stage, name=''):
    require(ok, f'native ledger: {stage}' + (f' ({name})' if name else ''))


def _nat(value):
    return type(value) is int and value >= 0


def _hex(value, size):
    return isinstance(value, str) and len(value) == size * 2 and _HEX.fullmatch(value) is not None


def _common_json(value):
    if isinstance(value, str):
        return value.isascii() and value.isprintable() and '"' not in value and '\\' not in value
    if isinstance(value, list):
        return all(map(_common_json, value))
    if isinstance(value, dict):
        return all(_common_json(key) and _common_json(item) for key, item in value.items())
    if type(value) is int:
        return -(1 << 63) <= value < 1 << 64
    return value is None or type(value) is bool


def _line(value, stage):
    # The qualified exchanges use plain ASCII strings and integral JSON. On
    # that schema, NU8Framing.line (NU8Compact.render), Lean Json.compress +
    # LF (the recovery request), and shielded-native main.rs's to_writer of
    # a serde_json::Value (Cargo.lock 1.0.149, no preserve_order) + writeln agree
    # with relay wire. Do not extrapolate to arbitrary parsed JSON values.
    _check(isinstance(value, dict) and _common_json(value), stage)
    return wire(value)


def _info(frames):
    digest = sha256()
    count = 0
    for frame in frames:
        count += len(frame)
        digest.update(frame)
    return {'bytes': count, 'sha256': digest.hexdigest()}


def _matches(value, actual):
    return isinstance(value, dict) and _nat(value.get('bytes')) and value == actual


def _ordered(*times):
    return all(map(_nat, times)) and all(a <= b for a, b in zip(times, times[1:]))


class _Ledger:
    def __init__(self, folder, after_ns):
        self.folder = folder
        self.end_ns = after_ns
        self.processes = 0
        self.files = {p.name for p in folder.iterdir()}
        self.claimed = set()
        self.packets = []

    def claim(self, name, missing, duplicate):
        _check(name not in self.claimed, duplicate, name)
        _check(name in self.files, missing, name)
        path = self.folder / name
        _check(path.is_file() and not path.is_symlink(), 'non-file inventory entry', name)
        self.files.remove(name)
        self.claimed.add(name)
        return path

    def record(self, name, kind, missing):
        path = self.claim(name, missing, f'duplicate {kind} ownership')
        data = path.read_bytes()
        try:
            record = json.loads(data)
            # Relay writes both kinds of record with wire; canonical bytes
            # also rule out duplicate keys and alternate typed encodings.
            canonical = wire(record) == data
        except (ValueError, RecursionError):
            canonical = False
        _check(canonical and isinstance(record, dict), f'invalid {kind} record', name)
        return record

    def packet(self, trace):
        _check(isinstance(trace, dict) and trace.keys() == {'request', 'response'}, 'shielded worker frame')
        request = trace['request']
        query = _line(request, 'shielded request encoding')
        _check('bundle' in request and isinstance(request.get('scope'), dict), 'shielded request frame')
        name = f'packet-{sha256(query).hexdigest()}.json'
        packet = self.record(name, 'packet', 'missing packet')
        _check(packet.keys() == {'request', 'original', 'delivered', 'fault',
                                'startedNs', 'nativeCompletedNs', 'releaseNs'}, 'invalid packet record', name)
        _check(_line(packet['request'], 'packet request encoding') == query, 'packet request identity', name)
        original = packet['original']
        stdout = _line(original, 'original response encoding')
        _check(_line(original.get('request'), 'original response echo') == query, 'original response echo', name)
        # Unmodified replies retain serde_json stdout verbatim. Interventions
        # write the relay's wire(delivered), verified against the worker row.
        sent = packet['delivered']
        delivered = _line(sent, 'delivered response encoding')
        _check(delivered == _line(trace['response'], 'worker response encoding'), 'packet delivery association', name)
        _check((packet['fault'] is None) == (delivered == stdout), 'packet intervention marker', name)
        self.packets.append(packet)
        return packet, query, stdout, delivered

    def process(self, queries, replies, deliveries=None, *, packets=()):
        expected = _info(queries)
        key = expected['sha256']
        name = f'process-{key}.json'
        p = self.record(name, 'process', 'missing process record')
        _check(p.keys() == {'input', 'stdout', 'delivered', 'stderr', 'exit', 'startedNs', 'nativeCompletedNs'},
               'invalid process record', name)
        _check(type(p['exit']) is int and p['exit'] == 0, 'process exit status', name)
        _check(_matches(p['input'], expected), 'process input fingerprint', name)
        stdout = _info(replies)
        _check(_matches(p['stdout'], stdout), 'process stdout fingerprint', name)
        expected_delivery = stdout if deliveries is None else _info(deliveries)
        _check(_matches(p['delivered'], expected_delivery), 'process delivered fingerprint', name)
        err = p['stderr']
        _check(isinstance(err, dict) and _nat(err.get('bytes')), 'process stderr fingerprint', name)
        if err['bytes']:
            sidecar = self.claim(f'stderr-{key}', 'missing stderr sidecar', 'duplicate stderr ownership')
            _check(sidecar.stat().st_size == err['bytes'], 'process stderr fingerprint', name)
            with sidecar.open('rb') as stream:
                _check(_matches(err, {'bytes': err['bytes'], 'sha256': file_digest(stream, 'sha256').hexdigest()}),
                       'process stderr fingerprint', name)
            # Both transport supervisors withhold stdout on native stderr.
            _check(False, 'unexpected stderr on successful process', name)
        _check(_matches(err, _info(())), 'process stderr fingerprint', name)
        start, end = p['startedNs'], p['nativeCompletedNs']
        _check(_ordered(start, end), 'process timing', name)
        released = end
        for packet in packets:
            when = packet['releaseNs']
            _check(_ordered(packet['startedNs'], packet['nativeCompletedNs'], when) and
                   (packet['startedNs'], packet['nativeCompletedNs']) == (start, end), 'packet timing', name)
            _check(released <= when, 'packet release order', name)
            released = when
        _check(self.end_ns <= start, 'process order', name)
        self.processes += 1
        return released

    def finish(self, rendezvous):
        _check(('later-ready' in self.files) == rendezvous, 'rendezvous marker')
        if rendezvous:
            marker = self.claim('later-ready', 'rendezvous marker', 'rendezvous marker')
            _check(marker.stat().st_size == 0, 'rendezvous marker')
            later = [p for p in self.packets if p['fault'] == 'later-mismatch']
            _check(len(later) == 1, 'rendezvous packet inventory')
            target = later[0]['request']['scope'].get('ordinal')
            earlier = [p for p in self.packets if p['request'].get('pool') == 'orchard' and
                       p['request']['scope'].get('ordinal') == target]
            _check(len(earlier) == 1, 'rendezvous packet inventory')
            _check(earlier[0]['startedNs'] < later[0]['releaseNs'] < earlier[0]['releaseNs'], 'rendezvous release order')
        if self.files:
            orphan = min(self.files)
            stages = {'process-': 'orphan process record', 'packet-': 'orphan packet record',
                      'stderr-': 'orphan stderr sidecar'}
            _check(False, next((stage for prefix, stage in stages.items() if orphan.startswith(prefix)),
                               'unexpected native inventory'), orphan)


def _recovery(trace):
    _check(isinstance(trace, dict) and trace.keys() == {'request', 'response', 'exit'}, 'recovery worker frame')
    _check(type(trace['exit']) is int and trace['exit'] == 0, 'recovery worker exit status')
    request, response = trace['request'], trace['response']
    query = _line(request, 'recovery request encoding')
    reply = _line(response, 'recovery response encoding')
    _check(request.keys() == {'recovery', 'rawSha256', 'branchId', 'actions'} and request['recovery'] == 'ironwood-v3',
           'recovery request frame')
    raw, branch, actions = request['rawSha256'], request['branchId'], request['actions']
    _check(_hex(raw, 32) and _nat(branch) and branch < 1 << 32 and isinstance(actions, list) and actions and
           all(_hex(action, 820) for action in actions), 'recovery request frame')
    _check(response.keys() == {'ok', 'ironwoodRecovery', 'recoveredOutputs'} and response['ok'] is True,
           'recovery response success')
    rows, outputs = response['ironwoodRecovery'], response['recoveredOutputs']
    _check(isinstance(rows, list) and isinstance(outputs, list) and len(rows) == len(outputs) == len(actions),
           'recovery Action inventory')
    for i, (action, row, output) in enumerate(zip(actions, rows, outputs, strict=True)):
        _check(isinstance(row, dict) and
               row.keys() == {'action', 'actionIndex', 'branchId', 'calls', 'rawSha256', 'sdkPlaintext'} and
               row['action'] == action and row['rawSha256'] == raw and
               _nat(row['branchId']) and row['branchId'] == branch and
               _nat(row['actionIndex']) and row['actionIndex'] == i, 'recovery Action correspondence')
        _check(isinstance(row['calls'], list) and _hex(row['sdkPlaintext'], 564), 'recovery Action response frame')
        _check(isinstance(output, dict) and output.keys() == {'outputIndex', 'plaintextVersion', 'recipient', 'value'} and
               _nat(output['outputIndex']) and output['outputIndex'] == i and output['plaintextVersion'] == 3 and
               _hex(output['recipient'], 43) and _nat(output['value']), 'recovery output correspondence')
    return query, reply, len(actions)


def _task(row, slot, occurrence, sizes, operations, status):
    for key, value in (('slot', slot), ('occurrence', occurrence), ('input', 0)):
        _check(_nat(row.get(key)) and row[key] == value, 'parallel task order')
    for key, value in zip(('requestBytes', 'responseBytes', 'retainedBytes'), sizes, strict=True):
        _check(_nat(row.get(key)) and row[key] == value, 'parallel task lengths')
    _check(_nat(row.get('operations')) and row['operations'] == operations and row.get('status') == status,
           'parallel task outcome')


def _parallel(report, frames, recovery, width):
    _check(isinstance(report, dict) and isinstance(report.get('tasks'), list) and
           all(isinstance(t, dict) for t in report['tasks']), 'parallel task inventory')
    tasks = [t for t in report['tasks'] if t.get('family') in ('shielded', 'recovery')]
    count = len(frames)
    _check(len(tasks) == count + (recovery is not None), 'parallel task inventory')
    _check(all(t['family'] == 'shielded' for t in tasks[:count]) and
           (recovery is None or tasks[-1]['family'] == 'recovery'), 'parallel task order')
    for slot, ((packet, query, _, delivered), task) in enumerate(zip(frames, tasks[:count], strict=True)):
        ordinal = nat(packet['request']['scope'].get('ordinal'))
        reply = packet['delivered']
        # NU8ParallelWire.entry: foreign echoes have no decoded operations.
        if reply.get('request') != packet['request']:
            status, ops = 'foreign', 0
        else:
            calls = reply.get('calls')
            status, ops = 'refusal' if 'failure' in reply else 'received', len(calls) if isinstance(calls, list) else 0
        _task(task, slot, ordinal, (len(query), len(delivered), len(delivered)), ops, status)
    if recovery is not None:
        query, reply, actions = recovery
        _task(tasks[-1], 0, 0, (len(query), len(reply), 0), actions, 'received')
    # Check order in Lean's clock only, independently of relay monotonic_ns.
    start, finish = report.get('startedNs'), report.get('finishedNs')
    _check(_ordered(start, finish), 'parallel task timing')
    for task in tasks:
        _check(_ordered(start, task.get('dispatchNs'), task.get('startNs'), task.get('endNs'),
                        task.get('joinNs'), finish), 'parallel task timing')
    joined = start
    for offset in range(0, count, width):
        wave = tasks[offset:min(offset + width, count)]
        _check(_ordered(joined, *(t['dispatchNs'] for t in wave), *(t['joinNs'] for t in wave)),
               'parallel task timing')
        joined = wave[-1]['joinNs']
    # Recovery is its own later wave even when the shielded wave was short.
    if recovery is not None:
        _check(joined <= tasks[-1]['dispatchNs'], 'parallel task timing')


def validate(folder: Path, attempts: list, width: int | None, *, rendezvous: bool, after_ns=0) -> _Ledger:
    """Read one step in worker attempt/frame order, after the last joined step.

    The surrounding artifact seal is not treated as an execution claim.
    Derive process identities from the worker's request streams, then match
    retained records and packet timing; timestamps are not ownership keys.
    """
    ledger = _Ledger(folder, after_ns)
    for attempt in attempts:
        shielded, recovery = attempt.get('shielded', []), attempt.get('recovery', [])
        _check(isinstance(shielded, list), 'shielded worker frame inventory')
        _check(isinstance(recovery, list) and len(recovery) <= 1, 'recovery worker frame inventory')
        frames = [ledger.packet(row) for row in shielded]
        one_shot = _recovery(recovery[0]) if recovery else None
        if frames and width is None:
            packets, queries, replies, deliveries = zip(*frames, strict=True)
            ledger.end_ns = ledger.process(queries, replies, deliveries, packets=packets)
        elif frames:
            for offset in range(0, len(frames), width):
                # Processes in the same wave may overlap or finish out of order.
                ledger.end_ns = max(ledger.process((q,), (stdout,), (sent,), packets=(p,))
                                    for p, q, stdout, sent in frames[offset:offset + width])
        if one_shot is not None:
            query, reply, _ = one_shot
            ledger.end_ns = ledger.process((query,), (reply,))
        if width is not None and ('parallel' in attempt or frames or one_shot is not None):
            _parallel(attempt.get('parallel'), frames, one_shot, width)
    ledger.finish(rendezvous)
    return ledger
