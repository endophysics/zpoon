"""Fresh generated H600 selection and detached, source-bound observation review."""
from dataclasses import asdict
from hashlib import sha256
from pathlib import Path

from bonsai_session import Session
from nu8_acceptance_exact import exact
from nu8_acceptance_identity import info
import nu8_acceptance_trees as trees
import nu8_selection_campaign as producer
import nu8_selection_observations as observations
import nu8_selection_scenarios as cases
from nu8_selection_capsule import load

ROOT = Path(__file__).resolve().parents[1]
NAME = 'legacy'
ROLES = ('selection', 'sha', 'blake', 'native', 'pq', 'shielded')


def _script(recipe):
    cases.require(type(recipe) is dict and set(recipe) == {'first', 'second', 'reverse', 'delay'}, 'selection recipe fields')
    cases.require(type(recipe['reverse']) is bool and type(recipe['delay']) is int and 1 <= recipe['delay'] <= 60,
                  'selection reverse or delay')
    for key in ('first', 'second'):
        frame = recipe[key]
        cases.require(type(frame) is dict and set(frame) == {'sourceHex', 'receivedAt'} and
                      type(frame['sourceHex']) is str and type(frame['receivedAt']) is int and frame['receivedAt'] >= 0,
                      key + ' frame')
        try:
            block = cases.raw(frame)
        except ValueError as exc:
            raise ValueError(key + ' source hex') from exc
        cases.require(block.hex() == frame['sourceHex'] and len(block) > 1487, key + ' canonical source')
        cases.require(cases.word(block, 100) >= 7202, key + ' header time')
        cases.require(block[4:36][::-1].hex() == cases.LEGACY_ANCHORS[599], key + ' parent')
    first, second = (recipe['second'], recipe['first']) if recipe['reverse'] else (recipe['first'], recipe['second'])
    cases.require(cases.raw(first) != cases.raw(second) and cases.header_hash(cases.raw(first)) != cases.header_hash(cases.raw(second)),
                  'selection children must be distinct')
    cases.require(cases.word(cases.raw(first), 104) == cases.word(cases.raw(second), 104), 'selection unequal work')
    blocks = {cases.A: first, cases.ALT: second}
    script = cases.Script(blocks)
    early = cases.word(cases.raw(first), 100) - 7201
    script.policy()
    script.receive(cases.A, at=early)
    script.check(cases.A, 'timeDeferred', at=early, reason='local-future')
    script.admit(cases.ALT)
    script.inspect(cases.ALT)
    script.plan('only-completed')
    script.publish('install-second-completed', cases.ALT, 1)
    script.receive(cases.A, at=early + recipe['delay'], again=True)
    script.check(cases.A, 'stale', at=early - 1, label='stale-time')
    script.check(cases.A, 'stale', alternate=cases.ALT, label='foreign-bytes')
    script.check(cases.A, at=early + recipe['delay'])
    script.inspect(cases.A)
    script.check(cases.A, 'duplicate', at=early + recipe['delay'], label='repeat-completion')
    script.plan('reception-beats-completion')
    script.publish('install-first-received', cases.A, 1)
    script.plan('before-detach')
    script.detach('detach-to-parent')
    script.publish('detached-ticket-stale', cases.A, 0, status='stale')
    script.plan('reapply-plan')
    script.publish('reapply-first', cases.A, 1)
    script.plan('same-tip-plan')
    script.detach('same-tip-away')
    script.plan('same-tip-return-plan')
    script.publish('same-tip-return', cases.A, 1)
    script.plan('current-plan')
    script.publish('same-tip-old-ticket-stale', cases.A, 0, status='stale', ticket='same-tip-plan')
    script.publish('current-ticket', cases.A, 0)
    return script


def plan(recipe):
    return [asdict(step) for step in _script(recipe).steps]


def _ids(programs):
    return {k: {'path': str(Path(v).resolve(strict=True)), **info(v)} for k, v in programs.items()}


def _args(inputs, ids, mode):
    cases.require(mode in ('native', 'local'), 'selection backend mode')
    for role in ROLES:
        cases.require(role in ids and set(ids[role]) == {'path', 'sha256', 'bytes'}, 'missing program identity: ' + role)
    lock = info(ROOT / producer.LOCK)['sha256']
    return (['@selection'] + (['--local-bonsai'] if mode == 'local' else []) + ['--legacy-h600'] +
            ['@profile', '@initialize', '@advance'] +
            ['@sha', '@blake', '@native', '@pq', ids['pq']['sha256'], lock, '@shielded', '599'])


def capture_session(out, script, actual, *, step_timeout=300):
    """Drive the public controller, preserving all duplex frames and provider output."""
    rows = []
    with (out / 'requests.jsonl').open('xb') as requests, Session(
            actual, cwd=ROOT, step_timeout=step_timeout,
            stdout_path=out / 'replies.jsonl', stderr_path=out / 'stderr.log') as worker:
        reply = worker.receive()
        rows.append(['genesis-replay', sha256(b'').hexdigest()])
        tickets = {}
        for step in script.steps:
            saved = (reply['ticket'] or {}).get('owner')
            request = producer.request(step, reply['owner'], saved, tickets)
            requests.write(request)
            requests.flush()
            reply = worker.exchange(request)
            rows.append([step.label, sha256(request).hexdigest()])
            if step.request['op'] == 'plan' and reply['ticket']:
                tickets[step.label] = reply['ticket']['owner']
        worker.finish()
    # Bind the original response bytes as well as each command.
    with (out / 'replies.jsonl').open('rb') as replies:
        for row in rows:
            reply = replies.readline()
            cases.require(reply.endswith(b'\n'), row[0] + ' missing retained reply')
            row.append(sha256(reply).hexdigest())
        cases.require(not replies.read(), 'extra retained replies')
    return rows


def run(inputs, recipe, programs, mode, out):
    script = _script(recipe)
    out = Path(out)
    cases.require(out.is_dir() and not any(out.iterdir()), 'selection output must be an empty directory')
    ids = _ids(programs)
    args = _args(inputs, ids, mode)
    profile, initialize, advance = cases.genesis(Path(inputs).resolve(strict=True), NAME,
                                                 profile=ROOT / 'profiles/configured-regtest-nu7.json')
    paths = {**{k: row['path'] for k, row in ids.items()},
             'profile': str(profile), 'initialize': str(initialize), 'advance': str(advance)}
    actual = [paths[x[1:]] if x.startswith('@') else x for x in args]
    rows = capture_session(out, script, actual)
    exact(_ids(programs), ids, 'selection executable identities changed during execution')
    # The receipt is written only after the actual process exited successfully.
    (out / 'receipt.json').write_bytes(cases.wire({'command': args, 'mode': mode, 'programs': ids,
                                                   'exit': 0, 'rows': rows}))
    return check(inputs, recipe, ids, mode, out)


def check(inputs, recipe, ids, mode, out):
    inputs, out = Path(inputs), Path(out)
    script = _script(recipe)
    args = _args(inputs, ids, mode)
    receipt = load((out / 'receipt.json').read_bytes())
    cases.require(type(receipt) is dict and set(receipt) == {'command', 'mode', 'programs', 'exit', 'rows'}, 'selection receipt fields')
    exact([receipt['command'], receipt['mode'], receipt['programs'], receipt['exit']],
          [args, mode, ids, 0], 'selection producer receipt')
    records = trees.transcript(inputs)
    with (out / 'requests.jsonl').open('rb') as qs, (out / 'replies.jsonl').open('rb') as rs:
        line = rs.readline()
        cases.require(line.endswith(b'\n'), 'missing genesis observation')
        observed = observations.Observation(ROOT, inputs, NAME, load(line), records,
                                            blocks=script.blocks, script=script, curated=False,
                                            profile=ROOT / 'profiles/configured-regtest-nu7.json')
        expected_rows = [['genesis-replay', sha256(b'').hexdigest(), sha256(line).hexdigest()]]
        for step in script.steps:
            q, answer = qs.readline(), rs.readline()
            cases.require(answer.endswith(b'\n'), step.label + ' missing reply')
            expected = producer.request(step, observed.owner(), (observed.saved or {}).get('owner'), observed.tickets)
            exact(q, expected, step.label + ' command and owner')
            expected_rows.append([step.label, sha256(q).hexdigest(), sha256(answer).hexdigest()])
            observed.step(step, load(answer))
        cases.require(not qs.read() and not rs.read(), 'extra selection commands or replies')
    exact(receipt['rows'], expected_rows, 'selection step identity and order')
    # V6 coinbases dispatch no PQ requests. Any diagnostic output is not silently discarded.
    cases.require(not (out / 'stderr.log').read_bytes(), 'unexpected selection provider diagnostics')
    states = {name: observed.states[name] for name in (cases.A, cases.ALT)}
    if recipe['reverse']:
        states = {'first': states[cases.ALT], 'second': states[cases.A]}
    else:
        states = {'first': states[cases.A], 'second': states[cases.ALT]}
    return {'mode': mode, 'plan': plan(recipe), 'states': states, 'plans': observed.plans,
            'publications': observed.publications, 'final': observed.active,
            'work': str(observed.work), 'ranks': script.ranks}


def _stream(out, recipe, mode=None):
    """Read only fixed local files; bind each frame to the independently rebuilt roster."""
    out = Path(out)
    receipt = load((out / 'receipt.json').read_bytes())
    cases.require(type(receipt) is dict and set(receipt) == {'command', 'mode', 'programs', 'exit', 'rows'},
                  'selection receipt fields')
    cases.require(receipt['mode'] in ('native', 'local') and receipt['exit'] == 0, 'selection execution outcome')
    if mode is not None:
        exact(receipt['mode'], mode, 'selection backend')
    script = _script(recipe)
    labels = ['genesis-replay'] + [s.label for s in script.steps]
    cases.require(type(receipt['rows']) is list and len(receipt['rows']) == len(labels), 'selection receipt length')
    command = receipt['command']
    prefix = ['@selection'] + (['--local-bonsai'] if receipt['mode'] == 'local' else []) + ['--legacy-h600']
    cases.require(type(command) is list and command[:len(prefix)] == prefix, 'selection executable or backend')
    with (out / 'requests.jsonl').open('rb') as qs, (out / 'replies.jsonl').open('rb') as rs:
        for i, label in enumerate(labels):
            q = b'' if i == 0 else qs.readline()
            answer = rs.readline()
            cases.require(answer.endswith(b'\n') and (i == 0 or q.endswith(b'\n')), label + ' missing frame')
            exact(receipt['rows'][i], [label, sha256(q).hexdigest(), sha256(answer).hexdigest()],
                  label + ' receipt association')
            reply = load(answer)
            if i:
                step = script.steps[i - 1]
                request = load(q)
                expected = dict(step.request)
                if expected['op'] == 'publish':
                    expected.pop('ticket')
                    cases.require('ticket' in request, label + ' ticket')
                    request.pop('ticket')
                cases.require('owner' in request, label + ' owner')
                request.pop('owner')
                exact(request, expected, label + ' planned command')
                exact(reply['status'], step.status, label + ' outcome')
            else:
                exact(reply['status'], 'checked', 'genesis replay')
            yield label, q, reply
        cases.require(not qs.read() and not rs.read(), 'extra selection frames')


def _normalize(value, session, key=''):
    # Session is freshly random. Every other generation, revision, request,
    # state, receipt and provider result must match exactly.
    if key == 'session':
        return 'SESSION' if value == session else value
    if key in ('owner', 'ticket') and isinstance(value, list) and len(value) == 3:
        return [_normalize(value[0], session, 'session'), value[1], value[2]]
    if key == 'issued' and isinstance(value, list):
        return [[row[0], _normalize(row[1], session, 'session'), *row[2:]] for row in value]
    if isinstance(value, dict):
        return {k: _normalize(v, session, k) for k, v in value.items()}
    if isinstance(value, list):
        return [_normalize(v, session) for v in value]
    if isinstance(value, str) and value.startswith(str(session) + ':'):
        return 'SESSION:' + value[len(str(session)) + 1:]
    return value


def compare(native_out, local_out, recipe):
    native_receipt = load((Path(native_out) / 'receipt.json').read_bytes())
    local_receipt = load((Path(local_out) / 'receipt.json').read_bytes())
    exact(native_receipt['programs'], local_receipt['programs'], 'paired producer identities')
    exact(native_receipt['command'], [x for x in local_receipt['command'] if x != '--local-bonsai'],
          'paired producer commands')
    left, right = _stream(native_out, recipe, 'native'), _stream(local_out, recipe, 'local')
    sessions = None
    count = 0
    for a, b in zip(left, right, strict=True):
        label, qa, ra = a
        exact(label, b[0], 'paired selection step identity')
        qb, rb = b[1:]
        if sessions is None:
            sessions = ra['owner'][0], rb['owner'][0]
        if qa:
            exact(_normalize(load(qa), sessions[0]), _normalize(load(qb), sessions[1]), label + ' paired request')
        exact(_normalize(ra, sessions[0]), _normalize(rb, sessions[1]), label + ' paired complete reply')
        count += 1
    return {'equal': True, 'steps': count - 1}


def crosscheck(out, recipe, first_state, second_state):
    # Compare both checked contenders AND the actual installed/reinstalled states.
    arrival = ('second', 'first') if recipe['reverse'] else ('first', 'second')
    expected = {'inspect-' + cases.A: (arrival[0], first_state if arrival[0] == 'first' else second_state),
                'inspect-' + cases.ALT: (arrival[1], first_state if arrival[1] == 'first' else second_state),
                'install-second-completed': (arrival[1], first_state if arrival[1] == 'first' else second_state),
                'install-first-received': (arrival[0], first_state if arrival[0] == 'first' else second_state),
                'reapply-first': (arrival[0], first_state if arrival[0] == 'first' else second_state),
                'same-tip-return': (arrival[0], first_state if arrival[0] == 'first' else second_state),
                'current-ticket': (arrival[0], first_state if arrival[0] == 'first' else second_state)}
    seen = set()
    for label, _, reply in _stream(out, recipe):
        if label in expected:
            name, state = expected[label]
            actual = reply['detail'] if label.startswith('inspect-') else reply['state']
            exact(actual, state, label + ' versus independent acceptance ' + name)
            seen.add(label)
    exact(seen, set(expected), 'independent acceptance comparison coverage')
    return {'equal': True, 'first': observations.digest(first_state), 'second': observations.digest(second_state)}
