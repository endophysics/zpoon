"""Qualify the isolated SpendAuth consumer, never the block publisher.

The caller first reconsumes real paired histories. A certificate is meaningful
only beside that exact parent, frame, group and ordered immutable arguments.
Wrong-message cases below are primitive controls, NOT repaired block sources.
"""
import argparse
from copy import deepcopy
from dataclasses import dataclass
import json
from pathlib import Path
from time import monotonic_ns

from bonsai_session import Session
from nu8_acceptance_campaign import wire
from nu8_acceptance_exact import exact
from nu8_acceptance_identity import dump, info
from observations import canonical_hash
from review_transport import load, require, unique

ROOT = Path(__file__).resolve().parents[1]
CRATE = ROOT / 'tools/nu8_spend_batch'
ALGORITHM = 'reddsa-0.6.1/redpallas-spendauth'
MODES = ('serial', 'audit', 'conditional')
CHUNK = {'start', 'count', 'aggregate', 'individual', 'fallback', 'discrepancy',
         'randomBytes', 'aggregateNs', 'individualNs'}


@dataclass(frozen=True)
class Trial:
    label: str
    request: dict
    reference: dict
    negative: int | None

    def issue(self, mode, width, quota):
        q = self.request
        members = [dict(index=i, key=a['rk'], **a['auth']) for i, a in enumerate(q['bundle']['actions'])]
        owner = self.reference['owner']
        group = dict(pool=q['pool'], revision=q['revision'], role='actionSignature',
                     generation=owner['generation'], session=str(owner['session']),
                     occurrence=int(q['scope']['ordinal']), source=owner['fingerprint'], context=canonical_hash(q))
        return dict(group=group, members=members, mode=mode, width=width, quota=quota)


def trials(folder):
    """Use only after the history reader has checked the original requests and native echoes."""
    for i, height in ((2, 601), (3, 602)):
        result = load(folder / f'{i}.json')
        exact([result['height'], result['status']], [height, 'ok'], 'batch source not installed')
        [attempt] = result['attempts']
        [record] = attempt['shielded']
        q = record['request']
        exact([q['pool'], q['revision'], q['scope']['job']],
              ['ironwood', 'PostNu6_3', str(attempt['generation'])], 'SpendAuth source')
        actions = q['bundle']['actions']
        exact([len(actions), len({a['rk'] for a in actions}), len({a['auth']['message'] for a in actions})],
              [2, 2, 2], 'expected two distinct keys and messages')
        ref = dict(owner=attempt['scope'], receipt=record['response'])
        yield Trial(f'h{height}', q, ref, None)
        for position in range(len(actions)):
            control = deepcopy(q)
            control['bundle']['actions'][position]['auth']['message'] = actions[1-position]['auth']['message']
            yield Trial(f'h{height}-wrong-message-{position}', control, ref, position)


def matrix(cases):
    for trial in cases:
        for width in (2, 1):
            for mode in MODES:
                yield trial, trial.issue(mode, width, 2)
        if trial.negative is not None:
            # Both failure positions must exhaust quota *before* any fallback.
            yield trial, trial.issue('conditional', 2, 1)
        else:
            yield trial, trial.issue('audit', 2, 1)
            yield trial, trial.issue('conditional', 2, 0)


def unsupported(trial):
    q = trial.issue('conditional', 2, 2)
    yield 'binding', dict(q, group=dict(q['group'], role='binding'))
    yield 'old-revision', dict(q, group=dict(q['group'], revision='PreNu6_3'))
    yield 'different-pool', dict(q, group=dict(q['group'], pool='orchard'))
    a, b = q['members']
    for name, bad in [('foreign-role', dict(b, role='binding')), ('foreign-parent', dict(b, group=q['group'])),
                      ('foreign-revision', dict(b, revision='Sapling')), ('identity-key', dict(b, key='00'*32)),
                      ('noncanonical-key', dict(b, key='ff'*32)), ('duplicated-slot', a)]:
        yield name, dict(q, members=[a, bad])
    yield 'caller-seed', dict(q, seed=1)
    yield 'caller-coefficients', dict(q, coefficients=[1, 1])
    yield 'empty', dict(q, members=[])
    yield 'zero-width', dict(q, width=0)
    yield 'oversize', dict(q, width=17)


def reference(trial, reply):
    expected = deepcopy(trial.reference['receipt'])
    expected['request'] = trial.request
    calls = expected['calls']
    exact([(c['role'], c['index']) for c in calls], [('aggregateProof', None), ('actionSignature', 0),
                                                     ('actionSignature', 1), ('binding', None)], 'role coverage')
    for c, member in zip(calls[1:-1], trial.issue('serial', 2, 2)['members'], strict=True):
        c['args'] = dict(kind='signature', **{k: member[k] for k in ('key', 'message', 'signature')})
        c['accepted'] = member['index'] != trial.negative
    exact(reply, expected, 'unchanged native individual verifier or non-SpendAuth role')
    return [c['accepted'] for c in calls[1:-1]]


def _require_echo(request, reply):
    exact(reply['request'], request, 'certificate ownership and membership')


def consume(request, reply, truth, *, encodings=None, test_draw_stop=None):
    """Separate conditional chunks from actually executed individual receipts.

    This qualification reader ALSO knows the independent answers. It reports
    disagreements in audit mode; it cannot bless a false aggregate positive.
    No output of this reader is an Acceptance.Answers or a publication ticket.
    """
    mode, width, remaining = request['mode'], request['width'], min(request['quota'], 16)
    exact(set(reply), {'request', 'algorithm', 'randomness', 'status', 'reason', 'chunks'}, 'certificate fields')
    _require_echo(request, reply)
    randomness = ('test-injected-after-freeze' if test_draw_stop is not None else
                  'none' if mode == 'serial' else 'os-after-freeze')
    exact([reply['algorithm'], reply['randomness']], [ALGORITHM, randomness], 'algorithm or entropy provenance')
    chunks = reply['chunks']
    offset = checks = fallback = randomized = discrepancies = 0
    conditional = []
    stop = 'quota' if mode != 'conditional' and remaining < len(truth) else None
    for c in chunks:
        require(stop is None and offset < len(truth), 'unissued aggregate or fallback')
        exact(set(c), CHUNK, 'chunk fields')
        part = truth[offset:offset+width]
        count = len(part)
        exact([c['start'], c['count']], [offset, count], 'missing or duplicated batch member')
        for k in ('aggregateNs', 'individualNs'):
            require(type(c[k]) is int and c[k] >= 0, 'invalid duration')
        aggregate = c['aggregate']
        if test_draw_stop is not None and offset == test_draw_stop[0]:
            exact([aggregate, c['randomBytes'], c['individual'], c['individualNs'],
                   c['fallback'], c['discrepancy']],
                  [None, test_draw_stop[1], [], 0, False, False], 'entropy failure before any individual checks')
            stop = 'entropy'
            continue
        if mode == 'serial':
            exact([aggregate, c['randomBytes'], c['aggregateNs']], [None, 0, 0], 'serial charge')
        else:
            require(type(aggregate) is bool, 'missing aggregate result')
            prefix = count if encodings is None else next(
                (i for i in range(count) if not encodings[offset + i]), count)
            # Logical consumption for a completed batch, not evidence of entropy strength.
            exact(c['randomBytes'], 16 * prefix, 'entropy debit')
            if prefix < count:
                exact(aggregate, False, 'malformed signature accepted')
            randomized += prefix
        need = mode != 'conditional' or not aggregate
        if need and remaining < count:
            stop = 'quota'
        isolate = mode == 'conditional' and need and stop is None
        exact(c['fallback'], isolate, 'suppressed or unissued fallback')
        actual = part if need and stop is None else []
        exact(c['individual'], actual, 'individual evidence or fabricated member result')
        if not actual:
            exact(c['individualNs'], 0, 'unissued individual check')
        discrepancy = aggregate is not None and bool(actual) and aggregate != all(actual)
        exact(c['discrepancy'], discrepancy, 'audit discrepancy')
        if not need:
            require(all(part), 'conditional soundness event observed')
            conditional.append([offset, count])
        discrepancies += discrepancy
        checks += len(actual)
        remaining -= len(actual)
        fallback += len(actual) if isolate else 0
        offset += count
    require(stop is not None or offset == len(truth), 'omitted chunk')
    require(test_draw_stop is None or stop == 'entropy', 'expected draw stop was not reached')
    expected = ['operational', stop] if stop is not None else ['accepted' if all(truth) else 'rejected', None]
    exact([reply['status'], reply['reason']], expected, 'operational vs semantic verdict')
    return dict(status=expected[0], reason=expected[1], conditionalRanges=conditional, individualChecks=checks,
                fallbackChecks=fallback, aggregateMembers=randomized, discrepancies=discrepancies,
                aggregateNs=sum(c['aggregateNs'] for c in chunks), individualNs=sum(c['individualNs'] for c in chunks),
                randomnessBytes=sum(c['randomBytes'] for c in chunks),
                maximumMemberVisits=len(truth) * (1 if mode == 'serial' else 2))


def _sources():
    paths = [CRATE / 'Cargo.toml', CRATE / 'Cargo.lock', *sorted((CRATE / 'src').rglob('*.rs')),
             ROOT / 'crates/shielded-native/Cargo.lock', ROOT / 'crates/shielded-native/src/protocol.rs']
    return {str(p.relative_to(ROOT)): info(p) for p in paths}


def _streams(cases):
    yield 'original', [(t.label, t.request) for t in cases]
    for mode in MODES:
        rows = [(t.label, q) for t, q in matrix(cases) if q['mode'] == mode]
        if mode == 'conditional':
            rows.extend(unsupported(cases[0]))
            rows.append(('after-refusals', cases[0].issue(mode, 2, 2)))
        yield mode, rows


def _execute(out, key, rows, binary):
    def path(name):
        return out / (key + '.' + name)
    clock = []
    before = monotonic_ns()
    with Session([binary], stdout_path=path('replies'), stderr_path=path('stderr')) as child, path('requests').open('xb') as f:
        spawned = monotonic_ns() - before
        for label, request in rows:
            t = monotonic_ns()
            payload = wire(request)
            encoding = monotonic_ns() - t
            f.write(payload)
            t = monotonic_ns()
            child.exchange(payload)
            clock.append(dict(case=label, encodeNs=encoding, exchangeNs=monotonic_ns()-t))
        child.finish()
    return dict(spawnNs=spawned, samples=clock, exit=0, files={k: info(path(k)) for k in ('requests', 'replies', 'stderr')})


def _read(out, key, rows, record):
    def path(name):
        return out / (key + '.' + name)
    exact(record['files'], {k: info(path(k)) for k in ('requests', 'replies', 'stderr')}, 'wire seals')
    exact([record['exit'], path('stderr').read_bytes()], [0, b''], 'batch process result')
    require(type(record['spawnNs']) is int and record['spawnNs'] >= 0, 'spawn timing')
    with path('requests').open('rb') as qs, path('replies').open('rb') as rs:
        for i, ((label, q), clock) in enumerate(zip(rows, record['samples'], strict=True)):
            request, reply = qs.readline(), rs.readline()
            exact(request, wire(q), 'original-derived batch job')
            exact(clock['case'], label, 'sample label')
            require(reply.endswith(b'\n') and all(type(clock[x]) is int and clock[x] >= 0 for x in ('encodeNs', 'exchangeNs')),
                    'missing frame or timing')
            yield label, q, json.loads(reply, object_pairs_hook=unique), dict(**clock, cold=(i == 0),
                requestBytes=len(request), responseBytes=len(reply))
        require(not qs.read() and not rs.read(), 'extra frames')


def check(out, paired, cases):
    record = load(out / 'run.json')
    exact(record['protocol'], ALGORITHM, 'pilot identity')
    exact(record['sources'], _sources(), 'selected source drift')
    prior = load(paired / 'identity.json')
    exact(record['parent'], {k: prior[k] for k in ('specification', 'workload')}, 'workload identity')
    exact(record['individual'], prior['realization']['shielded'], 'individual binary')
    exact(set(record['processes']), {'original', *MODES}, 'strategy inventory')
    truths, results, denied = {}, [], []
    by_name = {t.label: t for t in cases}
    for key, rows in _streams(cases):
        for label, q, reply, clock in _read(out, key, rows, record['processes'][key]):
            if key == 'original':
                truths[label] = reference(by_name[label], reply)
            elif label not in by_name and label != 'after-refusals':
                exact(set(reply), {'status', 'reason'}, 'out-of-domain reply')
                require(reply['status'] == 'unsupported' and reply['reason'], 'unsupported scope admitted')
                denied.append(label)
            else:
                trial = cases[0] if label == 'after-refusals' else by_name[label]
                outcome = consume(q, reply, truths[trial.label])
                results.append(dict(**clock, mode=key, width=q['width'], quota=q['quota'], **outcome,
                                    origin='accepted-job' if trial.negative is None else 'primitive-negative'))
    report = dict(algorithm=ALGORITHM, samples=results, refused=denied,
                  scope='isolated actionSignature consumer, no state or individual evidence from aggregate success')
    if (out / 'comparison.json').exists():
        exact(load(out / 'comparison.json'), report, 'batch results or counters')
    return report


def run(out, paired, cases, binary, individual):
    import nu8_parallel_history as history

    prior = load(paired / 'identity.json')
    expected = prior['realization']['shielded']
    exact(info(individual), {k: expected[k] for k in ('bytes', 'sha256')}, 'individual executable changed')
    out.mkdir(parents=True, exist_ok=False)
    inputs = _sources()
    identifier = info(binary)
    records = {key: _execute(out, key, rows, individual if key == 'original' else binary)
               for key, rows in _streams(cases)}
    exact(info(binary), identifier, 'batch binary drift')
    exact(info(individual), {k: expected[k] for k in ('bytes', 'sha256')}, 'individual binary drift')
    dump(out / 'run.json', dict(protocol=ALGORITHM, host=history._host(), sources=inputs,
         parent={k: prior[k] for k in ('specification', 'workload')}, binary=dict(path=str(binary), **identifier),
         individual=expected, processes=records))
    result = check(out, paired, cases)
    dump(out / 'comparison.json', result)
    return result


def main():
    import nu8_parallel_history as history

    p = argparse.ArgumentParser(description=__doc__)
    modes = p.add_subparsers(dest='operation', required=True)
    for op in ('run', 'check'):
        cmd = modes.add_parser(op)
        cmd.add_argument('--issued-contract', type=Path, help='contract in force when the paired histories were issued')
        for k in ('inputs', 'products', 'paired', 'out', *(('binary', 'individual') if op == 'run' else ())):
            cmd.add_argument('--' + k, required=True, type=Path)
    args = p.parse_args()
    history.check(args.inputs, args.products, args.paired, issued_contract=args.issued_contract)
    cases = list(trials(args.paired / 'older-native-serial'))
    result = (run(args.out, args.paired, cases, args.binary.resolve(), args.individual.resolve())
              if args.operation == 'run' else check(args.out, args.paired, cases))
    print(json.dumps({'samples': len(result['samples']), 'refusals': result['refused'], 'scope': result['scope']}))


if __name__ == '__main__':
    main()
