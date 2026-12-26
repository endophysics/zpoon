#!/usr/bin/env python3
"""Run/read the two funded V7 Actions through the actual selection and formal-check routes."""
import argparse
import hashlib
import json
from pathlib import Path


NAMES = ('live-h600', 'live-h601', 'live-h602', 'live-h603-mixed', 'live-h604-continuation')
FUNDED = '1e69cdf20d17bfb4303c45dc1c10f001e0f301e9371a6e2b9906726dabc666ce'
INIT = '593bee63dce9fc7066da480cdbaa105663ea7026dbed6e28a5ae3d3a8dd95bf1'
PROFILE = 'f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7'


def require(condition, why):
    if not condition:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def lines(path):
    with path.open('rb') as f:
        return [json.loads(row) for row in f]


def run(args):
    from nu8_protocol_sinsemilla import ROOT, Session, ROLE_LAYOUT, file_info, program, wire

    prefix, selected, providers, worker, out = (getattr(args, name).resolve() for name in
                                                ('prefix', 'selected', 'providers', 'worker', 'out'))
    profile = ROOT / 'fixtures/nu8-acceptance/configured-regtest-nu8-history.json'
    lock = ROOT / 'crates/bonsai-native/Cargo.lock'
    programs = {k: providers / f'target-{slot}' / 'release' / exe for k, (slot, exe) in ROLE_LAYOUT.items()}
    initialize = prefix / 'initialize.jsonl'
    advance = prefix / 'advance.jsonl'
    require(digest(initialize.read_bytes()) == INIT and digest(profile.read_bytes()) == PROFILE,
            'foreign historical deployment or genesis')
    manifest = (selected / 'funded.json').read_bytes()
    require(digest(manifest) == FUNDED, 'foreign funded source manifest')
    originals = read_json(selected / 'originals.json')['modern']
    out.mkdir()
    (out / 'funded.json').write_bytes(manifest)
    (out / 'suffix.json').write_bytes(wire({name: originals[name] for name in NAMES}))
    options = ['--parallel', '4', '--local-sinsemilla', '--local-bonsai']
    identity = dict(schema='v7-lifecycle-v1', revision=args.revision, worker=program(worker),
                    programs={k: program(v) for k, v in programs.items()}, genesis=file_info(initialize),
                    advance=file_info(advance), profile=file_info(profile), lock=file_info(lock), options=options)
    (out / 'identity.json').write_bytes(wire(identity))
    cmd = [str(worker), str(out / 'observer.jsonl'), '603', *options, str(profile), str(initialize), str(advance),
           *(str(programs[k]) for k in ('sha','blake','native','pq')), identity['programs']['pq']['sha256'],
           digest(lock.read_bytes()), str(programs['shielded']), '599']
    with Session(cmd, cwd=ROOT, timeout=args.timeout, step_timeout=args.timeout,
                 stdout_path=out / 'stdout.jsonl', stderr_path=out / 'stderr') as child, \
         (out / 'requests.jsonl').open('xb') as tape:
        row = child.receive()

        def send(op, status, *, observe=False, **fields):
            nonlocal row
            request = wire(dict(op=op, owner=row['owner'], observe=observe, **fields))
            tape.write(request)
            row = child.exchange(request)
            require(row['status'] == status, (op, status, row['status'], row['attempts'][-1:] if row['attempts'] else []))
            return row

        require(row['height'] == 599, 'missing replayed activation predecessor')
        send('policy', 'checked', limits=dict(anchor='research', retainedFrom=599, maxUndo=None))
        parent = 0
        for name in NAMES:
            block = originals[name]
            parent = send('receive', 'pending', parent=parent, notice=block)['rank']
            send('check', 'checked', rank=parent, block=block, budget=1)
            if name in NAMES[2:4]:
                send('inspect', 'checked', observe=True, rank=parent)
        plan = send('plan', 'checked')['ticket']
        send('publish', 'published', observe=True, ticket=plan['owner'], budget=len(NAMES))
        # A previous live owner must fail *before* a stale saved ticket could re-enter validation.
        req = wire(dict(op='publish', owner=plan['owner'], observe=False, ticket=plan['owner'], budget=1))
        tape.write(req)
        stale = child.exchange(req)
        require(stale['status'] == 'stale' and not stale['attempts'], 'stale owner entered validation')
        child.finish()


def read(out):
    manifest_bytes = (out / 'funded.json').read_bytes()
    require(digest(manifest_bytes) == FUNDED, 'funded original identity')
    manifest = json.loads(manifest_bytes)
    scope = read_json(out / 'suffix.json')
    require(set(scope) == set(NAMES), 'wrong suffix inventory')
    identity = read_json(out / 'identity.json')
    require(identity['schema'] == 'v7-lifecycle-v1' and identity['genesis']['sha256'] == INIT
            and identity['profile']['sha256'] == PROFILE, 'foreign producer context')
    req, replies = lines(out / 'requests.jsonl'), lines(out / 'stdout.jsonl')
    obs = lines(out / 'observer.jsonl')
    require(replies[0]['height'] == 599 and len(req) == 16 and len(replies) == len(req) + 1, 'selection tape inventory')
    expected_ops = ['policy', 'receive', 'check', 'receive', 'check', 'receive', 'check', 'inspect',
                    'receive', 'check', 'inspect', 'receive', 'check', 'plan', 'publish', 'publish']
    require([q['op'] for q in req] == expected_ops, 'selection request order')
    require([q['block'] for q in req if q['op'] == 'check'] == [scope[name] for name in NAMES], 'original suffix changed')
    for i, (q, before, after) in enumerate(zip(req,replies,replies[1:])):
        if i < len(req)-1:
            require(q['owner'] == before['owner'], 'foreign selection owner')
            status = {'receive': 'pending', 'publish': 'published'}.get(q['op'], 'checked')
            require(after['status'] == status, 'failed expected selection step')
        else:
            require(after['status'] == 'stale' and not after['attempts'] and after['owner'] == before['owner'],
                    'stale owner changed state or reentered a checker')
    spend, continuation = [manifest['cases'][name] for name in NAMES[-2:]]
    published = replies[-2]
    require(published['height'] == 604 and published['tip'] == continuation['tip'] and published['progress'] == 5,
            'wrong published path')
    candidate = bytes.fromhex(scope[NAMES[-2]]['sourceHex'])
    require(digest(candidate) == spend['sha256'] and scope[NAMES[-2]]['receivedAt'] == spend['receivedAt'],
            'foreign original funded block')
    probe_attempts = [at for row in (replies[10], published) for at in row['attempts'] if at['height'] == 603]
    require(len(probe_attempts) == 2 and len(obs) == 4, 'wrong Action execution inventory')
    require(len({o['job'] for o in obs}) == 2, 'missing fresh publication observations')
    for attempt in probe_attempts:
        require(attempt['status'] == 'ok' and attempt['parent'] == spend['parent']
                and attempt['profile'] == PROFILE and attempt['actionMode'] == 'local-sinsemilla'
                and attempt['receivedAt'] == spend['receivedAt'], 'foreign executed prepared context')
        matching = [o for o in obs if o['job'] == attempt['generation']]
        require(len(matching) == 2 and {o['pool'] for o in matching} == {3,4}, 'wrong owning-pool inventory')
        for o in matching:
            name = {3:'orchard',4:'ironwood'}[o['pool']]
            frozen = spend['effects'][name]
            source = o['source']
            bundle = source['bundle']
            owner = source['scope']
            require(o['height'] == 603 and o['original'] == spend['sha256'] and o['candidate'] == bytes.fromhex(spend['tip'])[::-1].hex(),
                    'observer scope not the accepted original')
            require(source['pool'] == name and source['revision'] == 'PostNu6_3', 'wrong circuit or pool')
            require(o['native'] == [True]*4 and o['formal'] is True, 'native/formal verifier execution missing')
            require(o['controls'] == {key: True for key in ('distinguishable', 'swappedRowsRejected', 'swappedSignaturesRejected',
                        'swappedMessagesRejected', 'spendInsteadOfBindingMessageRejected')}, 'association control did not separate')
            require(len(bundle['actions']) == len(o['matrix']) == 2 and len({bundle['binding']['message'],
                        *(a['auth']['message'] for a in bundle['actions'])}) == 3, 'missing separate binding/Action messages')
            require(digest(bytes.fromhex(bundle['proof'])) == o['proofSha256'], 'formal proof not the original payload')
            require([a['nf'] for a in bundle['actions']] == frozen['nullifiers'] and
                    [a['cmx'] for a in bundle['actions']] == frozen['leaves'], 'original physical events changed')
            for i, (action, matrix) in enumerate(zip(bundle['actions'], o['matrix'], strict=True)):
                require(len(matrix) == 10 and (matrix[0], matrix[3], matrix[6]) ==
                        (bundle['anchor'], action['nf'], action['cmx']), ('misassociated proof row', name, i))
            require(owner['ordinal'] > 0 and candidate[owner['start']:owner['stop']].hex() == owner['source'],
                    'typed owner not the original block interval')
    print(json.dumps({'pools': ['orchard','ironwood'], 'observations': len(obs), 'published': continuation['tip'],
                      'nativeAndFormal': True, 'separateScopeAndReceipt': True, 'stale': True}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation', required=True)
    live = sub.add_parser('run')
    for name in ('prefix','selected','providers','worker','out'):
        live.add_argument('--'+name, type=Path, required=True)
    live.add_argument('--revision', required=True)
    live.add_argument('--timeout', type=int, default=400)
    saved = sub.add_parser('read')
    saved.add_argument('out', type=Path)
    args = parser.parse_args()
    if args.operation == 'run':
        run(args)
    read(args.out)


if __name__ == '__main__':
    main()
