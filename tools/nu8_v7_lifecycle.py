#!/usr/bin/env python3
"""Run/read the two funded V7 Actions through the actual selection and formal-check routes."""
import argparse
import hashlib
import json
from pathlib import Path

from nu8_reports import report_file


NAMES = ('live-h600', 'live-h601', 'live-h602', 'live-h603-mixed', 'live-h604-continuation')
FUNDED = '1e69cdf20d17bfb4303c45dc1c10f001e0f301e9371a6e2b9906726dabc666ce'
INIT = '593bee63dce9fc7066da480cdbaa105663ea7026dbed6e28a5ae3d3a8dd95bf1'
PROFILE = 'f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7'


def require(condition, why):
    if not condition:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def reverse(word):
    return bytes.fromhex(word)[::-1].hex()


def read_json(path):
    return json.loads(path.read_bytes())


def lines(path):
    return [report.body for report in report_file(path)]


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
    def state(row, field):
        hist = row[field]['historical']
        return hist['snapshot'][0]['state'], hist['maps']
    parent_state, parent_maps = state(replies[8], 'detail')
    spend_state, spend_maps = state(replies[11], 'detail')
    next_state, next_maps = state(published, 'state')
    for s, case in ((spend_state, spend), (next_state, continuation)):
        require(s['tip'] == case['tip'] and s['history']['root'] == case['historyChild']
                and s['nsmValueBalance'] == case['economics']['reserve'], 'installed original ledger/MMR')
    require(parent_state['history']['root'] == spend['historyParent'], 'wrong retained predecessor MMR')
    for name in ('orchard', 'ironwood', 'sapling'):
        root_key = name + 'Root'
        require((reverse(parent_state[root_key]), reverse(spend_state[root_key]), reverse(next_state[root_key])) ==
                (spend['before'][name], spend['treeRoots'][name], continuation['treeRoots'][name]), 'wrong owning tree')
        # All prior keys and all original physical effects survive the continuation.
        map_key = name + 'Nullifiers'
        earlier = dict(parent_maps[map_key])
        original = {reverse(k): reverse(k) for k in spend['effects'][name]['nullifiers']}
        require(not earlier.keys() & original.keys()
                and earlier | original == dict(spend_maps[map_key]) == dict(next_maps[map_key]), 'wrong nullifier writes')
        leaf_key = name + 'LeafCount'
        require(parent_state[leaf_key] + len(spend['effects'][name]['leaves']) ==
                spend_state[leaf_key] == next_state[leaf_key], 'wrong commitment positions')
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
            require(o['height'] == 603 and o['original'] == reverse(spend['sha256']) and o['candidate'] == reverse(spend['tip']),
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
            start, stop = map(int, owner['source'])
            proof_start, proof_stop = map(int, owner['proofs'][0])
            require(owner['ordinal'] == '1' and owner['cut']['parentId'] == reverse(spend['parent'])
                    and owner['cut']['profile'] == PROFILE and owner['cut']['height'] == '603'
                    and owner['cut']['revision'] == 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'
                    and 1487 < start <= proof_start < proof_stop <= stop == len(candidate)
                    and candidate[proof_start:proof_stop].hex() == bundle['proof'], 'foreign original proof span or transaction context')
            require(len(owner['records']) == 3, 'missing original authorization spans')
            messages = [a['auth'] for a in bundle['actions']] + [bundle['binding']]
            for record, signature in zip(owner['records'], messages, strict=True):
                istart, istop = map(int, record[0])
                sigstart, sigstop = map(int, record[1])
                require(proof_stop <= istart < istop == sigstart < sigstop <= stop
                        and candidate[istart:istop] == bytes(1)
                        and candidate[sigstart:sigstop].hex() == signature['signature'], 'wrong original signature span')
            response = attempt['shielded'][o['index']]
            require(response['request'] == response['response']['request'] == source, 'foreign native evidence owner')
            calls = response['response']['calls']
            require([(x['role'],x['index'],x['accepted']) for x in calls] ==
                    [('aggregateProof',None,True),('actionSignature',0,True),('actionSignature',1,True),('binding',None,True)]
                    and calls[0]['args'] == {'kind':'proof','instances':o['matrix'],'proof':bundle['proof']},
                    'wrong native proof matrix, role or verdict')
            local = [r for r in attempt['redpallas'] if r['job'] == o['index']]
            require(len(local) == 3, 'missing deterministic local evidence')
            for n, (sig, native, observation) in enumerate(zip(messages, calls[1:], local, strict=True)):
                key = bundle['actions'][n]['rk'] if n < 2 else response['response']['derived']
                require(native['args'] == {'kind':'signature','key':key,**sig} and
                        {r: observation[r] for r in ('key','message','signature','index','role','transaction','pool','accepted','native')} ==
                        {'key':key,**sig,'index':native['index'],'role':native['role'],'transaction':1,
                         'pool':name,'accepted':True,'native':True}, 'native/local site scope disagreement')
            require(reverse(bundle['anchor']) in dict(parent_maps[name + 'Anchors']), 'not a parent anchor')
            require(spend_state[name + 'ValueBalance'] == parent_state[name + 'ValueBalance'] - bundle['balance'] ==
                    next_state[name + 'ValueBalance'], 'wrong installed pool contribution')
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
