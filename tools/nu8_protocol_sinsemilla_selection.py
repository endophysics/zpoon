#!/usr/bin/env python3
"""Exercise and read a source-bound cross-activation local-tree publication."""
import argparse
import json
from hashlib import sha256
from itertools import islice
from pathlib import Path

from nu8_protocol_sinsemilla import (
    ROLE_LAYOUT, ROOT, Session, Trees, digest, exact, file_info, header, load, meta, program,
    projection, require, save, selected_trace, tree_and_cache, wire,
)
from nu8_funded_prefix_mine import decode
from nu8_selection_scenarios import block_frame, historical, raw
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier
from v7_state_tree_reference import verify_runtime_trace

FORMAT = 'nu8-protocol-sinsemilla-selection-v1'
LIGHT = ('live-h600','live-h601','live-h602','live-h603-mixed','live-h604-continuation')
HEAVY = 'alternate-h600'
CUT = 505


def issue_inputs(out, args):
    p = args.inputs / 'LivePrefix'
    fork = args.inputs / 'Deployment/fork'
    fixed = {name: path for name, path in {
        'root': p / 'h505.json', 'light599': p / 'h599.json', 'heavy599': fork / 'parent.json',
        'heavy600': args.inputs / 'Campaign/fork-00-a600-original.json',
        'light602': args.inputs / 'Campaign/funded-05-live-h602.json',
    }.items()}
    for name, path in fixed.items():
        (out / (name + '.json')).write_bytes(path.read_bytes())
    light = historical(p / 'advance.jsonl', 1, 599)
    heavy = historical(fork / 'advance.jsonl', 1, 599)
    require(all(light[h] == heavy[h] for h in range(1, CUT + 1)), 'historical source before the common cut')
    require(light[CUT + 1] != heavy[CUT + 1], 'no historical fork')
    advance = out / 'through505.jsonl'
    with (p / 'advance.jsonl').open('rb') as original, advance.open('xb') as selected:
        selected.writelines(islice(original, CUT))
    original = args.inputs / 'MixedFixtures'
    post = {name: block_frame((original / (name + '.raw')).read_bytes()) for name in LIGHT[:3]}
    post[HEAVY] = block_frame(bytes.fromhex((fork / 'h600.hex').read_text()))
    manifest = args.funded / 'manifest.json'
    require(digest(manifest) == args.manifest_sha256, 'foreign funded fixture manifest')
    (out / 'funded.json').write_bytes(manifest.read_bytes())
    for name, witness in load(manifest)['cases'].items():
        path = args.funded / witness['file']
        require(name in LIGHT[3:] and path.name == witness['file'] and digest(path) == witness['sha256'],
                'funded continuation source identity')
        post[name] = block_frame(path.read_bytes(), witness['receivedAt'])
    picked = {'light': [light[h] for h in range(CUT + 1, 600)], 'heavy': [heavy[h] for h in range(CUT + 1, 600)],
              'modern': post}
    save(out / 'originals.json', picked)
    return picked, p / 'initialize.jsonl', advance, {k: file_info(v) for k,v in fixed.items()}


def old_rounds(oracle, attempt, frame, parent, trees, job):
    """Reconstruct the original schedule from the retained frontier and raw leaves."""
    data = raw(frame)
    block, checksum = header(data), sha256(data).hexdigest()
    effects, _ = projection._note_effects(projection._parsed(data))
    operations = []
    child = {}
    for pool, kind in (('orchard',12),('ironwood',16)):
        leaves = effects[pool]['leaves']
        prior = trees[pool]
        next_ = oracle.append(pool, prior, leaves)
        receipt, = (r for r in frame['finalize']['receipts'] if r['job']['kind'] == kind)
        owner = receipt['job']
        exact((owner['blockHash'],owner['parentHash'],owner['rawSha256'],owner['height'],owner['profileSha256']),
              (block,parent,checksum,attempt['height'],attempt['profile']), 'historical append receipt owner')
        exact((receipt['code'],owner[pool + 'Frontier'],receipt[pool + 'Frontier'],receipt[pool + 'Root']),
              ('ok',prior['frontier'],next_['frontier'],projection._display(next_['root'])), 'historical compared frontier and root')
        child[pool] = next_
        operations.append((pool,prior,leaves,next_))
    trace = selected_trace(attempt)
    verify_runtime_trace(trace, operations, job=job, candidate=block, parent=parent, raw_sha256=checksum,
                         transcript=oracle)
    return child,len(trace)


def evaluate(out, event, oracle, identity, inputs):
    reply = event()
    root = load(out / 'root.json')['state']
    exact((reply['height'],reply['status'],reply['rank'],reply['state']['historical'],reply['issued']),
          (CUT,'checked',0,root,[]), 'common cut and empty publication spine')
    session = reply['owner'][0]
    exact(reply['owner'],[session,CUT,0],'initial session owner')
    exact((reply['tip'],reply['work']), (meta(reply['state'])['tip'],str(meta(reply['state'])['chainWork'])), 'root reporting')
    issued = []
    historical_trees = {'root': {p: v for p,v in projection._pool_trees(meta(reply['state'])).items() if p != 'sapling'}}
    ranks = {'root': 0}
    states = {'root': reply['state']}
    base_score = int(reply['work'])
    scores = {'root': base_score}
    hashes = {'root': reply['tip']}
    frames = {}
    caches = {}
    epochs = HistoryEpoch(3,projection.BRANCH)
    snapshots = {}
    widths = identity['width']
    funded = load(out / 'funded.json')['cases']
    attempts_checked = {'old': 0, 'new': 0, 'rounds': 0}
    path_to = {'root': []}
    originals = {}
    contenders = ['root']
    active = 'root'

    def common_prefix(left, right):
        a,b = path_to[left],path_to[right]
        return next((i for i,(l,r) in enumerate(zip(a,b)) if originals[l] != originals[r]),min(len(a),len(b)))

    def check_roster(row, status):
        expected = [dict(rank=ranks[name],height=CUT+len(path_to[name]),tip=hashes[name],
                         phase='modern' if CUT+len(path_to[name]) >= 600 else 'historical',
                         work=str(scores[name]),cut=CUT+common_prefix(active,name),status=status)
                    for name in reversed(contenders)]
        exact(row['checked'],expected,'complete checked contender roster')

    check_roster(reply,'missingAnchor')

    def send(op, status, *, full=False, **fields):
        nonlocal reply
        before = reply
        req = dict(op=op, owner=before['owner'], observe=full, **fields)
        reply = event(req)
        if reply['status'] != status:
            raise ValueError(f'{op}: got {reply["status"]}, expected {status}: {reply["detail"]}')
        require(reply['owner'][0] == session, 'session replaced')
        if not full:
            exact((reply['issued'],reply['checked']),(None,None),'compact report must not fabricate issuance or roster')
        if op != 'publish' or status == 'stale':
            exact((reply['height'],reply['tip'],reply['work']),
                  (before['height'],before['tip'],before['work']), 'nonpublication changed active branch')
        if op in ('receive', 'plan', 'inspect', 'policy'):
            require(not reply['attempts'] and reply['owner'][1] == before['owner'][1], 'non-validation command entered checker')
        exact(reply['owner'][2],before['owner'][2] + int(op in ('receive','policy','check')), 'journal revision')
        return before,reply

    def verify(attempt, name, parent, generation, *, late=False):
        frame = frames[name]
        number = CUT + len(path_to[name])
        exact((attempt['parent'],attempt['receivedAt'],attempt['height'],attempt['profile']),
              (hashes[parent],frame['receivedAt'],number,meta(states['root'])['profileSha256']), 'selected original parent/clock')
        data = originals[name]
        if number < 600:
            exact((attempt['status'],attempt['session'],attempt['raw']),
                  ('ok',session,sha256(data).hexdigest()), 'historical authorization and original owner')
            attempts_checked['old'] += 1
            child,count = old_rounds(oracle,attempt,frame,hashes[parent],historical_trees[parent],attempts_checked['old'])
            if name in historical_trees:
                exact(child,historical_trees[name],'replacement historical frontier')
            else:
                historical_trees[name] = child
            attempts_checked['rounds'] += count
            return
        prev = caches[parent] if parent in caches else HistoryFrontier(epochs)
        attempts_checked['new'] += 1
        parsed, effects, child, cache, roles = tree_and_cache(
            oracle,states[parent],data,frame['receivedAt'],attempt,prev,
            session=session,generation=generation,job=attempts_checked['new'],width=widths,late=late)
        attempts_checked['rounds'] += len(attempt['action'])
        continuation = cache.cache()
        for field in ('height','historyChild','effects','treeRoots'):
            if name in funded:
                expected = {'height': number, 'historyChild': continuation['root'], 'effects': effects,
                            'treeRoots': {k: v['root'] for k,v in child.items()}}
                exact(expected[field],funded[name][field],f'{name} independently issued {field}')
        if name == LIGHT[3]:
            for pool in ('orchard','ironwood'):
                leaves = effects[pool]['leaves']
                observed = [r for r in roles['redpallas'] if r['pool'] == pool]
                require(len(set(leaves)) == len(leaves) == 2 and child[pool]['root'] !=
                        projection._pool_trees(meta(states[parent]))[pool]['root'], f'{pool} root/carry control')
                exact([r['index'] for r in observed], [0,1,None], 'original per-pool signatures')
                require(len({r['message'] for r in observed}) == 3, 'per-site message separation')
        if name in states:
            projection.check_child(out,states[parent],states[name],name,data,number,continuation,parsed=parsed,child_trees=child)
        caches[name] = cache
        return parsed, child, continuation

    def admit(name,parent,frame, inspect=None):
        original = raw(frame)
        notice = frame if 'request' not in frame else block_frame(original,frame['receivedAt'])
        frames[name] = frame
        originals[name] = original
        path_to[name] = [*path_to[parent],name]
        hashes[name] = header(original)
        scores[name] = scores[parent] + (1 << 256) // (decode(int.from_bytes(original[104:108],'little')) + 1)
        _,rx = send('receive','pending',parent=ranks[parent],notice=notice)
        ranks[name] = rx['rank']
        exact(ranks[name],len(ranks)-1,'first reception rank')
        start,rx = send('check','checked',rank=ranks[name],block=frame,budget=1)
        exact(rx['owner'][1],start['owner'][1]+1,'read-only check consumed exact generation')
        a, = rx['attempts']
        exact((a['generation'],a['status']), (start['owner'][1],'ok'), 'new checked generation')
        expectation = verify(a,name,parent,start['owner'][1])
        if inspect:
            _,snapshot = send('inspect','checked',rank=ranks[name])
            states[name] = s = snapshot['detail']
            exact((meta(s)['tip'],int(meta(s)['chainWork'])), (hashes[name],scores[name]), 'checked path exact work/state')
            if inspect != 'modern':
                prior = load(out / (inspect + '.json'))
                exact(s['historical'] if 'state' in prior else s, prior.get('state',prior.get('observed')), 'retained independent state')
            if name in historical_trees:
                exact(historical_trees[name],
                      {p: t for p,t in projection._pool_trees(meta(s)).items() if p != 'sapling'},
                      'independently observed historical named frontier state')
            if expectation:
                parsed, child, cache = expectation
                projection.check_child(out, states[parent],s,name,original,a['height'],cache,parsed=parsed,child_trees=child)
        contenders.append(name)

    def historical_lane(which):
        parent = 'root'
        track = []
        for h, f in enumerate(inputs[which], CUT + 1):
            name = which + str(h)
            admit(name,parent,f,inspect=name if h == 599 else None)
            track.append((name,parent))
            parent = name
        return track

    def publish(name, path, *, late=False):
        nonlocal issued,active
        # The selected research policy retains every observed branch at or
        # above CUT without a rollback limit. Equal work prefers first receipt.
        winner = max(contenders,key=lambda n: (scores[n],-ranks[n]))
        exact(name,winner,'greatest reconstructed contender')
        _, plan = send('plan','checked')
        exact(plan['ticket']['rank'],ranks[winner],'greatest eligible path')
        owner = plan['ticket']['owner']
        exact(owner,plan['owner'],'published ticket owner')
        selected = [ranks[n] for n in path_to[name]]
        common = common_prefix(active,name)
        exact(plan['ticket']['cut'], CUT+common, 'placed common retained cut')
        exact([ranks[item] for item,_ in path],selected[common:][:len(path)],'publication targets original suffix')
        start, result = send('publish','blocked' if late else 'published',full=True,ticket=owner,budget=len(path)+int(late))
        exact(result['progress'], len(path) - int(late), 'atomic cross-activation replay progress')
        exact(result['owner'][1], start['owner'][1] + len(path), 'retired publication generations')
        for i, ((item,parent), a) in enumerate(zip(path,result['attempts'],strict=True)):
            failed = late and i == len(path)-1
            exact(a['generation'],start['owner'][1]+i,'fresh replay generation')
            verify(a,item,parent,start['owner'][1]+i,late=failed)
            if failed:
                exact((a['reason'], a['stages'][-1]), ('late comparison unavailable','comparison:late'),
                      'late failure missing after action tree work')
        if not late:
            exact(len(path),len(selected)-common,'complete successful replacement suffix')
            issued = issued[:common] + [[ranks[n],session,start['owner'][1]+i,frames[n]['receivedAt']]
                                         for i,(n,_) in enumerate(path)]
            active = name
            exact((result['tip'],result['height'],result['work']),
                  (hashes[name],CUT+len(selected),str(scores[name])),'published winning tip')
        exact(result['issued'],issued,'complete chronological published issuance spine')
        check_roster(result,'checked')
        label = 'late' if late else name
        snapshots[label] = sha256(wire(result['state'])).hexdigest()
        return owner,result['state']

    send('policy','checked',limits={'anchor':'research','retainedFrom':CUT,'maxUndo':None})
    light = historical_lane('light')
    parent = light[-1][0]
    for name in LIGHT[:2]:
        admit(name,parent,inputs['modern'][name],inspect='modern')
        light.append((name,parent))
        parent = name
    _, current = publish(parent,light)
    exact(current,states[parent],'published light early prefix')
    suffix = []
    for name in LIGHT[2:]:
        admit(name,parent,inputs['modern'][name],inspect='light602' if name == LIGHT[2] else 'modern')
        suffix.append((name,parent))
        parent = name
    stale, unchanged = publish(parent,suffix[:-1],late=True)
    exact(current,unchanged,'late failure preserves complete active path')
    before, blocked = send('publish','stale',ticket=stale,budget=1)
    exact((blocked['attempts'],blocked['progress'],blocked['owner']),([],0,before['owner']),
          'retired publication ticket re-entered checker or consumed an owner')
    _, selected = publish(parent,suffix)
    exact(selected,states[parent],'healthy replay publishes the complete mixed child continuation')
    heavy = historical_lane('heavy')
    alternate = heavy[-1][0]
    admit(HEAVY,alternate,inputs['modern'][HEAVY],inspect='heavy600')
    heavy.append((HEAVY,alternate))
    require(scores[HEAVY] > scores[parent], 'alternate not a greater-work original')
    _, switched = publish(HEAVY,heavy)
    exact(switched,states[HEAVY],'cross activation publishes complete independent alternate')
    require(all(meta(selected)[k + 'Root'] != meta(switched)[k + 'Root'] for k in ('orchard','ironwood')),
            'cross-activation replacement did not change both named roots')
    return {'state': snapshots, 'checked': attempts_checked, 'work': {'light': scores[parent], 'heavy': scores[HEAVY]},
            'heights': [meta(selected)['height'],meta(switched)['height']], 'commonHeight': CUT}


def run(args):
    out = args.out.resolve()
    out.mkdir()
    inputs, init, advance, fixed = issue_inputs(out,args)
    providers = {k: args.providers / f'target-{slot}' / 'release' / exe for k,(slot,exe) in ROLE_LAYOUT.items()}
    binaries = {k: program(v) for k,v in providers.items()}
    lock = ROOT / 'crates/bonsai-native/Cargo.lock'
    options = ['--late-recheck','603','--parallel',str(args.width),'--local-sinsemilla','--local-bonsai']
    cmd = [str(args.worker),*options,str(projection.LIVE_PROFILE),str(init),str(advance),
           *(str(providers[k]) for k in ('sha','blake','native','pq')),binaries['pq']['sha256'],digest(lock),
           str(providers['shielded']),str(CUT)]
    identity = {'schema': FORMAT,'revision':args.revision,'programs':binaries,'worker':program(args.worker),
                'width':args.width,'options':options,'profile':file_info(projection.LIVE_PROFILE),'initialize':file_info(init),
                'bonsaiLock':file_info(lock),'fundedManifest': args.manifest_sha256,'originalStates':fixed}
    save(out / 'identity.json',identity)
    with Session(cmd,cwd=ROOT,timeout=args.timeout,step_timeout=min(300,args.timeout),
                 stdout_path=out / 'stdout.jsonl',stderr_path=out / 'stderr') as child, \
         (out / 'requests.jsonl').open('xb') as requests, Trees(providers['native']) as oracle:
        def event(req=None):
            if req is None:
                return child.receive()
            row = wire(req)
            requests.write(row)
            requests.flush()
            return child.exchange(row)
        save(out / 'readback.json',evaluate(out,event,oracle,identity,inputs))
        child.finish()
        save(out / 'compressions.json',oracle.export())
    save(out / 'seal.json',{p.name:file_info(p) for p in sorted(out.iterdir())})


def read(out):
    exact({p.name:file_info(p) for p in sorted(out.iterdir()) if p.name != 'seal.json'},load(out / 'seal.json'),'campaign members')
    identity = load(out / 'identity.json')
    require(identity['schema'] == FORMAT and digest(out / 'funded.json') == identity['fundedManifest'],'funded identity')
    exact({name:file_info(out / (name+'.json')) for name in identity['originalStates']},
          identity['originalStates'],'independent observed states')
    with (out / 'requests.jsonl').open('rb') as qs, (out / 'stdout.jsonl').open('rb') as rs, \
         Trees(transcript=load(out / 'compressions.json')) as oracle:
        def event(req=None):
            if req is not None:
                exact(next(qs),wire(req),'selection source request')
            return json.loads(next(rs))
        expected = evaluate(out,event,oracle,identity,load(out / 'originals.json'))
        require(not qs.read(1) and not rs.read(1),'surplus selection tape')
    exact(expected,load(out / 'readback.json'),'detached cross-activation readback')
    print(json.dumps(expected,sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation',required=True)
    live = sub.add_parser('run')
    for name in ('out','inputs','providers','worker','funded'):
        live.add_argument('--'+name,type=Path,required=True)
    live.add_argument('--manifest-sha256',required=True)
    live.add_argument('--revision',required=True)
    live.add_argument('--width',type=int,choices=range(1,9),default=4)
    live.add_argument('--timeout',type=float,default=1200)
    offline = sub.add_parser('read')
    offline.add_argument('out',type=Path)
    args = parser.parse_args()
    if args.operation == 'run':
        run(args)
    else:
        read(args.out)
