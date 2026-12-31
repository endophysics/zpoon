#!/usr/bin/env python3
"""Exercise and read a source-bound cross-activation local-tree publication."""
import argparse
import json
from hashlib import sha256
from itertools import islice
from pathlib import Path

from nu8_protocol_sinsemilla import (
    ROLE_LAYOUT, ROOT, Session, Trees, digest, exact, file_info, header, historical_state, load, meta, program,
    projection, require, save, selected_trace, tree_and_cache, verify_tree_trace, wire,
)
from nu8_funded_prefix_mine import decode
from nu8_reports import canonical_sha, captured
from nu8_selection_scenarios import block_frame, historical, raw
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, history_source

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


def _receipts(frame, data, height, parent, profile):
    """Bind the finalization inventory to the original header and retained predecessor."""
    final = frame['finalize']
    exact((final['command'],final['schemaVersion']), ('finalize',2), 'historical finalize envelope')
    rows = final['receipts']
    kinds = [r['job']['kind'] for r in rows]
    if height > CUT:
        # Both registered forks have only the coinbase in their historical suffix.
        exact(kinds,[0,1,4,7,12,16,13,9],'historical finalize inventory')
    else:
        exact([k for k in kinds if k in (0,4,7,12,16,13,9)],[0,4,7,12,16,13,9],'prefix tree inventory')
    context = dict(blockHash=header(data),parentHash=parent,rawSha256=sha256(data).hexdigest(),
                   height=height,profileSha256=profile)
    exact(data[4:36][::-1].hex(),parent,'historical raw parent')
    for row in rows:
        job = row['job']
        exact((row['ok'],row['code']), (True,'ok'), 'historical receipt success')
        exact({k:job[k] for k in context},context,'historical receipt owner')
        if height > CUT or job['kind'] in (0,4,7,12,16,13,9):
            exact((job['txIndex'],job['joinSplitIndex'],job['previousOutputs'],job['sproutAnchorTrees']),
                  (0,0,[],[]),'historical receipt scope')
    jobs = {row['job']['kind']:row for row in rows}
    exact((jobs[0]['merkleRoot'],jobs[0]['mutated'],jobs[13]['blockCommitment']),
          (data[36:68][::-1].hex(),False,data[68:100][::-1].hex()),'historical header commitments')
    return jobs


def _append_history(frontier, data, height, jobs, previous):
    exact(jobs[13]['job']['history'],previous,'historical header predecessor')
    history = jobs[9]
    exact(history['job']['history'],previous if frontier.leaf_count else None,'historical MMR predecessor')
    roots = []
    for pool, kind in zip(projection.POOLS,(7,12,16),strict=True):
        field = pool + 'Frontier'
        exact(history['job'][field],jobs[kind]['job'][field],'historical MMR append frontier')
        roots.append(bytes.fromhex(jobs[kind][pool + 'Root'])[::-1])
    leaf = history_source(data).leaf(height,tuple(roots),frontier.epoch)
    child = frontier.append(leaf)
    exact(history['history'],child.cache(),'historical source-derived MMR')
    return child


def _installed_history(state, frontier):
    expected = frontier.cache()
    peaks = projection._page_contents(state['snapshot'])['historyPeaks']
    exact({**state['snapshot'][0]['state']['history'],'peaks':peaks},expected,'installed historical MMR')


def _cut_history(out, root):
    """Replay the active NU7 epoch, including its reset and the prior header input."""
    rows = historical(out / 'through505.jsonl',1,CUT)
    start = root['profile']['consensus']['activations']['nu7']
    prefix = root['maps']['prefix']
    prior, = (r['history'] for r in rows[start-1]['finalize']['receipts'] if r['job']['kind'] == 9)
    frontier = HistoryFrontier(HistoryEpoch(3,0x77190ad9))
    for height in range(start,CUT+1):
        frame = rows[height]
        data = raw(frame)
        jobs = _receipts(frame,data,height,prefix[height-1][1]['blockHash'],root['profile']['profileSha256'])
        exact(prefix[height],[height,dict(height=height,blockHash=header(data),rawSha256=sha256(data).hexdigest())],
              'retained historical source')
        frontier = _append_history(frontier,data,height,jobs,prior)
        prior = jobs[9]['history']
    _installed_history(root,frontier)
    return frontier


def old_rounds(oracle, attempt, frame, parent, trees, frontier, job):
    """Reconstruct the original schedule from the retained frontier and raw leaves."""
    data = raw(frame)
    height = attempt['height']
    jobs = _receipts(frame,data,height,parent,attempt['profile'])
    parsed = projection._parsed(data)
    effects, _ = projection._note_effects(parsed)
    require(len(parsed['occurrences']) == 1 and not effects['sapling']['leaves'],'historical coinbase-only suffix')
    for pool,kind in (('sprout',4),('sapling',7),('orchard',12),('ironwood',16)):
        field = pool + 'Frontier'
        exact(jobs[kind]['job'][field],trees[pool]['frontier'],'historical append predecessor')
    operations = []
    child = dict(trees)
    for pool,kind in (('orchard',12),('ironwood',16)):
        leaves = effects[pool]['leaves']
        prior = trees[pool]
        child[pool] = oracle.append(pool,prior,leaves)
        operations.append((pool,prior,leaves,child[pool]))
    for pool,kind in (('sprout',4),('sapling',7),('orchard',12),('ironwood',16)):
        exact((jobs[kind][pool+'Frontier'],jobs[kind][pool+'Root']),
              (child[pool]['frontier'],projection._display(child[pool]['root'])), 'historical compared frontier and root')
    trace = selected_trace(attempt)
    verify_tree_trace(oracle,trace,operations,job=job,candidate=header(data),parent=parent,raw_sha256=sha256(data).hexdigest())
    return child,len(trace),_append_history(frontier,data,height,jobs,frontier.cache())


def _trees(state):
    return {**projection._pool_trees(state),
            'sprout':dict(root=projection._display(state['sproutRoot']),frontier=state['sproutFrontier'])}


def evaluate(out, event, oracle, identity, inputs):
    reply = event()
    root = load(out / 'root.json')['state']
    exact((reply['height'],reply['status'],reply['rank'],reply['issued'],reply['phase'],reply['notices'],
           reply['progress'],reply['attempts'],reply['ticket'],reply['detail']),
          (CUT,'checked',0,[],'historical',0,0,[],None,None), 'common cut and empty publication spine')
    historical_state(reply['state'],root)
    exact(identity['profile'],file_info(projection.LIVE_PROFILE),'configured selection deployment')
    exact(root['profile']['consensus'],load(projection.LIVE_PROFILE)['consensus'],'retained consensus')
    session = reply['owner'][0]
    exact(reply['owner'],[session,CUT,0],'initial session owner')
    exact((reply['tip'],reply['work']), (meta(reply['state'])['tip'],str(meta(reply['state'])['chainWork'])), 'root reporting')
    issued = []
    historical_trees = {'root': _trees(meta(reply['state']))}
    histories = {'root': _cut_history(out,root)}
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
        notices = len(ranks) - 1 + int(op == 'receive')
        rank = notices if op == 'receive' else fields.get('rank')
        if op == 'publish' and status != 'stale':
            rank = before['ticket']['rank']
        elif op == 'plan':
            rank = reply['ticket']['rank']
        exact((reply['rank'],reply['notices']),(rank,notices),'selection command rank and notices')
        if not full:
            exact((reply['issued'],reply['checked'],reply['state'],reply['progress']),(None,None,None,0),
                  'compact selection report')
        if op != 'plan':
            exact(reply['ticket'],None,'unexpected live publication ticket')
        if op not in ('plan','inspect'):
            exact(reply['detail'],None,'unexpected selection detail')
        if status != 'published':
            exact((reply['height'],reply['tip'],reply['work'],reply['phase']),
                  (before['height'],before['tip'],before['work'],before['phase']), 'nonpublication changed active branch')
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
            child,count,history = old_rounds(oracle,attempt,frame,hashes[parent],historical_trees[parent],
                                             histories[parent],attempts_checked['old'])
            if name in historical_trees:
                exact(child,historical_trees[name],'replacement historical frontier')
                exact(history,histories[name],'replacement historical MMR')
            else:
                historical_trees[name] = child
                histories[name] = history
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
                if 'state' in prior:
                    historical_state(s,prior['state'])
                else:
                    exact(s,prior['observed'],'retained independent state')
            if name in historical_trees:
                exact(historical_trees[name],_trees(meta(s)),'independently observed historical named frontier state')
                _installed_history(s['historical'],histories[name])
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
        exact(plan['ticket'],dict(rank=ranks[name],owner=owner,cut=CUT+common,length=common,modern=True),
              'placed common retained cut')
        exact(plan['detail'],dict(capacity=len(selected)-common,required=len(selected)-common,withinCapacity=True),
              'eligible suffix capacity')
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
            exact((result['tip'],result['height'],result['work'],result['phase']),
                  (hashes[name],CUT+len(selected),str(scores[name]),'modern'),'published winning tip')
        exact(result['issued'],issued,'complete chronological published issuance spine')
        check_roster(result,'checked')
        label = 'late' if late else name
        snapshots[label] = canonical_sha(result['state'])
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
        reports = captured(rs)
        def event(req=None):
            if req is not None:
                exact(next(qs),wire(req),'selection source request')
            return next(reports).body
        expected = evaluate(out,event,oracle,identity,load(out / 'originals.json'))
        require(not qs.read(1) and next(reports, None) is None,'surplus selection tape')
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
