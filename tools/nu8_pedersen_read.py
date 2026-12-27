#!/usr/bin/env python3
"""Read frozen NU8 Pedersen attempts, exact states and selected originals."""
from copy import deepcopy
from functools import lru_cache
from hashlib import blake2b, sha256
import json
from pathlib import Path
import sys

import nu8_acceptance_projection as projection
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource
from nu8_parallel_schedule import check_schedule
from nu8_pedersen_campaign import ACCEPT, LANES, NATIVE_SPY, PIN
from nu8_protocol_sinsemilla import compare_attempt, exact, meta, verify_tree_trace
from nu8_redjubjub_read import (PINS, attempt_origin, lines, native_records, source_reads, tip,
    verify_installed_accounting, verify_original_context, verify_recovery_packets)
from nu8_redjubjub_run import emit, frame, info, read, wire
from pedersen_component import le, tree_point
from review_transport import require
from v7_block_reference import expected as original_block
from v7_state_tree_reference import Trees

EPOCH = HistoryEpoch(3,projection.BRANCH)
REVISION = 'a79ef3e7ce5d2a54e075d78e65c054a0d88f5b75'
# These pins identify the measured producer, not any later worker that also
# implements this interface. The outer transport seal is independently replaceable.
PROGRAMS = '8c761a9e921dbdc0043ff5a1a744725a1b3cf48512a636b34f04c1e881cd38a3'
INPUTS = '5ff29b3483cfd934a46197b8aa93c034c5deb7a6ba437b7169cde570c4f19906'


@lru_cache(maxsize=2048)
def pedersen(level, left, right):
    return tree_point(level,left,right)[0]


class Oracle(Trees):
    """Use independent signed-point addition for Sapling and the separately
    procured native primitive transcript only for the unchanged Action lane."""
    def _compress(self,pool,level,left,right):
        if pool != 'sapling':
            return super()._compress(pool,level,left,right)
        value = pedersen(level,left,right)
        key = ('sapling',level,left,right)
        wire = le(value)
        exact(self._values.setdefault(key,wire), wire, 'oracle Pedersen value')
        return value


@lru_cache(maxsize=16)
def parsed(raw):
    result = original_block(dict(id='local-pedersen',job=1,sourceHex=raw.hex(),start=0,limit=len(raw),
                                 countBudget=100,budget=2_000_000))
    exact(result['status'],'ok','complete original transaction commitments')
    return result


def trace(oracle, rows, operations, *, owner, local):
    require(rows, 'missing local compression dispatch' if local else 'missing native compression dispatch')
    normalized = []
    for row in rows:
        exact(row.get('source'),local,'compression origin')
        if operations[0][0] == 'sapling':
            q = row['request']
            value = oracle._compress('sapling',q['level'],int.from_bytes(bytes.fromhex(q['left']),'little'),
                                     int.from_bytes(bytes.fromhex(q['right']),'little'))
            exact(row['replies'],[dict(request=q,result=le(value))],'Pedersen exact echo and result')
        normalized.append({k:v for k,v in row.items() if k != 'source'})
    verify_tree_trace(oracle,normalized,operations,**owner)


def check_trees(oracle, attempt, raw, before, previous, local):
    h = meta(before)
    derived = parsed(raw)
    parent_root = bytes.fromhex(h['history']['root'])[::-1]
    auth_root = bytes.fromhex(derived['authorizationRoot'])[::-1]
    exact(blake2b(parent_root+auth_root+bytes(32),person=b'ZcashBlockCommit',digest_size=32).digest(),
          raw[68:100], 'header commitment uses retained epoch root')
    p = projection._parsed(raw)
    effects, counts = projection._note_effects(p)
    parents = projection._pool_trees(h)
    child = {pool:oracle.append(pool,parents[pool],effects[pool]['leaves']) for pool in projection.POOLS}
    plan = [(pool,parents[pool],effects[pool]['leaves'],child[pool]) for pool in projection.POOLS]
    owner = dict(job=attempt['treeJob'],candidate=tip(raw),parent=h['tip'],raw_sha256=sha256(raw).hexdigest())
    exact(attempt.get('saplingTreeMode'),'local-pedersen' if local else None,'selected Sapling backend')
    trace(oracle,attempt['sapling'],plan[:1],owner=owner,local='local-pedersen' if local else None)
    trace(oracle,attempt['action'],plan[1:],owner=owner,local='local-sinsemilla')
    step = HistorySource(bytes.fromhex(tip(raw))[::-1],raw[100:108],tuple(counts),(0,0))
    history = previous.append(step.leaf(h['height']+1,tuple(bytes.fromhex(child[pool]['root']) for pool in projection.POOLS),EPOCH))
    cache = history.cache()
    exact(attempt['history'],dict(branch=cache['branchId'],root=cache['root'],nodes=cache['nodeCount'],leaves=cache['leafCount']),
          'MMR consumes the same installed root')
    return child, history, effects


def verify_attempt(oracle, attempt, original, before, previous, *, session, generation, local, width,
                   native, fault=None, installed=None):
    raw = bytes.fromhex(original['sourceHex'])
    attempt_origin(attempt,raw,(session,generation),original['receivedAt'])
    exact(attempt.get('equihash'),dict(request=dict(job=generation,n=200,k=9,raw=raw[:1487].hex()),valid=True),
          'original header verdict')
    source_reads(attempt,raw,native,fault=fault)
    if width is None:
        require('parallel' not in attempt,'serial worker used the parallel scheduler')
    elif attempt['status'] == 'ok':
        check_schedule(attempt,width)
    if attempt['status'] != 'ok':
        exact((attempt['sapling'],attempt['action']),([],[]),'failed authorization entered tree work')
        return None
    verify_original_context(attempt,raw,before)
    compare_attempt(attempt,raw,original['receivedAt'],generation,enabled=True)
    trees, history, effects = check_trees(oracle,attempt,raw,before,previous,local)
    if installed is not None:
        projection.check_child(Path('.'),before,installed,'NU8 local Pedersen',raw,attempt['height'],history.cache(),child_trees=trees)
        verify_installed_accounting(installed,attempt)
    return history, effects


def _deployment(producer):
    def canonical(value):
        return sha256(json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()).hexdigest()

    exact(producer['revision'],REVISION,'worker source revision')
    exact(producer['transfer'],PIN,'original input transfer')
    programs = producer['programs']
    require(set(programs) == {'nu8_acceptance','nu8_selection','blake','sha','native','pq','shielded'},
            'worker and provider inventory')
    for record in programs.values():
        exact(record['architecture'], 'Mach-O 64-bit executable arm64', 'observed executable architecture')
    exact(canonical(programs), PROGRAMS, 'frozen executable identities')
    exact(canonical({k:v for k,v in producer.items() if k != 'programs'}), INPUTS, 'campaign source and input identities')


def compare_commands(root, producer, raw):
    _deployment(producer)
    exact({name:sha256(data).hexdigest() for name,data in raw.items()},
          {name:PINS[name] for _,names,_,_ in ACCEPT for name in names},'original signed blocks')
    exact(info(root/'native-spy'),producer['spy'],'native compressor spy identity')
    exact((root/'native-spy').read_text(),NATIVE_SPY,'native spy behavior')
    exact({name:info(root/'inputs'/(name+'.raw')) for name in raw},producer['sources'],'original source inventory')
    exact(info(root/'inputs/h599.json'),producer['historical'],'historical boundary frame')
    exact(info(root/'inputs/through598.jsonl'),producer['prefix598'],'historical prefix')
    for lane in LANES:
        select = lane == 'selection'
        args = read(root/lane/'command.json')
        expected = ['@nu8_selection' if select else '@nu8_acceptance']
        if lane in ('parallel','selection'):
            expected += ['--parallel','2']
        expected += ['--local-sinsemilla','--local-redpallas','--local-redjubjub']
        if lane != 'native':
            expected.append('--local-pedersen')
        expected += ['--local-bonsai','--legacy-h600','@profile','@initialize','@advance','@sha','@blake','@spy','@pq',
                     producer['programs']['pq']['sha256'],producer['lock']['sha256'],'@proxy']
        exact(args,expected+(['598'] if select else []),lane+' actual route command')
        launched = (root/lane/'sapling-processes').read_text().splitlines()
        require(launched and set(launched)=={'--sapling-tree-lines'} if lane == 'native' else not launched,
                lane+' native Sapling process dispatch')
        exact((root/lane/'stderr').stat().st_size,0,lane+' unexpected diagnostics')


def acceptance(root, oracle, originals):
    states, histories, outputs = {}, {}, {}
    comparisons = {}
    for lane in LANES[:3]:
        folder = root/lane
        local, width = lane != 'native', 2 if lane == 'parallel' else None
        packets = []
        native = native_records(folder,packets)
        init,*replies = lines(folder/'stdout.jsonl')
        session = init['session']
        origin = meta(init['observed'])['tip']
        exact(init['status'],'initialized','successful checked H599 prefix')
        if lane == 'native':
            states[origin] = init['observed']
            histories[origin] = HistoryFrontier(EPOCH)
        exact(init['observed'],states[origin], 'paired complete H599 predecessor')
        last, tree_job = init, 0
        seen = []
        commands = lines(folder/'requests.jsonl')
        statuses = lines(folder/'steps.jsonl')
        for (label,names,detach,status), q, row, step in zip(ACCEPT,commands,replies,statuses,strict=True):
            exact(step,dict(label=label,status=status),'recorded transition inventory')
            exact(q,dict(op='switch',session=session,generation=last['generation'],detach=last['issued'][:detach],
                         blocks=[frame(originals[name]) for name in names]),'exact command owner and source list')
            exact((row['session'],row['status'],row['generation']),
                  (session,status,last['generation']+len(names)),'generation retirement across the private attempt')
            exact(row['progress'],len(names) if status == 'ok' else len(names)-1,'private/published edge count')
            exact(len(row['attempts']),len(names),'each private edge checked once')
            if status != 'ok':
                exact((row['issued'],row['observed']),(last['issued'],last['observed']),'late failure publishes no coordinate')
            else:
                exact(row['issued'],[q['generation'],*last['issued'][detach:]],'published occurrence owner')
            for i,(name,block,attempt) in enumerate(zip(names,q['blocks'],row['attempts'],strict=True)):
                tree_job += 1
                exact(attempt['treeJob'],tree_job,'allocated tree job is not reused')
                raw, parent = originals[name], originals[name][4:36][::-1].hex()
                good = i+1 < len(names) or status == 'ok'
                exact(attempt['status'],'ok' if good else status,'source-order outcome')
                fault = label if label == 'late-disagreement' else None
                installed = row['observed'] if status == 'ok' else None
                result = verify_attempt(oracle,attempt,block,states.get(parent),histories.get(parent),session=session,
                    generation=q['generation']+i,local=local,width=width,native=native,fault=fault,installed=installed)
                seen.append(attempt)
                if result is None:
                    continue
                history,effects = result
                digest = tip(raw)
                if installed is not None:
                    if lane == 'native':
                        states[digest] = installed
                        histories[digest] = history
                    exact(installed,states[digest],'complete paired installed named state')
                comparison = (attempt['history'],[{k:v for k,v in r.items() if k != 'source'} for r in attempt['sapling']])
                if lane == 'native':
                    comparisons[label,i] = comparison
                exact(comparison,comparisons[label,i],'native and local exact ordered Sapling operations')
                if effects['sapling']['leaves']:
                    occurrences = []
                    for pair in attempt['shielded']:
                        request = pair['request']
                        if request['pool'] != 'sapling':
                            continue
                        owner = request['scope']['owner']
                        bundle = request['bundle']
                        require(owner['transaction'] > 0 and bundle['balance'] >= 0,'not an ordinary non-increasing transfer')
                        for i,leaf in enumerate(bundle['outputs']):
                            occurrences.append(dict(version=owner['version'],transaction=owner['transaction'],output=i,
                                position=meta(states[parent])['saplingLeafCount']+len(occurrences),cmu=leaf['cmu'],
                                balance=bundle['balance']))
                    exact([o['cmu'] for o in occurrences],effects['sapling']['leaves'],'genuine proof sites equal original leaf order')
                    if name in outputs:
                        exact(outputs[name],occurrences,'source site is wrapper-independent')
                    outputs[name] = occurrences
            last = row
        verify_recovery_packets(seen,packets)
    require({o['version'] for values in outputs.values() for o in values} == {5,6,7},'missing Sapling transaction dialect')
    require(any(o['balance']==0 for o in outputs['h604-zero']),'missing zero-balance internal transfer')
    return states,histories,outputs


def selection(root, oracle, originals, states, histories):
    folder = root/'selection'
    init,*replies = lines(folder/'stdout.jsonl')
    historic = read(root/'inputs/h599.json')
    h599 = bytes.fromhex(historic['request']['sourceHex'])
    hstate = init['state']
    exact((init['height'],meta(hstate)['height']),(598,598),'historical cut of selector')
    historic_tip = tip(h599)
    before_state = projection._pool_trees(meta(hstate))['sapling']
    old_leaves = projection._note_effects(projection._parsed(h599))[0]['sapling']['leaves']
    expected_h599 = oracle.append('sapling',before_state,old_leaves)
    exact(expected_h599,projection._pool_trees(meta(states[historic_tip]))['sapling'],'historical H599 local Sapling result')
    by_tip = {tip(raw):frame(raw) for raw in originals.values()}
    packets = []
    native = native_records(folder,packets)
    prior, known, seen, publications = init, {0:init['tip']}, [], []
    jobs = {'historical':0,'modern':0}
    for q,r,step in zip(lines(folder/'requests.jsonl'),replies,lines(folder/'steps.jsonl'),strict=True):
        exact((q['owner'],r['status']),(prior['owner'],step['status']),'selector command owner and outcome')
        if q['op'] == 'receive':
            original = q['notice']
            raw = bytes.fromhex(original['sourceHex'])
            exact(raw[4:36][::-1].hex(),known[q['parent']],'retained candidate parent')
            known[r['rank']] = tip(raw)
        if q['op'] == 'check':
            raw_hex = (q['block']['request'] if 'request' in q['block'] else q['block'])['sourceHex']
            exact(tip(bytes.fromhex(raw_hex)),known[q['rank']],'checked original matches notice')
        if q['op'] == 'publish':
            exact(q['ticket'],prior['ticket']['owner'],'selected publication consumes the actual fresh ticket')
            eligible = [entry for entry in prior['checked'] if entry['status']=='checked']
            best = min(eligible,key=lambda entry:(-int(entry['work']),entry['rank']))
            exact((r['rank'],r['tip']),(best['rank'],best['tip']),'greatest checked work, then rank')
            publications.append((r['height'],r['progress'],r['tip']))
        if r['state'] is not None:
            exact(r['state'],states[r['tip']] if r['tip'] in states else hstate,'full selected state or exact rollback')
        for i,attempt in enumerate(r['attempts']):
            generation = q['owner'][1]+i
            exact(attempt['generation'],generation,'selector original checked generation')
            if attempt['height']==599:
                jobs['historical'] += 1
                exact(attempt['raw'],sha256(h599).hexdigest(),'historical candidate source')
                trace(oracle,attempt['sapling'],[('sapling',before_state,old_leaves,expected_h599)],
                    owner=dict(job=jobs['historical'],candidate=historic_tip,
                               parent=meta(hstate)['tip'],raw_sha256=attempt['raw']),local='local-pedersen')
                continue
            jobs['modern'] += 1
            exact(attempt['treeJob'],jobs['modern'],'selector allocated distinct modern tree owner')
            scope = attempt['scope']
            original, parent = by_tip[scope['block']],attempt['parent']
            verify_attempt(oracle,attempt,original,states[parent],histories[parent],session=q['owner'][0],
                generation=generation,local=True,width=2,native=native,
                installed=states[scope['block']] if attempt['status']=='ok' else None)
            seen.append(attempt)
        prior = r
    verify_recovery_packets(seen,packets)
    exact(publications,[(603,5,tip(originals['h603-v7'])),(604,2,tip(originals['h604-zero'])),
                        (604,2,tip(originals['h604-zero']))],'cross-activation selection and healthy republish')
    return publications


def verify(root, oracle):
    producer = read(root/'producer.json')
    expected = {name for _,names,_,_ in ACCEPT for name in names}
    originals = {name:(root/'inputs'/(name+'.raw')).read_bytes() for name in expected}
    compare_commands(root,producer,originals)
    states,histories,outputs = acceptance(root,oracle,originals)
    publications = selection(root,oracle,originals,states,histories)
    return dict(outputs=outputs,publications=[list(p) for p in publications],states=sorted(states),producer=producer['revision'])


def controls(root):
    """Probe the same real comparator on a single accepted H603 neighborhood."""
    folder = root/'parallel'
    reader_state = lines(folder/'stdout.jsonl')
    requests = lines(folder/'requests.jsonl')
    selected, = (i for i,r in enumerate(lines(folder/'steps.jsonl')) if r['label']=='h603-v7')
    q = requests[selected]
    original, = q['blocks']
    row = reader_state[selected+1]
    observed, = row['attempts']
    before = reader_state[selected]['observed']
    originals = [(bytes.fromhex(r['blocks'][0]['sourceHex']),s['observed'])
                 for r,s in zip(requests[:selected],reader_state[1:selected+1],strict=True)]
    previous = HistoryFrontier(EPOCH)
    for raw,state in originals:
        _, counts = projection._note_effects(projection._parsed(raw))
        leaf = HistorySource(bytes.fromhex(tip(raw))[::-1],raw[100:108],tuple(counts),(0,0))
        roots = projection._pool_trees(meta(state))
        previous = previous.append(leaf.leaf(meta(state)['height'],
            tuple(bytes.fromhex(roots[p]['root']) for p in projection.POOLS),EPOCH))
    native = native_records(folder)
    oracle = Oracle(transcript=read(root/'oracle.json'))

    def check(a, state):
        return verify_attempt(oracle,a,original,before,previous,session=q['session'],generation=q['generation'],
                              local=True,width=2,native=native,installed=state)

    def state(key, value):
        return lambda _,s: meta(s).__setitem__(key,value)
    def echo(key, value):
        def changed(a,_):
            a['sapling'][0]['request'][key] = value
            a['sapling'][0]['replies'][0]['request'][key] = value
        return changed

    check(observed,row['observed'])
    cases = {
        'bypassed-adapter': ('compression origin',lambda a,_: a['sapling'][0].pop('source')),
        'wrong-source': ('request',echo('rawSha256','12'*32)),
        'wrong-job': ('request',echo('job',observed['treeJob']+1)),
        'wrong-parent': ('request',echo('parent','12'*32)),
        'wrong-ordinal': ('request',echo('round',1)),
        'wrong-level': ('Pedersen exact echo',echo('level',1)),
        'wrong-child': ('Pedersen exact echo',echo('left','03'+'00'*31)),
        'omitted-round': ('request',lambda a,_: a['sapling'].pop(0)),
        'repeated-round': ('request',lambda a,_: a['sapling'].insert(0,a['sapling'][0])),
        'stale-generation': ('attempt generation',lambda a,_: a.__setitem__('generation',q['generation']-1)),
        'no-installation': ('snapshot begin',state('saplingRoot',meta(before)['saplingRoot'])),
        'wrong-count': ('snapshot begin',state('saplingLeafCount',meta(row['observed'])['saplingLeafCount']+1)),
        'wrong-frontier': ('snapshot begin',state('saplingFrontier',meta(before)['saplingFrontier'])),
        'noninteger-money': ('snapshot begin',state('saplingValueBalance',float(meta(row['observed'])['saplingValueBalance']))),
        'reserve-representation': ('raw reserve',lambda _,s: s['historical'].__setitem__('nsmRaw',
            str(s['historical']['nsmRaw']))),
        'typed-coin': ('typed inventory',lambda _,s: s['entries'][0]['payload'].__setitem__('value',
            s['entries'][0]['payload']['value']+1)),
        'old-mmr': ('MMR consumes',lambda a,_: a['history'].__setitem__('root',meta(before)['history']['root'])),
        'wrong-mmr-installation': ('snapshot begin',lambda _,s: meta(s)['history'].__setitem__('root',
            meta(before)['history']['root'])),
        'lost-local-signatures': ('skipped, injected',lambda a,_: a.__setitem__('redjubjub',[])),
        'lost-local-action-signatures': ('invocation inventory',lambda a,_: a.__setitem__('redpallas',[])),
    }
    out = []
    for label,(reason,change) in cases.items():
        a,state_out = deepcopy(observed),deepcopy(row['observed'])
        change(a,state_out)
        sealed = wire(dict(attempt=a,installed=state_out))
        reopened = json.loads(sealed)
        try:
            check(reopened['attempt'],reopened['installed'])
        except ValueError as exc:
            require(reason in str(exc),label+': unexpected challenge stage: '+str(exc)[:180])
            out.append(dict(label=label,refusal=str(exc).split(':')[0][:140],sha256=sha256(sealed).hexdigest()))
        else:
            raise ValueError(label+': mutated genuine observation survived')

    producer = read(root/'producer.json')
    _deployment(producer)
    for label, reason, mutate in (
        ('foreign-architecture','observed executable architecture',
         lambda p: p['programs']['nu8_selection'].update(architecture='ELF x86_64')),
        ('foreign-provider','frozen executable identities',
         lambda p: p['programs']['shielded'].update(sha256=p['programs']['native']['sha256'])),
        ('foreign-profile','campaign source and input identities',
         lambda p: p['source']['profile'].update(sha256=p['source']['initialize']['sha256'])),
    ):
        changed = deepcopy(producer)
        mutate(changed)
        sealed = wire(changed)
        try:
            _deployment(json.loads(sealed))
        except ValueError as exc:
            require(reason in str(exc),label+': unexpected deployment failure')
            out.append(dict(label=label,refusal=reason,sha256=sha256(sealed).hexdigest()))
        else:
            raise ValueError(label+': mutated deployment survived')
    return out


if __name__ == '__main__':
    op, target, *args = sys.argv[1:]
    root = Path(target).resolve()
    if op == 'issue':
        native, = args
        with Oracle(executable=native) as oracle:
            result = verify(root,oracle)
            emit(root/'oracle.json',sorted(oracle.export(),key=lambda r:(r['primitive'],r['level'],r['left'],r['right'])))
        emit(root/'result.json',result)
    elif op == 'controls':
        path, = args
        emit(Path(path), controls(root))
        print('NU8 local Pedersen: separated mutated source, tree, MMR and authorization observations')
        raise SystemExit(0)
    else:
        exact((op,args),('read',[]),'reader command')
        with Oracle(transcript=read(root/'oracle.json')) as oracle:
            exact(verify(root,oracle),read(root/'result.json'),'complete NU8 result inventory')
    print('NU8 local Pedersen: reconciled per-output source, complete installed state, old/header MMR and actual selection')
