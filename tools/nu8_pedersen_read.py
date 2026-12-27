#!/usr/bin/env python3
"""Read frozen NU8 Pedersen attempts, exact states and selected originals."""
from collections import Counter
from copy import deepcopy
from functools import lru_cache
from hashlib import blake2b, sha256
import json
from pathlib import Path
import sys
from typing import NamedTuple

import nu8_acceptance_projection as projection
import nu8_parallel_model as demand
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource
from nu8_parallel_schedule import MARKS, check_schedule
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


def read_native(folder, recovery):
    native = native_records(folder,recovery)
    packets = folder/'native'
    require(all(p.stat().st_size == 0 for p in packets.glob('*.stderr')),'unexpected native packet diagnostics')
    exact(len(list(packets.glob('*.transmitted'))),sum(origin != sent for _,origin,sent in native.values()),
          'unused native transmission witness')
    return native


def verify_packets(attempts, native, recovery):
    owners = Counter((a['scope']['session'],a['generation'],i)
                     for a in attempts for i in range(len(a['shielded'])))
    exact(owners,Counter(native.keys()),'unmatched or repeated native packet owner')
    verify_recovery_packets(attempts,recovery)


def verify_failure(attempt, original, raw, before, width, native, *, outcome, fault, local):
    reason = 'shielded: RedJubjub disagreement' if fault else 'shielded input'
    exact((attempt['status'],attempt.get('reason'),attempt['stages']),
          (outcome,reason,['admitted','prepared','planned']),'terminal authorization reason and stages')
    exact((attempt['actionMode'],attempt.get('saplingTreeMode'),attempt['revision']),
          ('local-sinsemilla','local-pedersen' if local else None,'a2273ec795575a5d2e509fedec37b771c610b598'),
          'failed attempt selected tree modes and protocol')
    exact((attempt['sapling'],attempt['action'],attempt['redpallas']),([],[],[]),
          'failed Sapling authorization proceeded to later work')
    require(not {'recovery','history','charges'} & attempt.keys(),'failed authorization produced later results')
    exact((attempt['deferred'],attempt['fdldf']),(0,0),'failed attempt activated accounting')
    if width is not None:
        check_schedule(attempt,width)
        exact([m for m,_ in attempt['parallel']['stages']],MARKS[:3],'failed attempt must join before decoding')
    verify_original_context(attempt,raw,before)
    plan = demand.plan(original,before)
    require(plan['inventoryComplete'],'incomplete original failed authorization plan')
    exact({k:len(v) for k,v in plan['jobs'].items()},
          dict(legacyV7=2,pqV7=0,oldScript=0,shielded=1,recovery=0),'failed original demand')
    exact(len(attempt['shielded']),1,'failed shielded packet coverage')
    pair, = attempt['shielded']
    q = pair['request']
    scope = q['scope']
    owner = demand._owner(plan,attempt)
    job, = plan['jobs']['shielded']
    signer = attempt['resolution']['rows'][job['occurrence']]
    exact(scope['owner'],dict(**owner,jobIndex=0,block=tip(raw),fingerprint=sha256(raw).hexdigest(),
          cut=plan['binding']['cut'],original=parsed(raw)['occurrences'][job['occurrence']]['rawHex'],
          spent=signer['spent'],transaction=job['occurrence'],version=job['version']),
          'failed native packet original owner')
    canonical = dict(pair,request=dict(q,scope={k:v for k,v in scope.items() if k != 'owner'}))
    paths = demand._paths(plan,dict(attempt,shielded=[canonical]),owner,raw,completed=True)
    require(all(p['state']=='observed' for p in paths.values()),'failed original work not completely observed')
    require(all(r['outcome']=='ok' for r in attempt['transparent']['legacy']),'failure did not reach shielded work')
    source_reads(attempt,raw,native,expected_rows=3 if fault else 1,fault=fault)
    exact([(r['role'],r['index'],r['accepted'],r['native']) for r in attempt['redjubjub']],
          [('spendSignature',0,True,True),('spendSignature',1,True,True),('binding',None,True,False)]
          if fault else [('spendSignature',0,False,False)],'first local Sapling refusal')


def verify_attempt(oracle, attempt, original, before, previous, *, session, generation, local, width,
                   native, fault=None, installed=None, outcome='ok'):
    raw = bytes.fromhex(original['sourceHex'])
    attempt_origin(attempt,raw,(session,generation),original['receivedAt'])
    exact(attempt.get('equihash'),dict(request=dict(job=generation,n=200,k=9,raw=raw[:1487].hex()),valid=True),
          'original header verdict')
    exact(attempt['status'],outcome,'original attempt status')
    if width is None:
        require('parallel' not in attempt,'serial worker used the parallel scheduler')
    if outcome != 'ok':
        verify_failure(attempt,original,raw,before,width,native,outcome=outcome,fault=fault,local=local)
        return None
    source_reads(attempt,raw,native)
    if width is not None:
        check_schedule(attempt,width)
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
        native = read_native(folder,packets)
        init,*replies = lines(folder/'stdout.jsonl')
        session = init['session']
        origin = meta(init['observed'])['tip']
        exact((init['status'],init['phase'],init['height'],init['generation'],init['issued'],init['attempts']),
              ('initialized','historical',599,0,[],[]),'successful checked H599 prefix')
        if lane == 'native':
            states[origin] = init['observed']
            histories[origin] = HistoryFrontier(EPOCH)
        exact(init['observed'],states[origin], 'paired complete H599 predecessor')
        last, tree_job = init, 0
        # The failed switch has no published intermediate image. Its
        # successful private edge must reproduce the later independently
        # successful checkpoint before it can serve as the failed edge's parent.
        checkpoints = {meta(r['observed'])['tip']:r['observed'] for r in replies if r['status']=='ok'}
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
            private = {}
            for i,(name,block,attempt) in enumerate(zip(names,q['blocks'],row['attempts'],strict=True)):
                tree_job += 1
                exact(attempt['treeJob'],tree_job,'allocated tree job is not reused')
                raw, parent = originals[name], originals[name][4:36][::-1].hex()
                good = i+1 < len(names) or status == 'ok'
                exact(attempt['status'],'ok' if good else status,'source-order outcome')
                fault = label if label == 'late-disagreement' else None
                digest = tip(raw)
                checkpoint = (row['observed'] if status == 'ok' else checkpoints[digest]) if good else None
                before,previous = private[parent] if parent in private else (states[parent],histories[parent])
                result = verify_attempt(oracle,attempt,block,before,previous,session=session,
                    generation=q['generation']+i,local=local,width=width,native=native,fault=fault,installed=checkpoint,
                    outcome='ok' if good else status)
                seen.append(attempt)
                if result is None:
                    continue
                history,effects = result
                if status == 'ok':
                    if lane == 'native':
                        states[digest] = checkpoint
                        histories[digest] = history
                    exact(checkpoint,states[digest],'complete paired installed named state')
                else:
                    private[digest] = checkpoint,history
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
                                position=meta(before)['saplingLeafCount']+len(occurrences),cmu=leaf['cmu'],
                                balance=bundle['balance']))
                    exact([o['cmu'] for o in occurrences],effects['sapling']['leaves'],'genuine proof sites equal original leaf order')
                    if name in outputs:
                        exact(outputs[name],occurrences,'source site is wrapper-independent')
                    outputs[name] = occurrences
            last = row
        verify_packets(seen,native,packets)
    require({o['version'] for values in outputs.values() for o in values} == {5,6,7},'missing Sapling transaction dialect')
    require(any(o['balance']==0 for o in outputs['h604-zero']),'missing zero-balance internal transfer')
    return states,histories,outputs


def compact_work(raw):
    bits = int.from_bytes(raw[104:108],'little')
    mantissa, shift = bits & 0x7fffff, 8*((bits >> 24)-3)
    target = mantissa << shift if shift >= 0 else mantissa >> -shift
    require(not bits & 0x800000 and 0 < target < (1 << 256),'invalid original compact target')
    return (1 << 256)//(target+1)


def selector_anchor(root, state):
    historical = state['historical']
    genesis = historical['profile']['consensus']['genesis']
    raw = bytes.fromhex(genesis['rawHex'])
    work, parent = compact_work(raw), tip(raw)
    exact((parent,sha256(raw).hexdigest()),(genesis['blockHash'],genesis['rawSha256']),'configured genesis source')
    reference = []
    def add(height):
        reference.append([height,dict(height=height,blockHash=parent,rawSha256=sha256(raw).hexdigest())])
    add(0)
    with (root/'inputs/through598.jsonl').open('rb') as src:
        for height,line in enumerate(src,1):
            block, = json.loads(line)['blocks']
            raw = bytes.fromhex(block['request']['sourceHex'])
            exact(raw[4:36][::-1].hex(),parent,'original historical prefix parent')
            work += compact_work(raw)
            parent = tip(raw)
            add(height)
    exact(len(reference),599,'598 original historical edges')
    exact(historical['maps']['prefix'],reference,'historical selector prefix source map')
    exact((meta(state)['height'],meta(state)['tip'],meta(state)['chainWork']),
          (598,parent,str(work)),'historical cut and compact-header work')
    return parent, work


class SelectorEdge(NamedTuple):
    rank: int
    height: int
    tip: str
    work: int
    path: tuple
    raw: bytes
    received: int

    @property
    def phase(self):
        return 'historical' if self.height < 600 else 'modern'

    def sequence(self):
        return (*self.path,self) if self.rank else ()


def selector_steps():
    yield 'settle','policy',None,None,'checked'
    for name,parent in (('h599',None),('h600','h599'),('h601','h600'),('h602','h601'),('h603-v7','h602'),
                        ('h603','h602'),('h603-v6','h602'),('h604-swapped','h603-v6'),('h604-zero','h603-v6')):
        outcome = 'rejected' if name == 'h604-swapped' else 'checked'
        yield 'receive-'+name,'receive',name,parent,'pending'
        yield 'check-'+name,'check',name,parent,outcome
        if name in ('h603-v7','h604-zero'):
            yield 'plan-'+name,'plan',name,None,'checked'
            yield 'publish-'+name,'publish',name,None,'published'
    yield 'detach-h602','detach','h602',None,'checked'
    yield 'plan-h604-zero','plan','h604-zero',None,'checked'
    yield 'publish-h604-zero','publish','h604-zero',None,'published'


def common_path(left, right):
    a,b = left.sequence(),right.sequence()
    for i,(l,r) in enumerate(zip(a,b)):
        if l.raw != r.raw:
            return i
    return min(len(a),len(b))


def selector_roster(active, checked, limits):
    # Every registered path above descends from the exact H598 settled
    # anchor. This campaign sets no undo horizon.
    rows = []
    for edge in reversed(checked):
        shared = common_path(active,edge)
        cut = 598 + shared
        status = 'missingAnchor' if limits is None else 'pruned' if cut < limits['retainedFrom'] else 'checked'
        rows.append(dict(rank=edge.rank,height=edge.height,tip=edge.tip,phase=edge.phase,work=str(edge.work),
                         cut=cut,status=status))
    return rows


def compare_selector_reply(row, expected, attempt_count):
    exact(set(row),set(expected)|{'attempts'},'selector report fields')
    require(type(row['attempts']) is list and len(row['attempts'])==attempt_count,
            'exact selector checked or fresh replay suffix')
    for key,value in expected.items():
        exact(row[key],value,'selector '+key)


def selection(root, oracle, originals, states, histories, *, compare_reply=compare_selector_reply):
    folder = root/'selection'
    init,*replies = lines(folder/'stdout.jsonl')
    historic = read(root/'inputs/h599.json')
    h599 = bytes.fromhex(historic['request']['sourceHex'])
    originals = dict(originals,h599=h599)
    hstate = init['state']
    require(type(hstate) is dict,'mandatory initial selector state')
    exact(hstate['historical']['profile'],states[tip(h599)]['historical']['profile'],
          'selector and paired H599 checked configuration')
    anchor, work = selector_anchor(root,hstate)
    active = SelectorEdge(0,598,anchor,work,(),b'',0)
    checked = [active]
    notices = {None:active}
    images = {0:hstate}
    # Derive history in selector order and check its receipts at the parent
    # they establish. The format has no private image for each edge: the
    # paired state checkpoints are verified against those selector receipts.
    # A reported publication must itself supply its final image.
    history = {}
    session,generation,revision = init['owner']
    require(type(session) is int and session >= 0,'selector session')
    exact((generation,revision),(598,0),'initial selector owner')
    limits, ticket, issued = None, None, []
    packets, seen, publications = [], [], []
    native = read_native(folder,packets)
    historic_job = modern_job = 0

    def report(status,rank,observe,progress,detail):
        return dict(status=status,rank=rank,owner=[session,generation,revision],notices=len(notices)-1,
                    height=active.height,phase=active.phase,tip=active.tip,work=str(active.work),progress=progress,
                    checked=selector_roster(active,checked,limits) if observe else None,
                    issued=issued if observe else None,state=images[active.rank] if observe else None,
                    ticket=ticket,detail=detail)

    compare_reply(init,report('checked',0,True,0,None),0)
    for (label,op,name,parent_name,status),q,row,step in zip(
            selector_steps(),lines(folder/'requests.jsonl'),replies,lines(folder/'steps.jsonl'),strict=True):
        exact(step,dict(label=label,status=status),'selector command inventory')
        observe = op in ('plan','publish','detach')
        start = generation
        key = [session,generation,revision]
        command = dict(op=op,owner=key,observe=observe)
        attempts, rank, detail = (), None, None
        progress = 0
        if op == 'policy':
            limits = dict(anchor=dict(height=598,block=anchor),retainedFrom=598,maxUndo=None)
            command['limits'] = limits
            revision += 1
        elif op == 'receive':
            raw, parent = originals[name], notices[parent_name]
            exact(raw[4:36][::-1].hex(),parent.tip,'selector notice retained parent')
            received = historic['receivedAt'] if name=='h599' else frame(raw)['receivedAt']
            notice = dict(sourceHex=raw.hex(),receivedAt=received)
            rank = len(notices)
            edge = SelectorEdge(rank,parent.height+1,tip(raw),parent.work+compact_work(raw),parent.sequence(),raw,received)
            notices[name] = edge
            command.update(parent=parent.rank,notice=notice)
            revision += 1
        elif op == 'check':
            edge = notices[name]
            rank = edge.rank
            command.update(rank=rank,block=historic if name=='h599' else frame(edge.raw),budget=1)
            attempts = (edge,)
            generation += 1
            revision += 1
            if status == 'checked':
                checked.append(edge)
        elif op == 'detach':
            edge = notices[name]
            common = common_path(active,edge)
            require(common == len(edge.sequence()),'selector detach is not a retained prefix')
            rank, active = edge.rank, edge
            issued = issued[:common]
            command['rank'] = rank
            generation += 1
        else:
            eligible = [r for r in selector_roster(active,checked,limits) if r['status']=='checked']
            best = min(eligible,key=lambda r:(-int(r['work']),r['rank']))
            edge = notices[name]
            exact(best['rank'],edge.rank,'independent greatest eligible compact work and rank')
            rank = edge.rank
            common = common_path(active,edge)
            suffix = edge.sequence()[common:]
            planned = dict(owner=key,rank=rank,cut=598+common,length=common,modern=edge.phase=='modern')
            if op == 'plan':
                ticket = planned
                detail = dict(capacity=1024,required=len(suffix),withinCapacity=len(suffix)<=1024)
            else:
                exact(ticket,planned,'selector publication consumes independently planned fresh ticket')
                command.update(ticket=ticket['owner'],budget=1024)
                attempts, progress = suffix, len(suffix)
                issued = issued[:common]+[[f.rank,session,start+i,f.received] for i,f in enumerate(suffix)]
                active, ticket = edge, None
                generation += progress
                publications.append((active.height,progress,active.tip))
        exact(q,command,'selector exact command, owner and original bytes')
        compare_reply(row,report(status,rank,observe,progress,detail),len(attempts))
        for i,(attempt,edge) in enumerate(zip(row['attempts'],attempts,strict=True)):
            parent = edge.path[-1] if edge.path else notices[None]
            before = images[parent.rank]
            checkpoint = states[edge.tip] if status != 'rejected' else None
            if i+1 == len(attempts) and op == 'publish':
                checkpoint = row['state']
            owner = dict(session=session,generation=start+i)
            if edge.height == 599:
                historic_job += 1
                h = meta(before)
                exact({k:v for k,v in attempt.items() if k not in ('sapling','action')},
                      dict(**owner,height=edge.height,parent=h['tip'],receivedAt=edge.received,status='ok',
                           profile=before['historical']['profile']['profileSha256'],raw=sha256(edge.raw).hexdigest(),
                           saplingTreeMode='local-pedersen',actionMode='local-sinsemilla'),'historical selector attempt')
                parents = projection._pool_trees(h)
                leaves = projection._note_effects(projection._parsed(edge.raw))[0]
                ops = [(p,parents[p],leaves[p]['leaves'],oracle.append(p,parents[p],leaves[p]['leaves']))
                       for p in projection.POOLS]
                for pool,_,_,child in ops:
                    exact(projection._pool_trees(meta(checkpoint))[pool],child,'historical selector installed '+pool)
                binding = dict(job=historic_job,candidate=edge.tip,parent=h['tip'],raw_sha256=attempt['raw'])
                trace(oracle,attempt['sapling'],ops[:1],owner=binding,local='local-pedersen')
                trace(oracle,attempt['action'],ops[1:],owner=binding,local='local-sinsemilla')
                history[edge.rank] = HistoryFrontier(EPOCH)
            else:
                modern_job += 1
                exact(attempt['treeJob'],modern_job,'selector allocated distinct modern tree owner')
                result = verify_attempt(oracle,attempt,frame(edge.raw),before,history[parent.rank],
                    **owner,local=True,width=2,native=native,installed=checkpoint,
                    outcome='rejected' if status=='rejected' else 'ok')
                if result is not None:
                    history[edge.rank] = result[0]
                    exact(result[0].cache(),histories[edge.tip].cache(),'paired selector MMR')
                seen.append(attempt)
            if checkpoint is not None:
                exact((meta(checkpoint)['height'],meta(checkpoint)['tip'],meta(checkpoint)['chainWork']),
                      (edge.height,edge.tip,str(edge.work)),'selector checkpoint source and independent work')
                images[edge.rank] = checkpoint
        if observe:
            images[active.rank] = row['state']
    verify_packets(seen,native,packets)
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
