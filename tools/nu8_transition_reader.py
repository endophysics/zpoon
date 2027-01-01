"""Reconsume, never launch, the two distinct recorded production routes."""
from hashlib import sha256
from pathlib import Path
import tempfile

import modern_build
import nu8_acceptance_identity as identity
from nu8_acceptance_campaign import require, wire, digest, adjacent
from nu8_acceptance_exact import exact
import nu8_acceptance_projection as projection
import nu8_acceptance_stages as stages
import nu8_acceptance_trees as runtime
import nu8_economics_live_check as economics
import nu8_transition as t
from nu8_transition_build import test_command
import nu8_transition_compare as compare
import nu8_transition_operations as operations
import nu8_transition_queries as queries
import nu8_transition_regression as regression
import nu8_transition_fixtures as extras
import nu8_transition_selector as selector
import nu8_transition_state as state
import observations
from observations import canonical_hash
from nu8_parallel_batch_publication import check_attempt_identity
from report_transport import cause_schema
from review_transport import load
import v7_pq_observations as pq

BASE_SOURCES = 'ba86d49a188f6d3645767ec05e28f946c1c325b1bbbfb349d8da8ef41d55d621'
CHECKPOINT = 'configured_checkpoint_origin'
FULL = 'fully_verified_configured_history'
SUPPLIED = 'validated_supplied_state'


def origin(lane, requested):
    paired = lane.name not in t.UNPAIRED
    actual = CHECKPOINT if paired else SUPPLIED if lane.name == 'supplied' else 'operational_control'
    require(requested == actual, 'incompatible history origin: '+actual+' cannot establish '+requested)
    result = dict(required=requested, observed=actual, compatible=True,
                  candidate={'historicalReplay':[0,lane.activation-1], 'receiptSource':lane.prefix+'/advance.jsonl',
                             'provenance':'recorded replay of original commands with retained historical primitive receipts',
                             'overlayBeforeGenesis':not lane.variable and not lane.funded})
    if paired:
        result.update(reference={'checkpoint':[0,105], 'semanticCommit':[106,lane.activation-1],
                                 'trusted':'local checkpoint hashes, not independent full transaction validation',
                                 'pow':True, 'suffix':'full Commit except explicit invalidate/reconsider'},
                      contract='principal configured history through the declared production routes, conditional on H0-105',
                      stronger={'id':FULL,'required':False,'status':'blocked',
                                'reason':'selected mandatory Canopy checkpoint cut; no full H1-105 evidence'})
    elif actual == SUPPLIED:
        result['candidate']['qualification'] = 'substituted funded profile at H599, not funding ancestry'
    return result


def validate_run(lane, run, programs, closure, reference):
    actual = run['binary']['sha256']
    require(type(run['exit']) is int and run['exit'] == 0 and run['host'] == 'Darwin-arm64', 'unqualified process outcome')
    args = run['argv']
    if reference:
        require(run['path'] == t.PRODUCTION and actual == closure['binary'] and
                all(actual != identity_['sha256'] for identity_ in programs.values()) and
                len(args) == 1 and Path(args[0]).name == 'modern-transition', 'foreign production verifier')
        return
    control = lane.name in t.UNPAIRED
    role = 'controls' if control else 'worker'
    exact(run['binary'], programs[role], 'wrong worker')
    exact(run['path'], 'test-control' if control else t.SOURCE, 'wrong admission route')
    expect = []
    if control:
        expect = ['supplied-funded',''] if lane.name == 'supplied' else ['historical','2:late']
    if not lane.funded and not lane.variable:
        expect.append('--legacy-h600')
    require(Path(args[0]).name == Path(identity.PROGRAMS[role]).name and len(args) == len(expect)+11,
            'worker invocation shape')
    exact(args[1:1+len(expect)],expect,'worker control arguments')
    profile,init,advance,*providers = args[1+len(expect):]
    expected_profile = Path(init).parent / 'profile.json' if lane.variable else Path(run['cwd']) / lane.profile
    require(expected_profile == Path(profile) and Path(init).parent == Path(advance).parent and
            Path(init).parent.name == Path(lane.prefix).name and Path(init).name == 'initialize.jsonl' and
            Path(advance).name == 'advance.jsonl', 'worker deployment or history')
    exact([Path(p).name for p in providers[:4]+providers[-1:]],
          [Path(identity.PROGRAMS[k]).name for k in ('sha','blake','native','pq','shielded')], 'worker providers')
    exact(providers[4:6], [programs['pq']['sha256'],digest(t.ROOT / 'crates/bonsai-native/Cargo.lock')], 'PQ binary/lock')


def session(root, lane, programs, closure, reference):
    folder = t.folder(root,reference)
    run = load(folder / (lane.name+'.run.json'))
    validate_run(lane,run,programs,closure,reference)
    exact(run['stderr'],identity.info(folder / (lane.name+'.stderr')), 'process diagnostics')
    require(set(run['records']) == {k for k,_ in lane.sequence()},'mandatory observation inventory')
    previous = None
    for key,case in lane.sequence():
        request = t.request(root,lane,case,previous,reference)
        if request is not None:
            require((folder / (key+'.request.json')).read_bytes() == wire(request),key+' original request')
        path = folder / (key+'.json')
        exact(run['records'][key],{'request':canonical_hash(request),'response':digest(path)},key+' run association')
        previous = load(path)
        yield previous


def early(case, frame, attempt, profile, generation, parent):
    raw = bytes.fromhex(frame['sourceHex'])
    exact(set(attempt), stages.BASE | {'earlySource','reason'},case+' early fields')
    exact([attempt['height'],attempt['profile'],attempt['generation'],attempt['parent'],attempt['receivedAt'],
           attempt['earlySource'],attempt['sapling'],attempt['action'],attempt['stages']],
          [600,profile,generation,parent['tip'],frame['receivedAt'],sha256(raw).hexdigest(),[],[],
           stages.MILESTONES[:1 if case in (extras.STRUCTURE,extras.EXCESS) else 2]],case+' early stage')


# Stable rule/site expected from each original separating input. Legacy prose
# is kept separately in t.REFUSALS and is used only for unmarked captures.
REFUSAL_CAUSES = {
    extras.STRUCTURE: ('wire', {'category': 'malformed'}),
    extras.MEDIAN: ('header-time', {}),
    extras.EXCESS: ('sigops', {}),
    'h600-invalid-equihash': ('equihash', {}),
    'h600-over-target': ('proof of work', {}),
    'h600-stale-time': ('header-time', {}),
    'h600-premature-reset': ('commitment', {}),
    'h601-bad-legacy-auth': ('legacyScript', {'tx': 1, 'item': 0}),
    'h601-foreign-anchor': ('shielded anchor', {'pool': 'ironwood'}),
    'h602-reused-nullifier': ('duplicate nullifier', {'pool': 'ironwood'}),
    'h603-duplicate-nullifiers': ('duplicate nullifier', {'pool': 'sapling'}),
    'h604-duplicate-nullifiers': ('duplicate nullifier', {'pool': 'sapling'}),
    'h602-wrong-subsidy': ('subsidy', {'tx': 0}),
    'h602-wrong-deposit': ('coinbase-deposits', {'tx': 0}),
    'live-h601-wrong-claim': ('legacy-claim', {'tx': 0}),
    'h601-forward-reference': ('missing-input', {'tx': 1, 'item': 0}),
    'h602-reused-input': ('missing-input', {'tx': 1, 'item': 0}),
    'h602-bad-pq-signature': ('pqScript', {'tx': 1, 'item': 0}),
    'h603-spent-pq': ('creator-overwrite', {'tx': 1}),
    t.spent_pq.NAME: ('missing-input', {'tx': 1, 'item': 0}),
    stages.RECOVERY: ('invalid-note', {'tx': 0, 'item': 0}),
    **{name: ('shielded authorization', {'tx': 0 if name == 'live-h602-bad-binding' else 1})
       for name in stages.FALSE},
}


def candidate(root, lane, case, previous, now, tree_job, transcript):
    schema = cause_schema(now, cause_schema(previous, None) if previous is not None else None)
    if lane.variable:
        if case == t.DETACH:
            t.additional.check_outcome(now, None, 'ok', '', None, 'deployment detach', schema=schema)
            exact([now[k] for k in ('session','phase','height','generation','issued','attempts','progress')],
                  [previous['session'],'historical',lane.activation-1,previous['generation']+1,[],[],0],
                  'deployment detach')
            return tree_job
        return t.additional.check(root,lane,t.name_for(lane,case),previous,now,tree_job,transcript)
    basis = 'funded-history' if lane.funded else 'supplied-funded' if lane.name == 'supplied' else 'historical'
    if case is None:
        t.additional.check_outcome(now, None, 'initialized', '', None, lane.name+' replay', schema=schema)
        exact([now[k] for k in ('status','basis','height','phase','generation','issued','attempts','progress')],
              ['initialized',basis,599,'historical',0,[],[],0],lane.name+' replay')
        projection.check_initial(root,now['observed'],lane.origin)
        return tree_job
    result, reason, code, site = 'ok', '', None, {}
    if case == t.CLOCK:
        result, reason, code, site = 'timeDeferred', 'local-future', 'time', {'category': 'deferred'}
    elif case == 'late':
        result, reason, code, site = 'operational', 'late comparison unavailable', 'incomplete', {'category': 'operational'}
    elif case == 'stale':
        result, reason, code, site = 'stale', 'session/generation', 'stale', {'category': 'ownership'}
    elif case in t.REFUSALS:
        result, reason = 'rejected', t.REFUSALS[case]
        code, site = REFUSAL_CAUSES[case]
    installed = result == 'ok' and case != t.DETACH
    generation = previous['generation']
    handles = previous['issued']
    if installed:
        handles = [generation,*handles]
    if case == t.DETACH:
        handles = handles[1:]
    exact([now[k] for k in ('session','basis','generation','issued','height','progress','phase','announced')],
          [previous['session'],basis,generation+int(case!='stale'),handles,599+len(handles),int(installed),
           'modern' if handles else 'historical',None],case+' owner or outcome')
    before = previous['observed']
    if result != 'ok':
        exact(now['observed'],before,case+' partial publication')
    if case in (t.DETACH,'stale'):
        exact(now['attempts'],[],case+' unexpected check')
        t.additional.check_outcome(now, None, result, reason, code, case, schema=schema, **site)
        return tree_job
    attempt, = now['attempts']
    tree_job += 1
    exact(attempt['treeJob'], tree_job, case+' attempt tree job')
    name = t.name_for(lane,case)
    profile = before['historical']['profile']['profileSha256']
    frame = t.frame(root,lane,case)
    t.additional.check_outcome(now, attempt, result, reason, code, case, schema=schema, **site)
    if schema:
        raw = bytes.fromhex(frame['sourceHex'])
        check_attempt_identity(attempt, sha256(raw).hexdigest(), previous['session'],
                               block=sha256(sha256(raw[:1487]).digest()).digest()[::-1].hex() if installed else None)
        # Reuse the archived trace checker after binding the schema-1 identity
        # and outcome. All of its stage/payload checks still apply.
        extra = {'session', 'phase', 'raw', 'block' if installed else 'cause'}
        attempt = {k: v for k, v in attempt.items() if k not in extra}
    if case in (extras.MEDIAN,extras.EXCESS,extras.STRUCTURE,t.CLOCK):
        early(case,frame,attempt,profile,generation,compare.consensus(before))
    else:
        stages.operation_check(name,attempt,frame,now['session'],generation,installed,root=root,profile=profile,
                               fault='late' if case == 'late' else '',parent=before,transcript=transcript)
    if name in (t.L2, economics.NOTE, economics.BINDING):
        economics.verify_authorization(name,attempt,bytes.fromhex(frame['sourceHex']),load(root / 'LiveFixtures/v6/receipts.json'))
    if installed:
        projection.check(root,before,now['observed'],name)
    return tree_job


def pq_packets(attempt, frame, programs):
    # The acceptance executable records the actual native exchange separately
    # from its checked script trace. Retain the entire original block as backing
    # storage; the input and transaction intervals are absolute.
    for site in attempt.get('transparent',{}).get('pq',[]):
        resolution = attempt['resolution']
        index,occ = site['index'],site['occurrence']
        coins = [c for c in resolution['rows'][occ]['spent'] if c['kind']=='pq']
        source = frame['sourceHex']
        start,stop = projection._parsed(bytes.fromhex(source))['occurrences'][occ]['span']
        for event in site['events']:
            binding = dict(id=resolution['id'],epoch=str(projection.BRANCH),job=str(attempt['generation']),
                           cut=resolution['parent']['context'],kind='pq',occurrence=occ,index=index,
                           source={'bytes':source,'start':str(start),'limit':str(stop)},coin=coins[index],
                           body=site['body'],span=[str(site['start']),str(site['stop'])],lockTime=site['lockTime'],
                           sequence=site['sequence'],sighashVariant=0,revision=pq.bonsai.REVISION,
                           parameterHash=pq.PARAMETERS,binarySha256=programs['pq']['sha256'],lockSha256=digest(t.ROOT/pq.LOCK),
                           pc=event['pc'],opcode=event['opcode'],ordinal=event['ordinal'])
            request = dict(binding=binding,operation=event['operation'],key=event['key'],
                           signature=event['signature'],message=site['message'],context=b'ZcashT'.hex())
            yield {'request':request,'accepted':event['accepted']}


def check_pq(lane, path, packets):
    exact(pq.read_frames(path) if path.stat().st_size else [],packets,lane.name+' native PQ exchange')


def prerequisites(root, case, row, prior):
    """For contextual separators, bind prerequisite successes to the very
    transaction bytes that were accepted on a suitable parent, even if moved."""
    mapping = {
        'h601-forward-reference':[(1,t.B,2),(2,t.B,1),(3,t.B,3)],
        'h603-spent-pq':[(1,t.C,1)],
        'h603-duplicate-nullifiers':[(1,t.D,1),(2,t.SPENDS,1)],
        'h604-duplicate-nullifiers':[(1,t.SPENDS,1)],
        t.additional.anchor.NAME:[(1,t.D,1)]}
    if case not in mapping and case != t.spent_pq.NAME:
        return
    txs = row['identity']['transactions']
    asserted = {}
    if case == t.spent_pq.NAME:
        proof = load(root/'Proofs/SpentPq/provenance.json')
        material = proof['pqSpend']
        exact(txs[1]['txid'],proof['txid'],'distinct spender')
        parent = load(root/'Campaign/expired-14-h602.json')['attempts'][0]
        spent = parent['resolution']['rows'][1]['spent']
        callback = operations.callbacks('Pq',dict(message=material['message'],events=[
            dict(operation='verify',accepted=True,key=material['key'],signature=material['signature'])]))
        asserted[1,'Pq',0] = operations.context(txs[1],'Pq',spent),callback,[]
    for i,companion,ordinal in mapping.get(case,[]):
        lane = next(x for x in t.ALL if x.name == ('modern-spends' if companion==t.SPENDS else 'expired'))
        name = next(k for k,c in lane.sequence() if c==companion)+'.json'
        reference = load(root/'Proofs/Zebra'/name)
        candidate = load(root/'Campaign'/name)
        exact([reference['status'],candidate['status']],['ok','ok'],'missing healthy contextual companion')
        other = reference['identity']['transactions']
        exact(txs[i],dict(other[ordinal],ordinal=i),'contextual positive occurrence')
        attempt, = candidate['attempts']
        sites = operations.expected(attempt,other,[(None,x['spent']) for x in attempt['resolution']['rows']])
        for (j,pool,index),spec in sites.items():
            if j == ordinal:
                asserted[i,pool,index] = spec
    groups = operations.grouped(row)
    exact(set(groups),set(asserted),'missing contextual prerequisite')
    for key,spec in asserted.items():
        operations.check_site(row,key,spec,prior,groups[key])


def run_lane(root, lane, builds, transcript, known, owners, domains):
    paired = lane.name not in t.UNPAIRED
    if paired:
        plan = domains[lane.prefix]
    programs = builds['base']['programs']
    closure = builds['reference']
    left = session(root,lane,programs,closure,False)
    right = session(root,lane,programs,closure,True) if paired else None
    previous = reference = None
    tree_job = 0
    path, rows, prior, packets, coins = [lane.origin],[],[],[],{}
    for seq,(key,case) in enumerate(lane.sequence(),lane.activation-1):
        now = next(left)
        tree_job = candidate(root,lane,case,previous,now,tree_job,transcript)
        if case not in (None,t.DETACH,'stale') and not lane.variable and case != t.RESTORE:
            require((case in compare.REFUSALS) == (case in t.REFUSALS), 'inconsistent comparison contract')
        if case is None:
            require(now['session'] not in owners,'duplicate worker session')
            owners.add(now['session'])
        elif case == t.DETACH:
            path.pop()
        elif now['status'] == 'ok':
            path.append(t.name_for(lane,case))
        current = path[-1]
        state_id = canonical_hash(now['observed'])
        exact(state_id,known.setdefault(('left',current),state_id),key+' repeated candidate state')
        row = dict(id=key,case=case,candidate=now['status'],reason=now['reason'],state=state_id,
                   height=now['height'],candidateStages=[a['stages'] for a in now['attempts']])
        if case not in (None,t.DETACH,'stale'):
            frame = t.frame(root,lane,case)
            row.update(rawSha256=sha256(bytes.fromhex(frame['sourceHex'])).hexdigest(),receivedAt=frame['receivedAt'])
            for attempt in now['attempts']:
                packets.extend(pq_packets(attempt,frame,programs))
        if paired:
            other = next(right)
            plan.check(other['observed'])
            row['reference'] = other['status']
            if case is None:
                boot = t.configured(root,lane)
                compare.prefix(boot,other)
                row['route'] = {'checkpoint':[0,105],'fullCommit':[106,lane.activation-1],'trace':lane.trace}
            elif case in (t.DETACH,t.RESTORE):
                expected = reference['observed']['tip'] if case == t.DETACH else compare.consensus(now['observed'])['tip']
                exact([other['status'],other['hash']],['invalidated' if case == t.DETACH else 'reconsidered',expected],key+' restoration')
                require('operations' not in other and 'events' not in other, 'state restoration is not verification')
            else:
                if case != extras.STRUCTURE:
                    exact(other['requestId'],f'{seq}:{row["rawSha256"]}:{row["receivedAt"]}',key+' request scope')
                if case in compare.REFUSALS:
                    row['reached'], decoded = compare.inspect_refusal(case,frame,reference['observed'],other,lane.trace)
                    row['stage'] = other['stage']
                    if decoded is not None and lane.trace:
                        groups = operations.refusal_sites(other,decoded,now['attempts'][0],prior,previous['observed'],coins)
                        prerequisites(root,case,other,prior)
                        operations.target(case, groups)
                else:
                    row['projection'] = compare.transition(frame,previous['observed'],now,other,lane.trace,prior)
                if case != extras.STRUCTURE:
                    prior.append({k:other[k] for k in ('requestId','status','identity','operations')})
            row['installedWork'] = other['observed']['installedWork']
            if 'events' in other:
                row['referenceStages'] = other['events']
            row['coverage'] = state.compare(now['observed'],other['observed'])
            row['coverage']['exactQueryDomainSha256'] = plan.summary['domainSha256']
            ref_id = canonical_hash(other['observed'])
            exact(ref_id,known.setdefault(('right',current),ref_id),key+' repeated reference state')
            row['referenceState'] = ref_id
            if row['candidate'] == 'timeDeferred':
                exact(row['reference'],'deferred','local-time paired outcome')
            reference = other
        rows.append(row)
        operations.remember(coins,now['observed'])
        previous = now
    recorded = t.folder(root,False)/(lane.name+'.stderr')
    check_pq(lane,recorded,packets)
    return rows


def historical_replay(root):
    """Check original historical provider packets, without issuing any new jobs."""
    path = root/'Proofs/Historical'
    prefix = root/'LivePrefix'
    exact(digest(path/'selector-provenance.json'),'7bcf40b71fc2428d4ddc0b6513158088582ac1e3a774151479f5b38a809cc3de',
          'external selector provenance')
    deps = {Path(file).name:pin for pin,file in (row.split(maxsplit=1) for row in
            (path/'reprocessing-dependencies.sha256').read_text().splitlines())}
    for script in ('verify-funded.sh','assemble-funded.py'):
        exact(digest(path/script),deps[script],'historical command')
    exact(digest(t.ROOT/'tools/nu8_funded_prefix_verify.py'),deps['nu8_funded_prefix_verify.py'],'reprocessing source')
    exact(digest(prefix/'h599.json'),'8656ae4bd4ccdc904f276bf95fd7ad8a785c1f659f758f9c0838bf9fb2bc2186',
          'fresh +300s historical cut')
    exact(digest(path/'probe.requests.jsonl'),digest(prefix/'advance.jsonl'),'historical worker commands')
    with ((path/'probe.requests.jsonl').open('rb') as requests,
          (path/'probe.responses.jsonl').open('rb') as responses,
          (path/'native.requests.jsonl').open('rb') as native,
          (path/'native.responses.jsonl').open('rb') as replies):
        initial = economics.loads(next(responses))
        exact([initial['height'],initial['status'],initial['tip']],[0,'initialized',load(prefix/'initialize.jsonl')['block']['hash']],
              'historical replay genesis')
        exact(economics.loads(next(native)),dict(schemaVersion=2,command='hello'),'native start')
        hello = economics.loads(next(replies))
        exact([hello['profileSha256'],hello['sourcePin'],hello['outcome']],
              [t.SOURCES[t.HISTORY],'534549fe6b4c851b4785515fd03380cbea9e1a23','ok'],'historical native selection')
        for height,line,response in zip(range(1,600),requests,responses,strict=True):
            block, = economics.loads(line)['blocks']
            source = block['request']['sourceHex']
            raw = bytes.fromhex(source)
            tip = compare.header(raw)
            result = economics.loads(response)
            exact([result['height'],result['generation'],result['tip'],result['status']],
                  [height,height,tip,'ok'],'historical committed link')
            if height < 108:
                continue
            receipts = block['finalize']['receipts']
            exact(economics.loads(next(native)),dict(schemaVersion=2,command='project',rawBlock=source),'historical project')
            projected = economics.loads(next(replies))
            exact([projected['outcome'],projected['block']['rawSha256'],projected['block']['hash']],
                  ['ok',sha256(raw).hexdigest(),tip],'historical block identity')
            exact(economics.loads(next(native)),dict(schemaVersion=2,command='execute',jobs=[r['job'] for r in receipts]),
                  'historical native jobs')
            exact(economics.loads(next(replies)),dict(schemaVersion=2,outcome='ok',receipts=receipts),
                  'historical native receipts')
        exact(result,load(prefix/'h599.json'),'reprocessed predecessor state')
        exact(economics.loads(next(native)),dict(schemaVersion=2,command='close'),'historical native close')
        exact(economics.loads(next(replies)),dict(schemaVersion=2,outcome='closed'),'historical native stop')
        require(not native.read(1) and not replies.read(1), 'trailing historical jobs')


def fork_issuance(root):
    path = root/'Proofs/Historical'
    exact(digest(path/'fork-mining.json'),'a58c181573790a6fcc53ef81fc807014663f8dab373abb6b84d738f675dd4cd4',
          'fork original issuance')
    issuance = load(path/'fork-mining.json')
    for name,pin in issuance['sourceSha256'].items():
        source = path if name == 'nu8_selection_mine.py' else t.ROOT/'tools'
        exact(digest(source/name),pin,'fork generator '+name)
    branch = root/'Deployment/fork'
    exact(digest(branch/'parent.json'),'a873dd585e70383eca85c8fb1e337545f3b2735a026fe3dcc239338d4306f0a4',
          'fork predecessor observation')
    observed = load(root/'Proofs/Zebra/fork-00-a600-original.json')['observed']
    for h,row in zip(range(506,601),issuance['records'],strict=True):
        header = observed['headers'][h]
        exact([row['height'],row['sha256'],row['bits'],row['time'],row['work']],
              [h,observed['prefix'][h]['rawSha256'],header['nBits'],header['time'],str(observed['headerWork'][h])],
              'issued vs installed fork H'+str(h))


def funded_controls(root, source):
    def raw(case):
        return (root / 'MixedFixtures' / (case+'.raw')).read_bytes()
    # The count, unrelated transactions, fees and removals are held fixed;
    # miner claim and signature controls have independently regenerated headers.
    v5,v6 = raw(t.L1),raw(t.L2)
    payout = 1488+67
    require(int.from_bytes(v5[payout:payout+8],'little') == 83333352 and
            raw(economics.CLAIM)[1487:] == v5[1487:payout]+(83333351).to_bytes(8,'little')+v5[payout+8:],
            'one-unit V5 deficit')
    binding = bytearray(v6[1487:])
    binding[1+9221-32] ^= 1
    require(raw(economics.BINDING)[1487:] == binding and raw(economics.NOTE)[10709:] == v6[10709:] and
            int.from_bytes(v6[payout:payout+8],'little') == 83333350, 'V6 separation')
    factory = load(root / 'LiveFixtures/v6/receipts.json')
    exact([factory['branch'],factory['height'],factory['payout']],[projection.BRANCH,602,83333355],'recovery context')
    sources = load(root / 'Proofs/Build.json')['sources']
    for name,pin in factory['sources'].items():
        # The retained signed fixture predates the typed provider errors. Bind
        # its factory to the verified producer, not to today's verifier source.
        require(sources[name]['sha256']==pin and digest(source / name)==pin, 'factory source')
    mined = [economics.loads(line) for line in (root/'LiveFixtures/miner.jsonl').read_bytes().splitlines()]
    names = (t.L0,t.L1,t.L2,t.L3,economics.CLAIM,economics.NOTE,economics.BINDING,t.X,t.Y)
    for name,log in zip(names,mined,strict=True):
        header = bytes.fromhex(log['stdout'])
        require(header == raw(name)[:1487] and bytes.fromhex(log['argv'][0])[:108] == header[:108],
                'wrong miner input or output: '+name)
    signing = [economics.loads(line) for line in (root/'LiveFixtures/bonsai.jsonl').read_bytes().splitlines()]
    attempt, = load(root/'Campaign/funded-05-live-h602.json')['attempts']
    action, = attempt['transparent']['pq']
    event, = action['events']
    exact(signing[-1],{'request':dict(seed=37,context=b'ZcashT'.hex(),message=action['message']),
                       'response':dict(key=event['key'],signature=event['signature'])},'funded PQ factory join')
    tree = load(root / 'ShieldedFixtures/live-h602-ironwood.json')
    exact(tree['blocks'][-1]['commitmentsWire'],factory['cases']['valid']['noteCommitments'],'recovered note commitments')


def generation(root):
    # Old cold-run history roots were construction inputs only. Join each to
    # its actual earlier producer and to a newly validated publication.
    base = root/'Proofs/Regression'
    cold = base/'Campaign/cold.run.json'
    exact(digest(cold),'64b3990386e8585bd9c8f39f5ac65e96946cc1c4636c3a68130f7b43ae375c6a',
          'historical generation session')
    run = load(cold)
    exact(run['binary'],load(base/'baseline-build.json')['programs']['worker'],'historical generation producer')
    for path,pin in t.isolates.RECEIPTS.items():
        name = Path(path).stem
        request = load(cold.parent/(name+'.request.json'))
        exact(run['records'][name],dict(request=canonical_hash(request),response=pin),'historical generation association')
        exact(digest(base/path),pin,'historical generation response')
        former = compare.consensus(load(base/path)['observed'])
        current = compare.consensus(load(root/path)['observed'])
        exact([former['tip'],former['history']['root']],[current['tip'],t.isolates.HISTORY[current['height']+1]],
              'generation history origin')
        exact(current['history'],former['history'],'current versus retained history')
    miner = '5c310270214ec393b4712350406f283d4f045c1cc599b954e8966eb33e89cc6f'
    factory = '9cd6bbd96c58c71f211c9e851ef29f52672e3a40c7d859be8fd3cb4bcae66b68'
    isolates,anchor,spent = [load(root/'Proofs'/kind/'provenance.json') for kind in ('Isolates','Anchor','SpentPq')]
    exact([p['minerSha256'] for p in (isolates,anchor,spent)],[miner]*3,'isolating miner')
    exact([isolates['pqDifferentMessage']['factorySha256'],spent['factorySha256']],[factory]*2,'fixture signing program')
    # The initial miner summary covers H601-603. The two appended H604
    # records carry their actual parent root per case. Complete that join
    # from the pinned H603 cold exchange above, without editing the summary.
    generation_source = isolates['historySource']
    heights = {int(h) for h in generation_source['roots']}
    require(heights in ({601,602,603},set(t.isolates.HISTORY)), 'construction history range')
    exact(generation_source['roots'],{str(h):t.isolates.HISTORY[h] for h in heights},'construction roots')
    exact(generation_source['receiptSha256'],{k:v for k,v in t.isolates.RECEIPTS.items() if int(k[-8:-5])+1 in heights},
          'historical construction receipts')
    for case,proof in isolates['cases'].items():
        height = int(case[1:4])
        exact([proof['height'],proof['parentHistoryRoot']],[height,t.isolates.HISTORY[height]],'miner parent history')
    exact(spent['historySource']['receiptSha256'],t.spent_pq.RECEIPT,'spent construction receipt')
    exact(set(isolates['cases']),set(t.isolates.NAMES),'isolating inventory')
    for case,proof in {**isolates['cases'],t.additional.anchor.NAME:anchor,t.spent_pq.NAME:spent}.items():
        raw = (root/'MixedFixtures'/(case+'.raw')).read_bytes()
        executable,header,threads = proof['minerCommand']
        exact([Path(executable).name,bytes.fromhex(header)[:108],bytes.fromhex(proof['header']),int(threads)],
              ['nu8-suffix-miner',raw[:108],raw[:1487],2],'miner request and result '+case)


def builds(root, source):
    original = identity.verify(source, root, root / 'Proofs/Qualification.json', t.BASE)
    producer = load(root / 'Proofs/Build.json')
    closure = load(root / 'Proofs/Reference/closure.json')
    modern_build.validate(t.ROOT,root / 'Proofs/Reference',closure)
    exact(canonical_hash(producer['sources']),BASE_SOURCES,'unreviewed maintained source')
    receipt = load(root/'Proofs/Tests/receipt.json')
    exact([receipt['command'],receipt['exit'],receipt['closure'],receipt['log']],
          [test_command(closure),0,identity.info(root/'Proofs/Reference/closure.json'),
           identity.info(root/'Proofs/Tests/reference-tests.log')],'staged Rust test association')
    tests = (root/'Proofs/Tests/reference-tests.log').read_text()
    require('test result: ok. 5 passed; 0 failed' in tests and 'late_callback_is_not_owned_by_the_next_request ... ok' in tests,
            'missing staged classification or callback tests')
    for group in ('expired','funded'):
        selected = t.contract(root,group=='funded')
        exact(selected,load(root / ('Proofs/'+group+'.json')),group+' selected originals')
        for side in ('candidate','reference'):
            lanes = [x.name for x in t.ALL if x.funded == (group=='funded') and (side=='candidate' or x.name not in t.UNPAIRED)]
            before = closure['binary'] if side=='reference' else original['before']
            exact(load(root / 'Proofs' / (side+'-'+group+'.json')), {'lanes':lanes,'beforeAfter':before,'selection':selected},'source and execution seals')
    historical_replay(root)
    generation(root)
    fork_issuance(root)
    funded_controls(root, source)
    for lane in t.VARIABLE:
        t.additional.inputs(root,lane)
    for name,expected,mine in adjacent.variants(root):
        raw = (root / 'MixedFixtures' / (name+'.raw')).read_bytes()
        require((raw[:108],raw[1487:]) == (expected[:108],expected[1487:]) if mine else raw == expected,
                name+' separating mutation')
    return {'base':producer,'reference':closure}


def required():
    return [lane.name for lane in t.ALL]


def coverage(lane, rows):
    """Build obligations from the fixed input contract, not the result count."""
    exact([(r['id'],r['case']) for r in rows],list(lane.sequence()),'missing or substituted mandatory case')
    paired = lane.name not in t.UNPAIRED
    installed = {r['case'] for r in rows if r['candidate']=='ok' and r.get('reference')=='ok'}
    earlier = {'h601-foreign-anchor':'unknown anchor', 'h602-reused-input':'same-kind spent coin',
               'h602-reused-nullifier':'nullifier freshness', 'h603-spent-pq':'candidate spent-coin lookup'}
    companions = {
        'h601-forward-reference':t.B, 'h602-bad-pq-signature':t.C, t.spent_pq.NAME:t.C,
        'h603-duplicate-nullifiers':t.D, 'h604-duplicate-nullifiers':'h604-continuation',
        t.additional.anchor.NAME:'a500-original', t.CLOCK:t.A, t.additional.FUTURE:'a642-original',
        extras.EXCESS:extras.LIMIT, 'h603-bad-orchard':t.SPENDS, 'h603-bad-sapling':t.SPENDS}
    distinctions = {
        'h601-forward-reference':'forward versus earlier transparent dependency',
        'h602-bad-pq-signature':'well-formed PQ signature over another message',
        t.spent_pq.NAME:'spent PQ outpoint, distinct spender with valid signature',
        'h603-duplicate-nullifiers':'intra-block duplicate Sapling nullifier after valid proofs',
        'h604-duplicate-nullifiers':'prior-chain duplicate Sapling nullifier after valid proofs',
        t.additional.anchor.NAME:'unknown Sapling anchor with valid proof and fresh nullifiers',
        t.CLOCK:'retryable local clock, same bytes at inclusive bound',
        t.additional.FUTURE:'retryable local clock, same bytes at header time',
        t.DETACH:'branch-local removal', t.RESTORE:'branch-local restoration'}
    obligations = []
    for pos,row in enumerate(rows):
        case = row['case']
        companion = companions.get(case)
        method = 'original deployment and checked historical replay'
        relation = 'paired installed cut'
        if not paired:
            relation = 'candidate control only'
        elif case in compare.REFUSALS:
            stage,site = compare.REFUSALS[case]
            exact([row.get('stage'),row.get('reached')],[stage,site],'incorrect reached distinction')
            method = 'source-derived mutation and typed production outcome'
            relation = site+'; same classification and unchanged installed parent'
            if companion is None:
                companion = next((r['case'] for r in rows[pos+1:] if r['case'] in installed),None)
            if case == extras.EXCESS:
                companion = 'limit/'+extras.LIMIT
            elif case not in earlier:
                require(companion in installed, 'missing admitted companion: '+case)
            if case in (t.CLOCK,t.additional.FUTURE):
                later = next(r for r in rows[pos+1:] if r['case']==companion)
                require(row['candidate']=='timeDeferred' and row['reference']=='deferred' and
                        row['rawSha256']==later['rawSha256'] and
                        later['receivedAt']-row['receivedAt']==(1 if case==t.CLOCK else 7201),
                        'not an unchanged local-time boundary recheck')
        elif case in (t.DETACH,t.RESTORE):
            relation = 'installed rollback or restoration; not new admission'
        elif case is not None:
            method = 'original bytes, independent projection and paired Commit'
            require(case in installed and 'projection' in row,'missing current admission')
            relation = 'verdict, accounting, installed child and work'
            if lane.trace:
                relation += '; script callbacks or exact cache provenance; shielded dispatch and aggregate verdict'
        obligations.append(dict(id=row['id'],required=True,status='reached',expectation=method,relation=relation,
                                distinction=distinctions.get(case,row.get('reached',case or 'configured cut')),
                                positiveCompanion=companion,source=row.get('rawSha256'),stage=row.get('stage'),
                                outcome=[row['candidate'],row.get('reference')]))
        if case in earlier:
            obligations.append(dict(id=row['id']+':'+earlier[case],status='not reached',required=False,
                                    reason='earlier failure: '+row['reason']+' / '+row['reached']))
    return obligations


def noninterference(records):
    lanes = {r['scenario']:r['observations'] for r in records}
    enabled = {r['case']:r for r in lanes['expired']}
    fields = ('rawSha256','receivedAt','candidate','reference','state','referenceState','stage','reached')
    for r in lanes['untraced']:
        exact([r.get(k) for k in fields],[enabled[r['case']].get(k) for k in fields],
              'trace-on/off verdict, observation or continuation changed')
    return {'paired':['expired','untraced'],'cases':[r['case'] for r in lanes['untraced'][1:]],
            'scope':'same instrumented executable; recording disabled, not an uninstrumented binary'}


def matrix(root, source, transcript, domains):
    qualified = builds(root,source)
    known,owners,records = {},set(),[]
    for lane in t.ALL:
        key = lane.name
        paired = key not in t.UNPAIRED
        rows = run_lane(root,lane,qualified,transcript,known,owners,domains)
        footprint = domains[lane.prefix].summary if paired else None
        candidate_file = t.folder(root,False) / (lane.name+'.run.json')
        reference_file = t.folder(root,True) / (lane.name+'.run.json')
        left = load(candidate_file)
        right = load(reference_file) if paired else None
        closure = qualified['reference']
        build = qualified['base']
        source_key = canonical_hash([build['sources'],closure['instrumentedSourceSha256'],closure['crateSha256']])
        contract = (t.additional.inputs(root,lane) if lane.variable else
                    load(root / 'Proofs' / ('funded.json' if lane.funded else 'expired.json')))
        profile_pin = contract['profile.json'] if lane.variable else t.SOURCES[lane.profile]
        trust = origin(lane,CHECKPOINT if paired else SUPPLIED if key=='supplied' else 'operational_control')
        obligations = coverage(lane,rows)
        gaps = [o['id'] for o in obligations if o['required'] and o['status']!='reached']
        record = observations.seal_row(key,contract=canonical_hash([contract,trust,obligations,footprint]),source=source_key,
            toolchains={'candidate':qualified['base']['tool_versions'],'reference':closure['tools'] if paired else None},
            inputs=[{'profile':lane.profile,'sha256':profile_pin}],
            executables=[x['binary'] for x in (left,right) if x],command=left['argv'],
            receipt=identity.info(candidate_file),executions=len(rows)-1,exit_code=None if gaps else 0,
            failure='unmet: '+', '.join(gaps) if gaps else None)
        if lane.name == 'fork':
            left_chain = load(root/'Proofs/Zebra/funded-00-live-h600.json')['observed']
            right_chain = load(root/'Proofs/Zebra/fork-00-a600-original.json')['observed']
            exact(left_chain['prefix'][:506],right_chain['prefix'][:506],'common installed H505')
            require(left_chain['prefix'][506] != right_chain['prefix'][506] and
                    int(left_chain['chainWork']) < int(right_chain['chainWork']), 'nonseparating fork')
            record['branches'] = {'common':left_chain['prefix'][505],'divergeAt':506,
                                  'workAt600':[left_chain['chainWork'],right_chain['chainWork']],
                                  'selection':selector.join(root)}
        record.update(candidateRevision=build['revision'],candidatePath=left['path'],
                      referenceRevision=closure['selection']['zebra']['revision'] if paired else None,
                      activation=lane.activation,origin=lane.origin,checkTime='receivedAt per request',
                      historicalVerification='ZPOON receipt replay; Zebra checkpoint through H105, then full Commit' if paired else None,
                      deployment=identity.info(root/'Proofs/Build.json'),historyContract=trust,obligations=obligations,
                      queries=footprint,
                      freshness={'candidate':'recorded','reference':'recorded' if paired else 'not paired',
                                 'originals':'retained; see input and generation receipts',
                                 'selector':'reconsumed external session only' if lane.name=='fork' else None},
                      referenceBuild=identity.info(root/'Proofs/Reference/closure.json') if paired else None,
                      referenceCommand=right['argv'] if paired else None,referencePath=right['path'] if paired else None,
                      referenceReceipt=identity.info(reference_file) if paired else None,
                      domain='configured history' if paired else 'supplied state' if key=='supplied' else 'exchange control',
                      observations=rows)
        records.append(record)
    with tempfile.TemporaryDirectory() as temp:
        report = observations.write_report(Path(temp)/'report.json',required(),records)
    report['historicalRegression'] = regression.review(root)
    report['claim'] = CHECKPOINT
    report['applicability'] = {
        'current':t.BASE,'sourceTree':BASE_SOURCES,
        'candidate':'recorded maintained build, module and kernel audit, providers and selected sessions',
        'reference':'recorded isolated build and router sessions with read-only overlay and clock input',
        'historical':'retained pre-activation primitive receipts; recorded configured replay, no public ancestry claim',
        'generation':'retained original cases, previous cold roots, fixture binary identities and isolating headers',
        'reconsumption':{'reviewedArchive':'b530b2d8e9dced3ff38e12e67666cb87c6e40a401f0ee717091c24a38c8df014',
                         'scope':'reader replay; additional missing tree primitives only, not new validation sessions',
                         'querySupplement':identity.info(root/queries.SUPPLEMENT)},
        'constructionInputs':{'archive':regression.ARCHIVE,'receipts':t.isolates.RECEIPTS,
                              'parentRootByChildHeight':{str(h):v for h,v in t.isolates.HISTORY.items()},
                              'join':'H604 appended cases bound through per-case parent root and retained H603 cold receipt'},
        'opaque':['native proof internals','recovery plaintext','private state outside the tested footprint'],
        'sharedTrust':['fixture factories','cryptographic SDKs and circuits','native providers','compiler and process recording'],
        'strongerOrigin':{'id':FULL,'status':'blocked','required':False,'range':[1,105]}}
    report['noninterference'] = noninterference(records)
    return report
