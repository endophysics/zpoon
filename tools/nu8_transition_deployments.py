"""Additional configured histories issued by the deployment campaign, not supplied cuts."""
from hashlib import sha256
from itertools import islice
import json
import shutil

from nu8_acceptance_exact import exact
import nu8_acceptance_projection as projection
from nu8_acceptance_stages import MILESTONES, check_resolution
import nu8_acceptance_trees as runtime
import nu8_header_provider as headers
import nu8_transition_anchor as anchor
import nu8_suffix as suffix
from nu8_funded_prefix_mine import decode
from nu8_parallel_batch_publication import check_attempt_identity, check_failure
from report_transport import cause_schema
from review_transport import digest,load,require
import v7_transparent_cases as transparent

SOURCES = {
    'a500': (
        ('funded-profiles/funding-after.json','2c83cea5538ebac6da01d95eaed37be6a896657ebf1f736fd06cc0f58e65bb70'),
        ('funded-after-cut/initialize.jsonl','ff931e8533af265b1883070e9491c78dd8730c713de48f33d40a15fc453bfe8f'),
        ('funded-after-fork/advance.jsonl','bee6d7c2089768b37ede499854aa7a2861c9791f8267cb8cee08b926e6945ddf'),
        ('funded-after-fork/parent.json','b1b730f0b5f2fffd99f22d182176be47dc71b51d9a5420432b11ecfc7f554dd0'),
        ('funded-a500-original/cases.json','9ca5e4e9954eedb71b65ef4eb1ff3af2e1598b4c7a34067ea45b166de7c7e543')),
    'a642': (
        ('a642-compatible.json','878434d0bc60a40ff3211f9ddaea2def6683d98f638ef8fd58be962de66e7af9'),
        ('a642-complete/initialize.jsonl','fe209e23e1be81477c68ce2bf832ce520f265665b90d91e7354dee35e56c37f7'),
        ('a642-complete/advance.jsonl','6c7a5f361e52c9c20cb537b36f2ec88202a363e470f434524554fb68dffef8d9'),
        ('a642-complete/parent.json','27f591eca70ea9866295d3f3ba4d2d36c67a9c04415c568e75822fcb687ec12e'),
        ('a642-final-cases.json','dfdc2969ae9fcb54ba4fe0e4b21b23a3b9b83caf82efb00bb8a1148222eb2577'))}
FILES = ('profile.json','initialize.jsonl','advance.jsonl','parent.json','cases.json')
FUTURE, MEDIAN, BITS = 'a642-local-future','a642-median','a642-difficulty'


def profile_pin(lane):
    if lane.name == 'fork':
        return 'f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7'
    return SOURCES[lane.name][0][1]


def fork_inputs(root,p):
    # Both original histories use precisely the same historical receipt stream
    # through H505. They have separate historical links *before* NU8.
    shared = root / 'LivePrefix'
    exact(digest(p/'initialize.jsonl'),digest(shared/'initialize.jsonl'),'cross-activation genesis')
    with (p/'advance.jsonl').open('rb') as fork, (shared/'advance.jsonl').open('rb') as primary:
        for h,x,y in zip(range(1,600),fork,primary,strict=True):
            if h <= 505:
                require(x == y,'changed common ancestor')
            else:
                for line,spacing in ((x,1),(y,300)):
                    raw = bytes.fromhex(json.loads(line)['blocks'][0]['request']['sourceHex'])
                    require(int.from_bytes(raw[100:104],'little') == 1795825577+spacing*(h-505),
                            'wrong pre-activation divergence')
    require(digest(p/'profile.json') == digest(projection.LIVE_PROFILE),'fork profile selection')
    return {name:digest(p/name) for name in (*FILES[:-1],'h600.hex')}


def acquire(root,lane,originals):
    p = root / lane.prefix
    p.mkdir(parents=True,exist_ok=False)
    if lane.name == 'fork':
        shutil.copyfile(projection.LIVE_PROFILE,p/'profile.json')
        shutil.copyfile(root/'LivePrefix/initialize.jsonl',p/'initialize.jsonl')
        with (p/'advance.jsonl').open('xb') as advances, (root/'LivePrefix/advance.jsonl').open('rb') as primary:
            advances.writelines(islice(primary,505))
            with (originals/'advance.jsonl').open('rb') as branch:
                shutil.copyfileobj(branch,advances)
        shutil.copyfile(originals/'h599.json',p/'parent.json')
        (p/'h600.hex').write_text((originals/'h600.raw').read_bytes().hex())
        return
    for (name,pin),file in zip(SOURCES[lane.name],FILES,strict=True):
        require(digest(originals / name) == pin, 'different deployment fixture '+name)
        shutil.copyfile(originals / name,p / file)
    source = (originals / SOURCES[lane.name][-1][0]).parent
    for step in load(p / 'cases.json')['steps']:
        raw = (source / step['file']).read_bytes()
        require(sha256(raw).hexdigest() == step['sha256'],'new deployment block')
        (p / (step['sha256']+'.hex')).write_text(raw.hex())


def inputs(root,lane):
    p = root / lane.prefix
    if lane.name == 'fork':
        return fork_inputs(root,p)
    pins = {k:v for k,(_,v) in zip(FILES,SOURCES[lane.name],strict=True)}
    exact({k:digest(p / k) for k in FILES},pins,lane.name+' sealed deployment')
    steps = load(p / 'cases.json')['steps']
    require(len(steps) == len(lane.cases) - int(lane.name=='a500'),'original boundary count')
    for case in lane.cases:
        frame(root,lane,case)
    if lane.name=='a500':
        anchor.check(root)
        pins[anchor.NAME] = digest(root/'MixedFixtures'/(anchor.NAME+'.raw'))
    return pins


def frame(root,lane,case):
    p = root / lane.prefix
    if lane.name == 'fork':
        return {'sourceHex':(p/'h600.hex').read_text(),'receivedAt':1795825672}
    if case == anchor.NAME:
        raw = (root/'MixedFixtures'/(case+'.raw')).read_bytes()
        return {'sourceHex':raw.hex(), 'receivedAt':int.from_bytes(raw[100:104],'little')}
    step = load(p / 'cases.json')['steps'][lane.cases.index(case)-int(lane.name=='a500')]
    raw = bytes.fromhex((p / (step['sha256']+'.hex')).read_text())
    require(sha256(raw).hexdigest() == step['sha256'],case+' changed original')
    return {'sourceHex':raw.hex(),'receivedAt':step['receivedAt']}


def history(root,lane,height):
    # All selected deployment additions are coinbase-only with no shielded effects.
    origin = load(root / lane.prefix / 'parent.json')['state']['snapshot'][0]['state']
    roots = tuple(bytes.fromhex(origin[p+'Root'])[::-1] for p in projection.POOLS)
    epoch = projection.HistoryEpoch(3,projection.BRANCH)
    frontier = projection.HistoryFrontier(epoch)
    for h in range(lane.activation,height+1):
        raw = bytes.fromhex(frame(root,lane,f'a{h}-original')['sourceHex'])
        source = projection.HistorySource(sha256(sha256(raw[:1487]).digest()).digest(),
                                          raw[100:108],(0,0,0),(0,0))
        frontier = frontier.append(source.leaf(h,roots,epoch))
    return frontier.cache()


def check_outcome(row, attempt, status, legacy, code, label, *, schema, **site):
    exact(row['status'], status, label+' terminal status')
    if attempt is not None:
        exact(attempt['status'], status, label+' attempt status')
        check_failure(attempt, legacy, code, label, schema=schema, **site)
    check_failure(row, legacy, code, label+' terminal', schema=schema, **site)


def check(root,lane,case,previous,now,job,transcript):
    initial = lane.activation-1
    profile = load(root / lane.profile)
    pin = profile_pin(lane)
    current = now['observed']
    after = current['historical']['snapshot'][0]['state']
    exact([current['nu8Activation'],current['stop'],current['decision'],after['profileSha256']],
          [lane.activation,profile['consensus'].get('nu8Stop'),projection.DECISION,pin],'additional deployment selection')
    exact([now['basis'],now['announced'],now['phase']],
          ['funded-history' if lane.funded else 'historical',None,'historical' if now['height']==initial else 'modern'],
          'deployment basis')
    schema = cause_schema(now, cause_schema(previous, None) if previous is not None else None)
    if case is None:
        check_outcome(now, None, 'initialized', '', None, 'deployment bootstrap', schema=schema)
        parent = load(root / lane.prefix / 'parent.json')['state']
        exact(current['historical'],parent,'independently replayed cut')
        exact([now['height'],now['status'],now['issued'],now['generation'],now['attempts'],current['fdldf']],
              [initial,'initialized',[],0,[],0],'deployment bootstrap')
        exact(projection._table(current['entries']),projection._table([projection._typed_legacy(c) for _,c in parent['maps']['utxos']]),'deployment initial coins')
        return job
    source = frame(root,lane,case)
    raw = bytes.fromhex(source['sourceHex'])
    target = decode(int.from_bytes(raw[104:108],'little'))
    work_hash = sha256(sha256(raw[:1487]).digest()).digest()
    require(headers.verify(raw[:1487],200,9) and int.from_bytes(work_hash,'little') <= target, 'additional proof of work')
    before = previous['observed']['historical']['snapshot'][0]['state']
    h = before['height']+1
    a, = now['attempts']
    exact([a['treeJob'],a['generation'],a['profile'],a['height'],a['parent'],a['receivedAt'],now['session'],now['generation']],
          [job+1,previous['generation'],pin,h,before['tip'],source['receivedAt'],previous['session'],previous['generation']+1],case+' ownership')
    fingerprint = sha256(raw).hexdigest()
    if schema:
        check_attempt_identity(a, fingerprint, previous['session'],
                               block=work_hash[::-1].hex() if a['status']=='ok' else None)
    if case == anchor.NAME:
        check_outcome(now, a, 'rejected',
                      'Zcash.Experimental.NU8.ShieldedState.Inventory.Error.anchor (Zcash.Experimental.NU8.ShieldedState.Pool.sapling)',
                      'shielded anchor', case, schema=schema, pool='sapling')
        exact([now['status'],now['issued'],now['progress'],a['stages'],a['earlySource']],
              ['rejected',previous['issued'],0,MILESTONES[:2],fingerprint],case+' rejection stage')
        exact(a['equihash'],{'request':{'job':previous['generation'],'raw':raw[:1487].hex(),'n':200,'k':9},'valid':True},
              'anchor header prerequisites')
        exact(current,previous['observed'],case+' unchanged child')
        return job+1
    if case in (BITS,MEDIAN,FUTURE):
        positive = bytes.fromhex(frame(root,lane,'a642-original')['sourceHex'])
        if case == FUTURE:
            require(raw == positive and int.from_bytes(raw[100:104],'little') - source['receivedAt'] == 7201,'same future bytes')
        else:
            lo,hi = (100,104) if case == MEDIAN else (104,108)
            require(raw[:lo] == positive[:lo] and raw[lo:hi] != positive[lo:hi] and raw[hi:108] == positive[hi:108] and
                    raw[1487:] == positive[1487:],'non-isolating header')
            if case == MEDIAN:
                headers_ = projection._page_contents(previous['observed']['historical']['snapshot'])['headers']
                require(int.from_bytes(raw[100:104],'little') <= sorted(r['time'] for r in headers_[-11:])[5],
                        'not a median-time violation')
        if case == FUTURE:
            check_outcome(now, a, 'timeDeferred', 'local-future', 'time', case, schema=schema, category='deferred')
        else:
            check_outcome(now, a, 'rejected', 'header context', 'difficulty' if case == BITS else 'header-time',
                          case, schema=schema)
        exact([now['issued'],now['progress'],a['stages'],a['earlySource']],
              [previous['issued'],0,MILESTONES[:2],fingerprint],case+' rejection stage')
        exact(current,previous['observed'],case+' unchanged child')
        return job+1
    check_outcome(now, a, 'ok', '', None, case, schema=schema)
    exact([now['issued'],now['progress'],now['height'],a['stages']],
          [[previous['generation'],*previous['issued']],1,h,MILESTONES],case+' accepted and published')
    exact(a['equihash'],{'request':{'job':previous['generation'],'raw':raw[:1487].hex(),'n':200,'k':9},'valid':True},case+' header request')
    exact([a['old'],a['transparent'],a['shielded'],a['recovery']],[[],{'legacy':[],'pq':[]},[],[]],case+' coinbase-only domain')
    exact(a['scope'],{'block':work_hash[::-1].hex(),'fingerprint':fingerprint,'generation':previous['generation'],
                      'session':previous['session']},'owned original')
    parent = before['nsmValueBalance']
    additional = (parent*(6931680000//864)+9999999999)//10000000000
    total = 104166666+additional
    deposits = [(0,total*12//100),(1,total*8//100)] if lane.funded else []
    outputs = [transparent.legacy(total-sum(v for _,v in deposits),b'\x51')]
    tx = suffix.old_coinbase(6,projection.BRANCH,h,outputs) if h == 643 else suffix.v7_coinbase(projection.BRANCH,h,total,deposits,outputs)
    require(raw[1487:] == bytes([1])+tx,'additional original reward/shares')
    exact([after['nsmValueBalance'],after['deferredValueBalance'],current['fdldf'],after['chainWork']],
          [parent-additional,before['deferredValueBalance']+dict(deposits).get(0,0),dict(deposits).get(1,0),
           str(int(before['chainWork'])+((1<<256)//(target+1)))],'additional economic and work projection')
    mmr = history(root,lane,h)
    projection.check_child(root,previous['observed'],current,case,raw,h,mmr,
                           activation=lane.activation, stop=profile['consensus'].get('nu8Stop'))
    exact(a['history'],{'leaves':h-initial,'branch':projection.BRANCH,'nodes':mmr['nodeCount'],'root':mmr['root']},
          'additional history construction')
    exact(a['charges'],dict.fromkeys(('total','pq','p2sh','dynamic','covered'),0),'coinbase sigops')
    cut = {'profile':pin,'parentId':raw[4:36].hex(),'parent':str(h-1),
           'height':str(h),'activation':str(lane.activation),'maxSubsidy':'1250000000',
           'revision':'fe4349d6a619e05226c261a9b2517c86a5fe18bf'}
    parsed = projection._parsed(raw)
    _, resolved, effects, _ = projection._project_transactions(previous['observed']['entries'], parsed, h)
    q = {'id': f"{previous['session']}:{previous['generation']}", 'epoch': str(projection.BRANCH),
         'job': str(previous['generation']), 'budget': '2000000'}
    check_resolution(case, a['resolution'], previous['observed'], cut, parsed['occurrences'],
                     resolved, raw, q, (dict(deposits).get(0,0), dict(deposits).get(1,0)))
    runtime.check(a,before,effects,work_hash[::-1].hex(),fingerprint,transcript)
    return job+1
