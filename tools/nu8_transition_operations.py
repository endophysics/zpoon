"""Request-owned operations. A cache entry is not a fresh native callback."""
from collections import defaultdict
from hashlib import sha256

from nu8_acceptance_exact import exact
import nu8_acceptance_projection as projection
from review_transport import require
from v7_reference import compact

SCRIPT = ('Legacy', 'Pq')
POOLS = ('Sapling', 'Orchard', 'Ironwood')


def context(tx, pool, spent):
    # zebra-script CachedFfiTransaction::write_context: witnessed ID in wire
    # order, consensus branch, then BOTH previous-output vectors in input order.
    data = bytearray((SCRIPT.index(pool), 1))
    data.extend(bytes.fromhex(tx['txid'] + tx['auth']))
    data.extend(projection.BRANCH.to_bytes(4, 'little'))
    for kind in ('legacy', 'pq'):
        group = [c for c in spent if c['kind'] == kind]
        data.extend(compact(len(group)))
        for coin in group:
            data.extend(int(coin['value']).to_bytes(8, 'little'))
            if kind == 'legacy':
                script = bytes.fromhex(coin['script'])
                data.extend(compact(len(script)))
                data.extend(script)
            else:
                data.extend((int(coin['format']), int(coin['scheme'])))
                data.extend(bytes.fromhex(coin['commitment']))
    return sha256(sha256(data).digest()).hexdigest()


def callbacks(pool, site):
    if pool == 'Legacy':
        return [dict(event='legacy', message=e['digest']) for e in site['events'] if e['kind'] == 'verify']
    return [dict(event='checker'), *(dict(event='bonsai', message=site['message'], signing=b'ZcashT'.hex(),
                key=sha256(bytes.fromhex(e['key'])).hexdigest(), signature=sha256(bytes.fromhex(e['signature'])).hexdigest(),
                accepted=e['accepted']) for e in site['events'] if e['operation'] == 'verify')]


def expected(attempt, transactions, frames):
    sites = {}
    for kind, records in attempt['transparent'].items():
        for site in records:
            i, pool = site['occurrence'], kind.title()
            key = i, pool, site['index']
            require(key not in sites, 'duplicate script site')
            sites[key] = context(transactions[i], pool, frames[i][1]), callbacks(pool, site), []
    for site in attempt['old']:
        i = site['transaction']
        key = i, 'Legacy', site['input']
        require(key not in sites, 'duplicate legacy site')
        sites[key] = context(transactions[i], 'Legacy', frames[i][1]), [], []
    for item in attempt.get('shielded', []):
        req = item['request']
        i, pool = int(req['scope']['ordinal']), req['pool'].title()
        calls = [c for c in item['response']['calls'] if c['role'] in ('actionSignature', 'spendSignature', 'binding')]
        require(calls and all(c['accepted'] is True for c in calls), 'missing healthy native signatures')
        binding, = [c['args']['message'] for c in calls if c['role'] == 'binding']
        if transactions[i]['version'] == 7:
            messages = [dict(index=c['index'] if c['index'] is not None else 0,
                             role=c['role'], message=c['args']['message']) for c in calls]
        else:
            require(all(c['args']['message'] == binding for c in calls), 'different shared sighashes')
            messages = [dict(index=0, role='shared', message=binding)]
        require((i,pool,0) not in sites, 'duplicate shielded bundle')
        sites[i,pool,0] = binding, [], messages
    return sites


def cache(result):
    return {'event':'cache', 'result':result}


def grouped(row):
    groups = defaultdict(list)
    for event in row['operations']:
        i, pool, index = event['occurrence'], event['pool'], event['index']
        txs = row['identity']['transactions']
        require(type(i) is int and 0 <= i < len(txs) and type(index) is int and index >= 0 and
                pool in SCRIPT + POOLS, 'invalid operation site')
        exact([event['request'],event['txid']], [row['requestId'],txs[i]['txid']], 'foreign operation owner')
        key = (i, pool, index if pool in SCRIPT else 0)
        groups[key].append(event)
    return groups


def check_site(row, key, spec, prior, actual):
    i,pool,index = key
    digest, body, dispatch = spec
    tx = row['identity']['transactions'][i]
    def events(request, occ, actions):
        base = dict(request=request['requestId'], occurrence=occ, txid=tx['txid'], pool=pool)
        return ([dict(base, **msg, context='', event='dispatch') for msg in dispatch] +
                [dict(base, **event, index=index, context=digest) for event in actions])
    fresh = [cache('miss'), *body, cache('verified'), cache('inserted')]
    if actual[-1].get('result') != 'hit':
        exact(actual, events(row,i,fresh), 'missing, unsuccessful or foreign operation')
        return {'site':list(key), 'result':'verified', 'context':digest, 'dispatch':dispatch, 'callbacks':body}
    exact(actual, events(row,i,[cache('hit')]), 'duplicate or surplus cache hit')
    for earlier in reversed(prior):
        for j, previous in enumerate(earlier['identity']['transactions']):
            # Reordering a block can move a transaction; that must not move
            # another occurrence's events or change this operation's inputs.
            if dict(previous,ordinal=i) != tx:
                continue
            receipts = grouped(earlier).get((j,pool,index))
            if receipts and receipts == events(earlier,j,fresh):
                exact(receipts,events(earlier,j,fresh),'cache insertion association')
                return {'site':list(key),'result':'hit','context':digest,'dispatch':dispatch,
                        'verifiedAt':earlier['requestId'],'occurrence':j,'previousStatus':earlier['status']}
    raise ValueError('cache hit without successful exact insertion')


def verify(row, attempt, transactions, frames, prior):
    sites = expected(attempt,transactions,frames)
    groups = grouped(row)
    exact(set(groups), set(sites), 'missing or surplus operation site')
    return [check_site(row,key,sites[key],prior,groups[key]) for key in sorted(sites)]


def refusal(row, raw, attempt, prior):
    # Early exit may cancel siblings. Check actual site ownership and allowed
    # prefixes, not a fictional complete success. Only check_site can grant
    # credit and only against the independently resolved consuming occurrence.
    txs = row['identity']['transactions']
    decoded = projection.block.expected(dict(id='refusal',job=1,sourceHex=raw.hex(),start=0,limit=len(raw),
                                             countBudget=100,budget=2000000))['occurrences']
    q = {'id':'refusal','epoch':str(projection.BRANCH),'job':'1','budget':'2000000'}
    allowed = {}
    for i,(tx,occ) in enumerate(zip(txs,decoded,strict=True)):
        data = bytes.fromhex(occ['rawHex'])
        source = projection._source(data)
        version, txid, _, inputs, _, detail = projection.coins._frame(q,dict(source=source,ordinal=str(i),selection=None))
        exact([tx[k] for k in ('ordinal','bytes','sha256','txid','auth','version','branch')],
              [i,len(data),sha256(data).hexdigest(),txid,projection._display(occ['authorizationLeaf']),version,projection.BRANCH],
              'refusal original transaction')
        for pool in SCRIPT:
            for n in range(sum(kind==pool.lower() for _,_,kind in inputs)):
                allowed[i,pool,n] = []
        if version == 7:
            budget = dict.fromkeys(('perMap','entries','payload','totalPayload','items'),'2000000')
            pools = [projection._modern_event(x) for x in projection.shielded.observe(dict(source,budget=budget))['pools']]
        else:
            events = projection._legacy_events(detail,version)
            pools = [events[p.lower()] for p in POOLS]
        for pool,effect in zip(POOLS,pools,strict=True):
            if effect['leaves'] or effect['nullifiers']:
                role = 'spendSignature' if pool=='Sapling' else 'actionSignature'
                allowed[i,pool,0] = ([(role,n) for n in range(len(effect['nullifiers']))] + [('binding',0)]
                                     if version==7 else [('shared',0)])
    groups = grouped(row)
    for key, receipts in groups.items():
        require(key in allowed, 'foreign refusal site')
        i,pool,index = key
        dispatch = allowed[key]
        body = receipts[len(dispatch):]
        messages = []
        for (role,n), e in zip(dispatch,receipts[:len(dispatch)],strict=True):
            msg = dict(message=e['message'],role=role,index=n)
            exact(e,dict(msg,request=row['requestId'],occurrence=i,txid=txs[i]['txid'],pool=pool,
                         context='',event='dispatch'),'wrong pool dispatch')
            messages.append(msg)
        if not body:
            continue
        digest = body[0]['context']
        require(len(bytes.fromhex(digest))==32 and (not dispatch or messages[-1]['message']==digest), 'cache binding mismatch')
        base = dict(request=row['requestId'],occurrence=i,txid=txs[i]['txid'],pool=pool,index=index,context=digest)
        actions = []
        for event in body:
            payload = {k:v for k,v in event.items() if k not in base}
            exact(event,dict(base,**payload),'foreign refusal context')
            fields = {'cache':{'result'},'legacy':{'message'},'checker':set(),
                      'bonsai':{'key','message','signature','signing','accepted'}}
            require(set(payload)==fields[payload['event']]|{'event'}, 'surplus refusal receipt')
            actions.append(payload)
        if actions == [cache('hit')]:
            # No credit for a failure or another hit. For script hits in a
            # rejected block the source may have been spent on this branch.
            source = next((grouped(p).get((j,pool,index)) for p in reversed(prior)
                           for j,tx in enumerate(p['identity']['transactions']) if dict(tx,ordinal=i)==txs[i]
                           and any(e.get('result')=='inserted' for e in grouped(p).get((j,pool,index),[]))),None)
            require(source is not None, 'orphan refusal cache hit')
            check_site(row,key,(digest,[{k:v for k,v in x.items() if k not in base}
                                         for x in source[len(dispatch)+1:-2]],messages),prior,receipts)
            continue
        require(actions[0] == cache('miss'), 'missing cache miss')
        tail = [a for a in actions[1:] if a['event']=='cache']
        require(tail in ([],[cache('failed')],[cache('verified'),cache('inserted')]), 'invalid refusal cache sequence')
        callback = actions[1:len(actions)-len(tail)]
        types = [e['event'] for e in callback]
        require(types in ([[],['checker'],['checker','bonsai']] if pool=='Pq' else [[],['legacy']] if pool=='Legacy' else [[]]),
                'surplus refusal callback')
        if pool in SCRIPT and 'resolution' in attempt:
            spent = attempt['resolution']['rows'][i]['spent']
            exact(digest,context(txs[i],pool,spent),'refusal previous coin context')
            for site in attempt['transparent'][pool.lower()]:
                if (site['occurrence'],site['index']) == (i,index) and tail:
                    exact(callback,callbacks(pool,site),'refusal callback binding')
                    exact(tail,[cache('failed')] if site['outcome']!='ok' else [cache('verified'),cache('inserted')],
                          'refusal script verdict')
    return groups
