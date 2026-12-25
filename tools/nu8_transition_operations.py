"""Request-owned operations. A cache entry is not a fresh native callback."""
from collections import defaultdict
from hashlib import sha256

from nu8_acceptance_exact import exact
import nu8_acceptance_projection as projection
import nu8_acceptance_bundles as bundles
import v7_digest_reference as signing
import v7_legacy_reference as legacy
import v7_pq_reference as pq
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
        sites[key] = context(transactions[i], 'Legacy', frames[i][1]), callbacks('Legacy', site), []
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


def script_callback(q, source, version, detail, spent, pool, index):
    if version != 7:
        from nu8_resource_old import jobs
        frame = projection.coins._frame(q, source)
        row = dict(ordinal='0', version=str(version), txid=frame[1], coinbase=False, spent=spent)
        traces = jobs([{'rawHex': source['source']['bytes']}], [frame], [row])
        site = traces[index]
        return callbacks('Legacy', site), site['outcome']
    result = signing.expected(projection.coins._digest_request(q,source,'all',spent))
    require(result['status'] == 'ok', 'refusal source signing')
    kind = pool.lower()
    matches = [s['digest'] for s in result['signatures'] if s['kind'] == kind and s['index'] == index]
    require(len(matches) == 1, 'refusal script signing site')
    message, = matches
    coin = [c for c in spent if c['kind'] == kind][index]
    record = detail['inputs' if pool == 'Legacy' else 'pqInputs'][index]
    locktime = 0 if detail['lockTime'] is None else int(detail['lockTime'][0])
    sequence = int(record['sequence'][0])
    script = record['auth']['scriptSig'][2]
    if pool == 'Legacy':
        result = legacy.execute({'unlock':script, 'lock':coin['script'], 'lockTime':locktime,
                                 'sequence':sequence, 'inputIndex':index,
                                 'outputCount':len(detail['outputs']), 'message':message})
        return callbacks(pool, {'events':result['events']}), result['status']
    encoded = bytes.fromhex(script)
    args, body = pq.parse(encoded, bytes.fromhex(coin['commitment']))
    outcome, events, _ = pq.execute(args,body,len(encoded),locktime,sequence,bytes.fromhex(message))
    return callbacks(pool, {'message':message,'events':events}), outcome


def remember(coins, observed):
    for entry in observed['entries']:
        coin = projection._coin(entry)
        coins[coin['hash'], int(coin['index'])] = coin


def decoded_identity(decoded, height, parent):
    """The paired suffix is in the checked NU8 epoch, even on early rejection."""
    header = decoded['header']
    exact(header['parentHash'], parent, 'decoded identity parent')
    transactions = []
    for occ in decoded['occurrences']:
        data = bytes.fromhex(occ['rawHex'])
        version = int(occ['format'][1:])
        exact(int.from_bytes(data[8:12], 'little'), projection.BRANCH, 'decoded transaction branch')
        # V5/V6 have no NSM delta. Read V7's signed wire value before
        # any balance, input availability or authorization requirements.
        removal = 0
        if version == 7:
            deltas = occ['envelope']['value']['deltas']
            removal = next((int(v) for t, variant, v in deltas if (t, variant) == ('6', '0')), 0)
        transactions.append({'ordinal':occ['ordinal'], 'bytes':len(data), 'sha256':sha256(data).hexdigest(),
            'version':version, 'txid':projection._display(occ['txid']),
            'auth':projection._display(occ['authorizationLeaf']), 'removalBalance':removal,
            'branch':projection.BRANCH})
    return {'hash':header['hash'], 'height':height, 'parent':parent, 'branch':projection.BRANCH,
            'transactions':transactions}


def refusal_identity(row, raw, parent):
    decoded = projection.block.expected(dict(id='refusal',job=1,sourceHex=raw.hex(),start=0,limit=len(raw),
                                             countBudget=100,budget=2000000))
    require(decoded['status'] == 'ok', 'refusal source decoding')
    expected = decoded_identity(decoded, parent['height'] + 1, parent['tip'])
    exact(row.get('identity'), expected, 'refusal decoded identity')
    return decoded['occurrences']


def refusal(row, raw, attempt, prior, predecessor, coin_history=None):
    parent = predecessor['historical']['snapshot'][0]['state']
    decoded = refusal_identity(row, raw, parent)
    return refusal_sites(row, decoded, attempt, prior, predecessor, coin_history)


def refusal_sites(row, decoded, attempt, prior, predecessor, coin_history=None):
    # Early exit may cancel siblings. Check actual site ownership and allowed
    # prefixes, not a fictional complete success. Only check_site can grant
    # credit and only against the independently resolved consuming occurrence.
    txs = row['identity']['transactions']
    q = {'id':'refusal','epoch':str(projection.BRANCH),'job':'1','budget':'2000000'}
    allowed, sources, inputs_by_occurrence, details = {}, [], [], []
    current = {(c['hash'], int(c['index'])): c for c in map(projection._coin, predecessor['entries'])}
    require(len(current) == len(predecessor['entries']), 'duplicate predecessor coin')
    inventory = dict(coin_history or ())
    inventory.update(current)
    height = row['identity']['height']
    for i,occ in enumerate(decoded):
        data = bytes.fromhex(occ['rawHex'])
        source = projection._source(data)
        tx_source = dict(source=source,ordinal=str(i),selection=None)
        version, txid, cb, inputs, outputs, detail = projection.coins._frame(q,tx_source)
        sources.append(tx_source)
        inputs_by_occurrence.append(inputs)
        details.append(detail)
        for n,out in enumerate(outputs):
            coin = {'hash':txid, 'index':str(n), **out, 'created':str(height),
                    'coinbase':cb, 'version':str(version), 'creator':str(i)}
            if projection.coins._eligible(coin):
                inventory[txid,n] = coin
        exact([txs[i]['txid'], txs[i]['version']], [txid, version], 'refusal input identity')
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
        inputs = inputs_by_occurrence[i]
        spent = [inventory.get((h,n)) for h,n,_ in inputs]
        if any(c is None or c['kind'] != kind for c,(_,_,kind) in zip(spent,inputs,strict=True)):
            spent = None
        require(spent is not None, 'refusal unavailable predecessor coins')
        if 'resolution' in attempt:
            exact(attempt['resolution']['rows'][i]['spent'], spent, 'refusal typed predecessor coins')
        messages = []
        if dispatch:
            if txs[i]['version'] == 7:
                result = signing.expected(projection.coins._digest_request(q,sources[i],'all',spent))
                require(result['status'] == 'ok', 'refusal source signing')
                kinds = {'spendSignature':'spend','actionSignature':'action','binding':'binding'}
                typ = POOLS.index(pool) + 2
                by_site = {(s['type'],s['kind'],s['index']):s['digest'] for s in result['signatures']}
                messages = [dict(role=role,index=n,
                                 message=by_site[typ,kinds[role],None if role == 'binding' else n])
                            for role,n in dispatch]
            else:
                plan = bundles.legacy_plan(bytes.fromhex(decoded[i]['rawHex']),txs[i]['version'],pool.lower(),spent)
                binding = next(c['args']['message'] for c in plan['calls'] if c['role'] == 'binding')
                messages = [dict(role='shared',index=0,message=binding)]
        body = receipts[len(dispatch):]
        for msg, e in zip(messages,receipts[:len(dispatch)]):
            exact(e,dict(msg,request=row['requestId'],occurrence=i,txid=txs[i]['txid'],pool=pool,
                         context='',event='dispatch'),'wrong pool dispatch')
        if not body:
            continue
        digest = body[0]['context']
        expected_digest = messages[-1]['message'] if dispatch else context(txs[i],pool,spent)
        exact(digest,expected_digest,'refusal cache binding')
        base = dict(request=row['requestId'],occurrence=i,txid=txs[i]['txid'],pool=pool,index=index,context=digest)
        actions = []
        for event in body:
            payload = {k:v for k,v in event.items() if k not in base}
            exact(event,dict(base,**payload),'foreign refusal context')
            fields = {'cache':{'result'},'legacy':{'message'},'checker':set(),
                      'bonsai':{'key','message','signature','signing','accepted'}}
            require(set(payload)==fields[payload['event']]|{'event'}, 'surplus refusal receipt')
            actions.append(payload)
        expected_callbacks, outcome = (script_callback(q,sources[i],txs[i]['version'],details[i],spent,pool,index)
                                       if pool in SCRIPT else ([], None))
        if actions == [cache('hit')]:
            # Only a complete, source-bound successful insertion grants a hit.
            check_site(row,key,(digest,expected_callbacks,messages),prior,receipts)
            continue
        require(actions[0] == cache('miss'), 'missing cache miss')
        tail = [a for a in actions[1:] if a['event']=='cache']
        require(tail in ([],[cache('failed')],[cache('verified'),cache('inserted')]), 'invalid refusal cache sequence')
        callback = actions[1:len(actions)-len(tail)]
        types = [e['event'] for e in callback]
        require(types in ([[],['checker'],['checker','bonsai']] if pool=='Pq' else [[],['legacy']] if pool=='Legacy' else [[]]),
                'surplus refusal callback')
        if pool in SCRIPT:
            exact(callback, expected_callbacks if tail else expected_callbacks[:len(callback)],
                  'refusal callback binding')
            if tail:
                exact(tail,[cache('verified'),cache('inserted')] if outcome == 'ok' else [cache('failed')],
                      'refusal script verdict')
            if 'resolution' in attempt:
                for site in attempt['transparent'][pool.lower()]:
                    if (site['occurrence'],site['index']) == (i,index) and tail:
                        exact(callback,callbacks(pool,site),'refusal callback binding')
                        exact(tail,[cache('failed')] if site['outcome']!='ok' else [cache('verified'),cache('inserted')],
                              'refusal script verdict')
    return groups


def target(case, groups):
    targets = {'h602-bad-pq-signature':(1,'Pq',0),
               'h603-notes-bad':(1,'Orchard',0),
               'h603-small-bad':(1,'Orchard',0),
               'h603-chain-bad':(5,'Pq',1),
               'h601-bad-legacy-auth':(1,'Legacy',0),
               'live-h602-bad-binding':(0,'Ironwood',0),
               'h603-bad-old-binding':(1,'Orchard',0),
               'h603-bad-orchard':(1,'Orchard',0),
               'h603-bad-sapling':(1,'Sapling',0),
               # This compound rejection stops at verification, not the later anchor check.
               'h601-foreign-anchor':(3,'Ironwood',0)}
    if case in targets:
        site = groups.get(targets[case], [])
        require(site and site[-1].get('result') == 'failed', 'missing required failed refusal site')
