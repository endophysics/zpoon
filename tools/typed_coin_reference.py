"""Independent, conditional typed-coin and accounting reference over original bytes."""
from copy import deepcopy
import json

import fees_reference as fees
import v5_cases
import v6_reference
import v7_digest_reference as digest
import v7_shielded_reference as shielded
import v7_transparent_reference as transparent
import zip244_reference
import zip229_reference

MAX = fees.MAX_MONEY


def _point(c):
    return c['hash'], int(c['index'])


def _eligible(c):
    return c['kind'] == 'pq' or (len(c['script']) // 2 <= 10000 and not c['script'].startswith('6a'))


def _transport(q):
    fees._object(q, {'id', 'context', 'balances', 'reserve', 'funding', 'epoch', 'job', 'budget', 'entries', 'transactions'})
    if not isinstance(q['id'], str):
        raise fees.Invalid('transport')
    fees._cut(q['context'])
    fees._number(q['reserve'], signed=True)
    for x in fees._array(q['balances'], 7): fees._number(x, signed=True)
    funding = q['funding']
    if funding is not None:
        fees._object(funding, {'cut', 'subsidy', 'deposits', 'mechanisms'})
        if not isinstance(funding['mechanisms'], str): raise fees.Invalid('transport')
        if funding['mechanisms'] == 'fees-and-fields-only':
            fees._cut(funding['cut']); fees._number(funding['subsidy'], signed=True)
            for pair in fees._array(funding['deposits']):
                k, v = fees._array(pair, 2); fees._number(k); fees._number(v, signed=True)
    for k in ('epoch', 'job', 'budget'): fees._number(q[k])
    for entry in fees._array(q['entries']):
        fees._object(entry, {'key', 'coin'})
        fees._object(entry['key'], {'hash', 'index'})
        fees._hex(entry['key']['hash'], identifier=True); fees._number(entry['key']['index'], bits=32)
        c = entry['coin']
        if not isinstance(c, dict) or c.get('kind') not in ('legacy', 'pq'): raise fees.Invalid('transport')
        common = {'hash','index','kind','value','created','coinbase','version','creator'}
        fees._object(c, common | ({'script'} if c['kind'] == 'legacy' else {'format','scheme','commitment'}))
        fees._hex(c['hash'], identifier=True); fees._number(c['index'], bits=32)
        fees._number(c['value'], signed=True); fees._number(c['created']); fees._number(c['version'], signed=True)
        if type(c['coinbase']) is not bool: raise fees.Invalid('transport')
        if c['creator'] is not None: fees._number(c['creator'])
        if c['kind'] == 'legacy': fees._hex(c['script'])
        else:
            fees._number(c['format'], bits=8); fees._number(c['scheme'], bits=8)
            fees._hex(c['commitment'], identifier=True)
    for t in fees._array(q['transactions']):
        fees._object(t, {'ordinal','source','selection'}); fees._number(t['ordinal']); fees._source(t['source'])
        s = t['selection']
        if s is not None:
            if not isinstance(s, dict) or set(s) not in ({'type','variant','kind','index'}, {'type','variant','kind','index','signature'}): raise fees.Invalid('transport')
            if s['kind'] not in ('legacy','pq','spend','action','binding'): raise fees.Invalid('transport')
            if any(type(s[k]) is not int or s[k] < 0 for k in ('type','variant')): raise fees.Invalid('transport')
            if s['index'] is not None and (type(s['index']) is not int or s['index'] < 0): raise fees.Invalid('transport')
            if 'signature' in s: fees._hex(s['signature'])


def _digest_request(q, tx, op, spent=()):
    source = tx['source']; s = tx['selection']; ordinal = int(tx['ordinal'])
    coins = {'occurrence': ordinal, 'legacy': [], 'pq': []}
    for c in spent:
        x = {'hash':c['hash'], 'index':int(c['index']), 'value':int(c['value'])}
        if c['kind'] == 'legacy': x['script'] = c['script']
        else: x.update(format=int(c['format']), scheme=int(c['scheme']), commitment=c['commitment'])
        coins[c['kind']].append(x)
    return {'id':q['id'], 'op':op, 'route':'concrete', 'fault':None,
            'job':int(q['job']), 'occurrence':ordinal, 'source':source['bytes'],
            'start':int(source['start']), 'limit':int(source['limit']), 'branch':int(q['epoch']),
            'budget':int(q['budget']), 'coins':coins, 'site':None if s is None else {k:s[k] for k in ('type','variant','kind','index')},
            'signature':None if s is None else s.get('signature')}


def _frame(q, tx):
    source = tx['source']; raw = bytes.fromhex(source['bytes']); start = int(source['start']); end = int(source['limit'])
    version = int.from_bytes(raw[start:start+4], 'little') & 0x7fffffff
    if version in (5, 6):
        if end-start > int(q['budget']): raise fees.Invalid('budget')
        try:
            parsed = (v5_cases.parse_v5 if version == 5 else v6_reference.parse_v6)(raw,start,end)
            lib = zip244_reference if version == 5 else zip229_reference
            obj = lib.parse(raw,start,end)
            if parsed['stop'] != end: raise ValueError()
            txid = lib.txid_tree(obj)['digest']
        except (ValueError, v6_reference.ReferenceError): raise fees.Invalid('framing')
        if tx['selection'] is not None: raise fees.Invalid('selection')
        if int.from_bytes(raw[start+8:start+12], 'little') != int(q['epoch']): raise fees.Invalid('branch')
        ins = parsed['transparent']['inputs']; outs = parsed['transparent']['outputs']
        cb = len(ins) == 1 and ins[0]['previousHash']['wireHex'] == '00'*32 and ins[0]['previousIndex']['value'] == 0xffffffff
        inputs = [] if cb else [(i['previousHash']['wireHex'], i['previousIndex']['value'], 'legacy') for i in ins]
        outputs = [{'kind':'legacy','value':str(o['value']['value']), 'script':o['scriptPubKey']['wireHex']} for o in outs]
        return version, txid, cb, inputs, outputs, parsed
    roots = digest.expected(_digest_request(q, tx, 'roots'))
    if roots['status'] != 'ok':
        raise fees.Invalid({'envelope':'framing'}.get(roots['error'], roots['error']))
    budget = {k:q['budget'] for k in ('perMap','entries','payload','totalPayload','items')}
    tr = transparent.observe({**source, 'budget':budget})['transparent']
    tr = tr if tr['status'] == 'projected' else None
    inputs = [] if tr is None else [(x['hash'][2],int(x['prevoutIndex'][0]),kind) for kind, key in (('legacy','inputs'),('pq','pqInputs')) for x in tr[key]]
    outputs = []
    if tr:
        for x in tr['outputs']:
            c = {'kind':x['kind'], 'value':x['value'][0]}
            if x['kind'] == 'legacy': c['script'] = x['scriptPubKey'][2]
            else: c.update(format=x['format'][0], scheme=x['scheme'][0], commitment=x['commitment'][2])
            outputs.append(c)
    outer = transparent.outer.observe({**source,'op':'exact','queries':[], 'budget':budget})
    cb = any(x[0] == '1' for x in outer['value']['effects'])
    return 7, roots['txid'], cb, inputs, outputs, tr


def _valid(c):
    return 0 <= int(c['value']) <= MAX and (c['kind'] == 'legacy' or (c['format'] == '0' and c['scheme'] == '1'))


def _origin_supported(c, activation):
    # The pinned research profile activates Overwinter at height 2. Unflagged
    # Sprout versions greater than 2 use the effective V2 layout, so their raw
    # numeric version is not a modern format discriminator.
    if c['version'] != '7':
        return True
    return (int(c['created']) >= activation or
            (c['kind'] == 'legacy' and int(c['created']) < 2))


def expected(q):
    try: _transport(q)
    except (fees.Invalid, KeyError, TypeError, ValueError): return {'error':'transport'}
    parent = {'context':deepcopy(q['context']), 'balances':deepcopy(q['balances']), 'reserve':q['reserve'], 'entries':deepcopy(q['entries'])}
    def fail(e): return {'id':q['id'], 'parent':parent, 'error':e}
    co = q['context']; h = int(co['height']); activation = co['activation']; funding = q['funding']
    if len(q['transactions']) > 256 or len(q['entries']) > 4096 or int(q['budget']) > 2000000 or sum(max(0,int(t['source']['limit'])-int(t['source']['start'])) for t in q['transactions']) > 262144: return fail('limit')
    if not 0 <= int(co['maxSubsidy']) <= MAX or (activation is not None and not 480 < int(activation) <= 0xffffffff): return fail('invalidDeployment')
    if int(co['parent']) + 1 != h or h >= 1 << 32: return fail('unresolvedCandidate')
    if activation is None or h < int(activation): return fail('inactive')
    if co['profile'] != 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e' or co['revision'] != transparent.outer.SOURCE or funding is None or funding['cut'] != co or funding['mechanisms'] != 'fees-and-fields-only': return fail('context')
    if not 0 < int(q['epoch']) < 1 << 32: return fail('branch')
    table = {}; retained = set()
    for entry in q['entries']:
        c = entry['coin']; key = _point(entry['key'])
        if (key != _point(c) or key == ('00'*32, 0xffffffff) or key in table or not 0 < int(c['version']) < 1 << 31 or int(c['created']) >= h or c['creator'] is not None or not _valid(c) or not _eligible(c) or (c['kind'] == 'pq' and c['version'] != '7') or not _origin_supported(c, int(activation))): return fail('parent')
        table[key] = deepcopy(c); retained.add(key[0])
    if not q['transactions']: return fail('shape')
    frames = []; seen = set()
    for n, tx in enumerate(q['transactions']):
        if tx['ordinal'] != str(n): return fail('ordinal')
        try: version, txid, cb, inputs, outputs, parsed = _frame(q, tx)
        except fees.Invalid as e: return fail(str(e))
        if txid in seen: return fail('duplicate')
        if txid in retained: return fail('overwrite')
        seen.add(txid)
        if cb != (n == 0) or (cb and inputs): return fail('shape')
        if any(not _valid(c) for c in outputs): return fail('output')
        spent = []
        for hash_, index, kind in inputs:
            if (hash_,index) == ('00'*32,0xffffffff): return fail('null')
            c = table.get((hash_,index))
            if c is None: return fail('missing')
            if c['kind'] != kind: return fail('kind')
            if c['coinbase'] and int(c['created']) + 100 > h: return fail('immature')
            spent.append(table.pop((hash_,index)))
        if version == 7 and outputs and any(c['coinbase'] for c in spent): return fail('coinbaseSpend')
        created = []
        for i, out in enumerate(outputs):
            c = {'hash':txid, 'index':str(i), **out, 'created':str(h), 'coinbase':cb, 'version':str(version), 'creator':str(n)}
            if _eligible(c): table[_point(c)] = c; created.append(c)
        frames.append((tx,version,txid,cb,inputs,outputs,parsed,spent,created))
    signatures = []
    for tx,version,txid,cb,inputs,outputs,parsed,spent,created in frames:
        if version != 7: signatures.append(None); continue
        s = tx['selection']; op = 'all' if s is None else ('demand' if 'signature' in s else 'one')
        sign = digest.expected(_digest_request(q, tx, op, spent))
        if sign['status'] != 'ok': return fail(sign['error'])
        signatures.append(sign)
    try: economic = _economics(q, frames)
    except fees.Invalid as e: return fail(str(e))
    rows = economic.pop('rows')
    for row, frame, sign in zip(rows, frames, signatures):
        tx,version,txid,cb,inputs,outputs,parsed,spent,created = frame
        row.update(txid=txid, spent=spent, created=created, signing=sign)
    result = {'id':q['id'],'parent':parent,'scope':'conditional-coins', 'inventory':sorted(table.values(),key=lambda c:(int.from_bytes(bytes.fromhex(c['hash']),'little'),int(c['index']))), 'rows':rows, **economic}
    if len(json.dumps(result,ensure_ascii=False,separators=(',',':')).encode('utf-8')) > 16*1024*1024:
        return fail('limit')
    return result


def _economics(q, frames):
    rows = []; values = []
    for tx,version,txid,cb,inputs,outputs,parsed,spent,created in frames:
        release = sum(int(c['value']) for c in spent); deposit = sum(int(c['value']) for c in outputs)
        if version != 7:
            if cb and fees._coinbase_spends(parsed, version): raise fees.Invalid('previous')
            balances = [0 if parsed[k]['valueBalance'] is None else int(parsed[k]['valueBalance']['value']) for k in ('sapling','orchard')]
            balances.append(0 if version == 5 or parsed['ironwood']['valueBalance'] is None else int(parsed['ironwood']['valueBalance']['value']))
            flows = [[release,deposit],[0,0]] + [[max(b,0),max(-b,0)] for b in balances]
            gi = sum(x[0] for x in flows); go = sum(x[1] for x in flows); fee = 0 if cb else gi-go
            if any(not 0 <= x <= MAX for x in (release,deposit,gi,go,fee)): raise fees.Invalid('legacyAmounts')
            if balances[0] < 0 or cb and parsed['sapling']['outputCount']['value']: raise fees.Invalid('zip219')
            value = {'fee':fee,'removal':0,'legacy':True}
            row = {'ordinal':tx['ordinal'],'version':str(version),'coinbase':cb,'fee':str(fee),'voluntary':'0','deltas':None,'economics':None}
        else:
            observed = fees.observe({'mode':'declared','source':tx['source']})
            if 'error' in observed: raise fees.Invalid(observed['error'])
            value = fees.declared(tx['source']); size = int(tx['source']['limit'])-int(tx['source']['start'])
            budget = {k:str(size) for k in ('perMap','entries','payload','totalPayload','items')}
            p = shielded.observe({**tx['source'],'budget':budget})
            if 'error' in p: raise fees.Invalid('shielded')
            pools = p['pools']; sap = pools[0]
            if any(int(x.get('balance','0')) != value['deltas'].get(int(x['type']),0) for x in pools): raise fees.Invalid('shielded')
            if sap['status'] == 'projected' and (int(sap['balance']) < 0 or cb and sap['outputs']): raise fees.Invalid('zip219')
            if any(abs(int(x.get('balance','0'))) > MAX for x in pools) or int(pools[1].get('balance','0')) < 0: raise fees.Invalid('bundleRange')
            if any(x['status'] == 'projected' and not (x['enableSpends'] or x['enableOutputs']) for x in pools[1:]) or (int(sap.get('balance','0')) > 0 and not sap.get('spends')) or (int(sap.get('balance','0')) < 0 and not sap.get('outputs')) or any((int(x.get('balance','0')) > 0 and not x.get('enableSpends',False)) or (int(x.get('balance','0')) < 0 and not x.get('enableOutputs',False)) for x in pools[1:]) or (cb and (sap.get('spends') or any(x.get('enableSpends',False) for x in pools[1:]))) or not (cb or inputs or sap.get('spends') or any(x.get('enableSpends',False) for x in pools[1:])) or not (outputs or sap.get('outputs') or any(x.get('enableOutputs',False) for x in pools[1:]) or value['removal']): raise fees.Invalid('direction')
            if value['deltas'].get(0,0) != release-deposit: raise fees.Invalid('delta')
            balances = [int(x.get('balance','0')) for x in pools]
            flows = [[release,deposit],[0,0]] + [[max(b,0),max(-b,0)] for b in balances]
            gi = sum(x[0] for x in flows); go = sum(x[1] for x in flows)
            economics = None
            if cb:
                try: fields = fees.coinbase(value['effects'][1])
                except fees.Invalid: raise fees.Invalid('coinbasePayload')
                span = value['maps'][1]['records'][list(value['effects']).index(1)]['payloadSpan']
                economics = {'height':str(fields['height']),'subsidy':str(fields['subsidy']),'deposits':[[str(k),str(v)] for k,v in fields['deposits']],'span':span}
            row = {'ordinal':tx['ordinal'],'version':'7','coinbase':cb,'fee':str(value['fee']),'voluntary':str(value['removal']),'deltas':observed['deltas'],'economics':economics}
        if gi > MAX or go > MAX: raise fees.Invalid('gross')
        row.update(flows=[[str(a),str(b)] for a,b in flows],grossIn=str(gi),grossOut=str(go)); rows.append(row); values.append(value)
    co=q['context']; h=int(co['height']); parent=int(q['reserve']); funding=q['funding']
    gross=sum(v['fee'] for v in values); voluntary=sum(v['removal'] for v in values)
    halves=(1458+h-480)//864; scheduled=0 if halves>=64 else (int(co['maxSubsidy'])//2//3)//(1<<halves)
    additional=0 if h<600 else (parent*(6931680000//864)+9999999999)//10000000000
    try: account=fees._reserve(gross,voluntary,parent,additional,scheduled)
    except fees.Invalid: raise fees.Invalid('reserve')
    if funding['subsidy'] != str(account['subsidy']): raise fees.Invalid('funding')
    e=rows[0]['economics']
    if values[0].get('legacy'):
        if funding['deposits'] or int(rows[0]['grossOut'])-int(rows[0]['grossIn']) != account['subsidy']+account['miner']: raise fees.Invalid('legacyClaim')
    else:
        if e['height'] != co['height'] or e['subsidy'] != funding['subsidy'] or e['deposits'] != funding['deposits']: raise fees.Invalid('funding')
        if values[0]['feeDelta'] != gross: raise fees.Invalid('collection')
        if values[0]['deltas'].get(1,0) != account['subsidy']-sum(int(x[1]) for x in e['deposits'])-account['mandatory']: raise fees.Invalid('coinbaseDelta')
    if account['subsidy']+account['miner'] > MAX: raise fees.Invalid('claimRange')
    balances=list(map(int,q['balances'])); initial=balances[:]
    if any(not 0<=x<=MAX for x in balances) or sum(balances)>MAX: raise fees.Invalid('pools')
    prefix=[0]*5
    for row in rows:
        for i,(a,b) in enumerate(row['flows']):
            prefix[i]+=int(a)-int(b)
            if abs(prefix[i])>MAX: raise fees.Invalid('pools')
        row['after']=[str(initial[i]-v) for i,v in enumerate(prefix)]
    balances[:5]=[initial[i]-v for i,v in enumerate(prefix)]
    for k,v in funding['deposits']: balances[5+int(k)]+=int(v)
    if any(not 0<=x<=MAX for x in balances) or sum(balances)>MAX: raise fees.Invalid('pools')
    return {'rows':rows,'grossFees':str(gross),'voluntary':str(voluntary),'coinbaseVoluntary':str(values[0]['removal']),'mandatory':str(account['mandatory']),'miner':str(account['miner']),'scheduled':str(scheduled),'additional':str(additional),'subsidy':str(account['subsidy']),'deposits':str(sum(int(x[1]) for x in funding['deposits'])),'afterPayout':str(parent-additional),'afterFees':str(parent-additional+account['mandatory']),'childReserve':str(account['reserve']),'physicalDelta':str(sum(balances[:5])-sum(initial[:5])),'issuedDelta':str(sum(balances)-sum(initial)),'reserveDelta':str(account['reserve']-parent),'balances':list(map(str,balances))}
