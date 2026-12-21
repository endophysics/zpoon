"""Reconsume the acceptance controller's original observations, not a local publisher.

Freshly check both economics routes on the exact accepted raw buffers and
retained inventories. The acceptance campaign remains the execution authority
for scripts, headers, trees, controller publication, and historical provenance.
"""
import argparse
import hashlib
from pathlib import Path

import nu8_economics_cases as cases
from nu8_economics_qualification import OUT, PRODUCTION, identities, load, probe, save
from review_transport import require


# Independent small-corpus oracle (gross fees, removals, new Ironwood value).
# H601 has a V6 coinbase and V5/V7 spends; H602 spends its PQ output and issues two notes.
FLOWS = {600:(0,0,0), 601:(22,3,3), 602:(13,2,5)}
COORDINATES = ('transparent','sprout','sapling','orchard','ironwood','deferred')


def wire(display):
    return bytes.fromhex(display)[::-1].hex()


def entry(x):
    p = x['payload']
    require(x['creator'] is None, 'in-block coin in parent')
    c = dict(hash=wire(x['hash']),index=str(x['index']),kind=p['kind'],value=str(p['value']),
             created=str(x['created']),coinbase=x['coinbase'],version=str(x['version']),creator=None)
    if p['kind'] == 'legacy':
        c['script'] = p['scriptPubKey']
    else:
        require(p['kind'] == 'pq','unknown coin')
        c.update(format=str(p['format']),scheme=str(p['scheme']),commitment=wire(p['commitment']))
    return cases.coin._entry(c)


def ledger(observed):
    h = observed['historical']
    s = h['snapshot'][0]['state']
    require(observed['decision'] == 'decision:nu8-conformance-2026-12-21' and
            observed['nu8Activation'] == 600 and observed['stop'] == 640 and
            h['nsmRaw'] == s['nsmValueBalance'], 'foreign decision, deployment or reserve')
    return s, [s[k+'ValueBalance'] for k in COORDINATES] + [observed['fdldf']], h['nsmRaw']


def check_edge(name, before, request, result, profile):
    s, balances, reserve = ledger(before)
    t, installed, child = ledger(result['observed'])
    block, = request['blocks']
    raw = bytes.fromhex(block['sourceHex'])
    height = s['height']+1
    require(result['status'] == 'ok' and result['progress'] == 1 and t['height'] == height and
            request['generation']+1 == result['generation'] and request['session'] == result['session'],
            name+': installation or ownership mismatch')
    require(t['profileSha256'] == s['profileSha256'] == cases.PROFILES[profile], name+': profile')
    q = cases.original('joined-'+name, result['generation'], height, profile, reserve, balances,
                       list(map(entry,before['entries'])), raw, wire(s['tip']), s['history']['root'])
    parsed = cases.block_ref.expected({k:q[k] for k in ('id','job','sourceHex','start','limit','budget','countBudget')}
                                      | {'framingOnly':True})
    header = bytes.fromhex(parsed['headerRawHex'])
    require(header[4:36].hex() == q['parentTip'] and
            hashlib.sha256(hashlib.sha256(header).digest()).digest()[::-1].hex() == t['tip'],
            name+': parent or installed tip mismatch')
    formats = [occ['format'] for occ in parsed['occurrences']]
    require(formats[0] == ('v7' if profile == 'funded' or height == 602 else 'v6'),name+': coinbase format')
    fees, removal, ironwood = FLOWS[height]
    mandatory = fees*6//10
    scheduled, extra, deferred, future = cases._schedule(height, reserve, profile)
    expected = balances.copy()
    expected[0] += scheduled + extra - mandatory - removal - ironwood - deferred - future
    expected[4] += ironwood
    expected[5] += deferred
    expected[6] += future
    after = reserve - extra + mandatory + removal
    require((installed,child) == (expected,after) and sum(installed)+child-sum(balances)-reserve == scheduled,
            name+': economic installation differs from independent expectation')
    observation = dict(status='ok',scheduled=scheduled,additional=extra,deferred=deferred,fdldf=future,
                       balances=expected,reserve=after,fees=fees,mandatory=mandatory,voluntary=removal,
                       recovered=[5,0] if height == 602 else [])
    return q,observation,formats


def run(directory, funded):
    out = OUT/'joined'
    def retain(name, *, supplied=False):
        p = (funded if supplied else directory)/name
        data = load(p)
        target = out/('funded' if supplied else 'accepted')/name
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(p.read_bytes())
        return data
    identity = retain('identity.json')
    require('nu8_acceptance' in identity['inputs'], 'missing controller identity')
    initial = retain('h599.json')
    require(initial['status']=='initialized' and initial['height']==599 and not initial['observed']['fdldf'],
            'wrong activation cut')
    states = {599:initial['observed']}
    executions, checks = [], []
    def add(q,expected,mode='observed'):
        ident = q['id']
        executions.append((ident,'joined',dict(id=ident,request=q,mode=mode,reply=None),expected))
    for name,height in (('h600',600),('h601',601),('h602',602),('h600-competing',600)):
        req = retain(name+'.request.json')
        resp = retain(name+'.json')
        q,expected,formats = check_edge(name,states[height-1],req,resp,'expired')
        if name == 'h600-competing':
            require(req['detach']==[2,1,0] and resp['observed'] != states[600], 'not a competing rollback')
        else:
            states[height] = resp['observed']
        add(q,expected)
        checks.append(dict(id=name,formats=formats,source=hashlib.sha256(bytes.fromhex(q['sourceHex'])).hexdigest()))
    h602 = executions[2][2]['request']
    add(dict(h602,id='joined-changed-reserve',reserve=0),dict(status='rejected',reason='funding'))
    add(dict(h602,id='joined-changed-schedule',profile='funded'),dict(status='rejected',reason='funding'))
    add(dict(h602,id='joined-changed-revision'),dict(status='provider',reason='recovery association'),'revision')
    missing = [x for x in h602['entries'] if x['coin']['kind'] != 'pq']
    require(len(missing)+1 == len(h602['entries']), 'expected exactly one PQ coin')
    add(dict(h602,id='joined-changed-resolution',entries=missing),dict(status='rejected',reason='missing'))
    # Full observation equality, not just unchanged issued value or a tip hash.
    for name,height in [('origin',600),('healthy601',601),('healthy602',602)]:
        req = retain(name+'.request.json')
        resp = retain(name+'.json')
        require(resp['status']=='ok' and resp['observed'] == states[height] and
                req['blocks'] == load(directory/f'h{height}.request.json')['blocks'],name+': replay drift')
        checks.append(dict(id=name,restored=height))
    for name,height,reason in [('h601-bad-legacy-auth',600,'legacyScript'),('h601-foreign-anchor',600,'anchor'),
                               ('h602-wrong-subsidy',601,'funding'),('h602-wrong-deposit',601,'funding'),
                               ('h602-reused-input',601,'missing'),('h602-reused-nullifier',601,'duplicate')]:
        req = retain(name+'.request.json')
        resp = retain(name+'.json')
        require(resp['status']=='rejected' and reason in resp['reason'] and resp['progress']==0 and
                resp['observed']==states[height] and resp['generation']==req['generation']+1 and
                req['blocks'] != load(directory/f'h{height+1}.request.json')['blocks'],name+': partial publication')
        checks.append(dict(id=name,unchanged=height,reason=resp['reason']))
    supplied = {key:retain(key+'.json',supplied=True) for key in
                ('identity','funded-h599','funded-h600','changed-revision','funded-rollback')}
    requests = {k:retain(k+'.request.json',supplied=True)
                for k in ('funded-h600','changed-revision','funded-rollback')}
    start = supplied['funded-h599']
    credit = supplied['funded-h600']
    rejected = supplied['changed-revision']
    rollback = supplied['funded-rollback']
    require(start['basis']=='supplied-funded' and start['status']=='initialized' and
            start['observed']['fdldf']==0 and 'inputs' in supplied['identity'], 'unmarked supplied boundary')
    q,expected,formats = check_edge('funded-h600',start['observed'],requests['funded-h600'],credit,'funded')
    require(expected['deferred']>0 and expected['fdldf']>0, 'missing nonzero lockbox discriminator')
    add(q,expected)
    require(requests['changed-revision']['detach']==[0] and
            requests['changed-revision']['blocks']==requests['funded-h600']['blocks'] and
            rejected['status']=='provider' and rejected['reason']=='recovery association' and
            rejected['observed']==credit['observed'] and rejected['progress']==0, 'accepted foreign revision')
    require(requests['funded-rollback']['detach']==[0] and requests['funded-rollback']['blocks']==[] and
            rollback['status']=='ok' and rollback['observed']==start['observed'], 'funded rollback drift')
    results = probe(executions,PRODUCTION)
    for (ident,_,payload,expected),result in zip(executions,results,strict=True):
        require(result['id']==ident and result['pure']==result['staged']==expected,
                f"{ident}: {result['pure']} / {result['staged']} expected {expected}")
        save(out/(ident+'.json'),dict(input=payload,observation=result,expectation=expected))
    save(out/'checks.json',dict(accepted=checks,supplied=list(requests),economic=[r['id'] for r in results],
         scope='Reconsumed original acceptance controller publications. Fresh economic execution on the same buffers and parents. No new historical or authorization execution.',
         nativeIdentities=identities()))
    print(f'{len(checks)} original and {len(requests)} supplied-state controller transitions; {len(results)} fresh economic comparisons')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('accepted',type=Path)
    parser.add_argument('funded',type=Path)
    args = parser.parse_args()
    run(args.accepted,args.funded)
