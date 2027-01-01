#!/usr/bin/env python3
"""Probe current inventory precedence with the already-qualified Ironwood spend."""
import argparse
import json
from pathlib import Path
import sys

from nu8_parallel_batch_publication import check_attempt_identity, check_failure
from nu8_reports import iter_wire
from nu8_v7_lifecycle import NAMES, PROFILE, digest, lines, read_json, require, reverse
from nu8_v7_spend_issue import ROOT
from report_transport import cause_schema, identical

NAMES_NEGATIVE = ('same-transaction', 'later-transaction', 'subsequent-block')


def issue(a):
    import nu8_live_suffix as live
    import nu8_acceptance_projection as projection
    import nu8_suffix as suffix
    import v7_transparent_cases as transparent
    from nu8_protocol_sinsemilla import wire
    from nu8_suffix_negatives import mutate_map
    sys.path.insert(0, str(ROOT/'tools/redpallas'))
    import nu8_inputs as cases

    original = read_json(a.positive/'suffix.json')
    issued = read_json(a.positive/'issued.json')
    accepted = lines(a.positive/'stdout.jsonl')
    parent = next(r['detail']['historical']['snapshot'][0]['state'] for r in accepted if r['detail'] and r['detail']['historical']['snapshot'][0]['state']['tip'] == issued['creator'])
    installed = accepted[-1]['state']['historical']['snapshot'][0]['state']
    bundle = lines(a.positive/'signing.jsonl')[-1]['response']
    def spend(b):
        raw = transparent.envelope(extra_effects=[('4','0',b['effect'])], extra_auths=[('4','0',b['auth'])],
                                   extra_deltas=[('4','0','3'),('5','0','-3')])
        return raw[:8] + live.BRANCH.to_bytes(4, 'little') + raw[12:]
    valid = spend(bundle)
    selected = issued['fixture']['spendAction']
    def duplicate(data):
        start = 1 + selected*820 + 32
        other = 1 + (1-selected)*820 + 32
        require(data[start:start+32].hex() == issued['fixture']['nullifier'], 'wrong retained nullifier')
        return data[:other]+data[start:start+32]+data[other+32:]
    intra = mutate_map(valid,'effects',4,duplicate)
    # Change only the preceding key. The only possible duplicate at the
    # inventory gate must then be the genuine funded Action at index 1.
    require(selected == 1, 'positive fixture no longer selects the second Action')
    separation = bytes.fromhex(digest(b'Ironwood inventory control, fresh Action 0')[:62]+'00')
    second = mutate_map(valid,'effects',4,lambda body: body[:33]+separation+body[65:])
    require(second != valid, 'separating key did not change')
    source = bytes.fromhex(original[NAMES[-1]]['sourceHex'])
    require(valid in source, 'unqualified transaction bytes')
    a.out.mkdir()
    observed=accepted[-1]['state']['historical']
    window=[(header['time'],header['nBits']) for header in projection._page_contents(observed['snapshot'])['headers']]
    limit=int(observed['profile']['consensus']['pow']['powLimit'],16)
    next_bits=live.retarget(window,limit)
    frames={}
    for name, state, h, spends in zip(NAMES_NEGATIVE,(parent,parent,installed),(604,604,605),((intra,),(valid,second),(second,)),strict=True):
        t = int.from_bytes(source[100:104],'little')+75*(h-604)
        bits=next_bits.to_bytes(4,'little') if h==605 else source[104:108]
        header = source[:4] + bytes.fromhex(reverse(state['tip'])) + source[36:100] + t.to_bytes(4,'little') + bits + bytes(32) + source[140:1487]
        cb = live.coinbase(live.rewards(h,state['nsmValueBalance'],len(spends)*3),h)
        cut=dict(profile=PROFILE, revision=live.wire.SOURCE, activation='600', maxSubsidy='1250000000',
                 parentId=reverse(state['tip']), parent=str(h-1), height=str(h))
        template, _ = suffix.block_candidate(header,[cb,*spends],state['history']['root'],live.BRANCH,cut)
        raw=cases.mine(name,template,a.out,a.miner,2)
        frames[name]=dict(sourceHex=raw.hex(),receivedAt=t+1)
    (a.out/'suffix.json').write_bytes(wire(original | frames))
    (a.out/'scope.json').write_bytes(wire(dict(anchor=issued['anchor'], key=issued['fixture']['nullifier'],
        selected=selected, positive=issued['sourceSha256'], negatives={n:digest(bytes.fromhex(f['sourceHex'])) for n,f in frames.items()})))


def execute(a):
    from nu8_acceptance_projection import LIVE_PROFILE
    from nu8_protocol_sinsemilla import Session, ROLE_LAYOUT, program, file_info, wire
    frames=read_json(a.out/'suffix.json')
    init,advance=a.prefix/'initialize.jsonl',a.prefix/'advance.jsonl'
    flags=['--parallel','4','--local-sinsemilla','--local-bonsai']
    providers={k:a.providers/f'target-{slot}'/'release'/exe for k,(slot,exe) in ROLE_LAYOUT.items()}
    rid=dict(worker=program(a.worker), programs={k:program(p) for k,p in providers.items()},
             genesis=file_info(init),advance=file_info(advance),profile=file_info(LIVE_PROFILE),options=flags)
    (a.out/'execution.json').write_bytes(wire(rid))
    cmd=[str(a.worker),str(a.out/'observer.jsonl'),'604',*flags,str(LIVE_PROFILE),str(init),str(advance),
         *(str(providers[k]) for k in ('sha','blake','native','pq')),rid['programs']['pq']['sha256'],
         digest((ROOT/'crates/bonsai-native/Cargo.lock').read_bytes()),str(providers['shielded']),'599']
    checked={}
    with Session(cmd,cwd=ROOT,timeout=400,step_timeout=400,stdout_path=a.out/'stdout.jsonl',stderr_path=a.out/'stderr') as child, (a.out/'requests.jsonl').open('xb') as tape:
        row=child.receive()
        require(row['height']==599 and row['rank']==0 and row['phase']=='historical','wrong selector checkpoint')
        def send(op,**fields):
            nonlocal row
            raw=wire(dict(op=op,owner=row['owner'],observe=False,**fields) if 'observe' not in fields
                     else dict(op=op,owner=row['owner'],**fields))
            tape.write(raw)
            row=child.exchange(raw)
            return row
        def check(name,parent):
            frame=frames[name]
            r=send('receive',parent=parent,notice=frame)
            require(r['status']=='pending',f'unexpected receive: {name}')
            rank=r['rank']; comparison=send('check',rank=rank,block=frame,budget=1)
            checked[name]={k:comparison[k] for k in ('causeSchema','attempts','status','disposition') if k in comparison}
            return rank, comparison
        require(send('policy',limits=dict(anchor='research',retainedFrom=599,maxUndo=None))['status']=='checked','selection policy')
        rank=0
        for name in NAMES[:-1]:
            rank,result=check(name,rank)
            require(result['status']=='checked',f'failed unchanged prerequisite: {name}')
        send('inspect',rank=rank,observe=True)
        check(NAMES_NEGATIVE[0],rank)
        check(NAMES_NEGATIVE[1],rank)
        rank,result=check(NAMES[-1],rank)
        require(result['status']=='checked','failed positive continuation')
        send('inspect',rank=rank,observe=True)
        check(NAMES_NEGATIVE[2],rank)
        child.finish()
    with (a.out/'observed.json').open('wb') as stream:
        stream.writelines(iter_wire(checked))
    read(a.out)


def check_duplicate(row, owner, fingerprint, label):
    attempts = row['attempts']
    require(row['status']=='rejected' and len(attempts)==1, label+' did not reach inventory refusal')
    attempt, = attempts
    schema = cause_schema(row, None)
    if schema:
        check_attempt_identity(attempt, fingerprint, owner[0])
        require(attempt['generation'] == owner[1] and attempt['status'] == 'rejected',
                label+' foreign or non-rejected inventory attempt')
    check_failure(attempt,
                  'Zcash.Experimental.NU8.ShieldedState.Inventory.Error.duplicate (Zcash.Experimental.NU8.ShieldedState.Pool.ironwood)',
                  'duplicate nullifier', label, schema=schema, pool='ironwood')
    require(attempt['earlySource']==fingerprint and not attempt['action'],
            label+' did not stop at nullifier freshness')


def read(out):
    scope=read_json(out/'scope.json'); frames=read_json(out/'suffix.json')
    ok=read_json(out/'observed.json')
    rows=lines(out/'stdout.jsonl'); requests=lines(out/'requests.jsonl')
    key=reverse(scope['key']); anchor=reverse(scope['anchor'])
    results={}
    positive=bytes.fromhex(frames[NAMES[-1]]['sourceHex'])
    require(scope['selected']==1 and digest(positive)==scope['positive']=='620a52d8531d242af43dcf2401d864cd584fb9fe902135dcb7c1bb21eda7821a',
            'changed positive transaction or selected Action')
    observation,=lines(out/'observer.jsonl')
    owner=observation['source']['scope']
    base,stop=map(int,owner['source'])
    start,_=map(int,owner['effect'][1])
    offset=start+33-base
    signed=positive[base:stop]
    earlier=signed[offset:offset+32]
    funded=signed[offset+820:offset+852]
    separation=bytes.fromhex(digest(b'Ironwood inventory control, fresh Action 0')[:62]+'00')
    require(funded.hex()==scope['key'] and len({earlier,funded,separation})==3 and
            observation['source']['bundle']['anchor']==scope['anchor'], 'wrong selected prerequisite')
    def replacing(before):
        return signed[:offset]+before+signed[offset+32:]
    repaired=replacing(separation)
    expected=(replacing(funded),signed+repaired,repaired)
    for name,txs,count in zip(NAMES_NEGATIVE,expected,(2,3,2),strict=True):
        source=frames[name]['sourceHex']
        original=bytes.fromhex(source)
        require(digest(original)==scope['negatives'][name] and original[1487]==count and original.endswith(txs),
                f'wrong original or duplicate identity: {name}')
        idx,= [i for i,r in enumerate(requests) if r['op']=='check' and r['block']['sourceHex']==source]
        row=rows[idx+1]
        schema = cause_schema(ok[name], cause_schema(row, None))
        actual, recorded = row['attempts'], ok[name]['attempts']
        if schema:
            # The auxiliary copy binds the same observation, not its diagnostic prose.
            actual, recorded = ([{k: v for k, v in a.items() if k != 'reason'} for a in attempts]
                                for attempts in (actual, recorded))
        require(row['status']==ok[name]['status'] and identical(actual, recorded),
                f'not actual scoped observation: {name}')
        check_duplicate(row, requests[idx]['owner'], scope['negatives'][name], name)
        results[name]=row['status']
    states=[r['detail']['historical'] for r in rows if r.get('detail') and r['detail']['historical']['snapshot'][0]['state']['height'] in (603,604)]
    old,new=states
    require(reverse(separation.hex()) not in dict(new['maps']['ironwoodNullifiers']) and
            reverse(earlier.hex()) not in dict(old['maps']['ironwoodNullifiers']) and
            anchor in dict(old['maps']['ironwoodAnchors']) and anchor in dict(new['maps']['ironwoodAnchors']) and
            key not in dict(old['maps']['ironwoodNullifiers']) and dict(new['maps']['ironwoodNullifiers']).get(key)==key,
            'anchor must remain eligible after use in current history')
    require(len(lines(out/'observer.jsonl'))==1, 'rejected candidates unexpectedly reached formal authorization')
    print(json.dumps(results,sort_keys=True))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='operation',required=True)
    for op, flags in [('run',('positive','out','prefix','providers','worker','miner')),
                      ('execute',('out','prefix','providers','worker')),('read',('out',))]:
        parser=sub.add_parser(op)
        for flag in flags:
            parser.add_argument('--'+flag,type=lambda x:Path(x).resolve(),required=True)
    a=p.parse_args()
    if a.operation=='run':
        issue(a); execute(a)
    elif a.operation=='execute':
        execute(a)
    else:
        read(a.out)


if __name__=='__main__':
    main()
