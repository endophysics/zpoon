#!/usr/bin/env python3
"""Issue one positive-old-value Ironwood spend on the original funded V7 H603 cut."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from nu8_v7_lifecycle import NAMES, PROFILE, digest, lines, read_json, require, reverse

ROOT = Path(__file__).resolve().parents[1]
LEGACY_NAMES = ('h600', 'h601', 'h602', 'h603-notes')
HISTORICAL_ORCHARD = 'aa7296f3a3c71c0ac68aaf1fa4600f654a6e3ac5d74bc7f271effc9ee868bb93'


def issue(args):
    import nu8_live_suffix as live
    import nu8_suffix as suffix
    import v7_transparent_cases as transparent
    from v7_authorization_reference import inventory
    from historical_note_tree_reference import decode_frontier, raw_node, read_node
    from nu8_protocol_sinsemilla import ROLE_LAYOUT, Trees, program, wire
    sys.path.insert(0, str(ROOT / 'tools/redpallas'))
    import nu8_inputs as cases

    frozen, out = args.funded, args.out
    out.mkdir()
    suffixes = read_json(frozen / 'suffix.json')
    prior = bytes.fromhex(suffixes[NAMES[-2]]['sourceHex'])
    manifest = read_json(frozen / 'funded.json')['cases'][NAMES[-2]]
    require(digest(prior) == manifest['sha256'], 'wrong creating block')
    replies = lines(frozen / 'stdout.jsonl')
    parent = replies[8]['detail']['historical']['snapshot'][0]['state']
    creator = replies[11]['detail']['historical']['snapshot'][0]['state']
    scope = [r['source']['scope'] for r in lines(frozen / 'observer.jsonl') if r['pool'] == 4][0]
    _, (start, stop) = scope['effect']
    effect = prior[int(start):int(stop)]
    require(len(effect) == 1 + 2 * 820 + 1 and effect[0] == 2, 'unexpected creator effect rows')
    actions = [effect[1 + i * 820:1 + (i + 1) * 820] for i in range(2)]
    leaves = [a[96:128] for a in actions]
    require([a.hex() for a in leaves] == manifest['effects']['ironwood']['leaves'], 'wrong original creator positions')
    frontier = bytes.fromhex(parent['ironwoodFrontier'])
    providers = {k: args.providers / f'target-{slot}' / 'release' / exe for k, (slot, exe) in ROLE_LAYOUT.items()}
    with Trees(providers['native']) as comp:
        t = comp._tree('ironwood', frontier, [read_node(n) for n in leaves])
        position, _ = decode_frontier(frontier)
        fixture = {'anchor': reverse(creator['ironwoodRoot']), 'actions': []}
        require(t.observe().root == creator['ironwoodRoot'], 'fixture Merkle root not installed')
        for i, a in enumerate(actions, position):
            siblings = [raw_node(t.interval(((i >> level) ^ 1) << level, 1 << level)).hex() for level in range(32)]
            fixture['actions'].append({'effect': a.hex(), 'position': i, 'siblings': siblings})
        (out / 'compressions.json').write_bytes(wire(comp.export()))
    (out / 'fixture.json').write_bytes(wire(fixture))
    cut = dict(profile=PROFILE, revision=live.wire.SOURCE, activation='600', maxSubsidy='1250000000',
               parentId=reverse(creator['tip']), parent='603', height='604')
    payout = live.rewards(604, creator['nsmValueBalance'], 3)
    cb = live.coinbase(payout, 604)

    def tx(bundle):
        raw = transparent.envelope(extra_effects=[('4','0',bundle['effect'])],
            extra_auths=[('4','0',bundle['auth'])], extra_deltas=[('4','0','3'),('5','0','-3')])
        return raw[:8] + live.BRANCH.to_bytes(4, 'little') + raw[12:]

    def signing(group, selected):
        plans = inventory(cases.request(group, cut, None), selected)
        plan, = plans
        require(plan['pool'] == 'ironwood', 'wrong signer pool')
        return [r['args']['message'] for r in plan['calls'] if r['args']['kind'] == 'signature']

    with (out / 'signing.jsonl').open('xb') as tape, (out / 'issuer.stderr').open('wb') as err:
        p = subprocess.Popen([str(args.issuer), str(out / 'fixture.json')], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err)
        try:
            def call(messages):
                request = {'messages': messages}
                p.stdin.write(wire(request)); p.stdin.flush()
                r = json.loads(p.stdout.readline())
                tape.write(wire(dict(request=request, response=r)))
                return r
            unsigned = call([])
            messages = signing([cb,tx(unsigned)],1)
            final = call(messages)
            require(final['effect'] == unsigned['effect'] and final['balance'] == 3 and final['known'] == unsigned['known']
                    and final['known']['oldValue'] == 3 and signing([cb,tx(final)],1) == messages,
                    'signer replaced the selected fixture')
        finally:
            p.stdin.close()
            require(p.wait(timeout=45) == 0, 'fixture issuer failed')
    old_child = bytes.fromhex(suffixes[NAMES[-1]]['sourceHex'])
    template = old_child[:108] + bytes(32) + old_child[140:1487]
    template, roots = suffix.block_candidate(template, [cb,tx(final)], creator['history']['root'], live.BRANCH, cut)
    raw = cases.mine('ironwood-spend', template, out, args.miner, 2)
    frame = dict(sourceHex=raw.hex(), receivedAt=suffixes[NAMES[-1]]['receivedAt'])
    suffixes[NAMES[-1]] = frame
    (out / 'suffix.json').write_bytes(wire(suffixes))
    (out / 'issued.json').write_bytes(wire(dict(schema='v7-ironwood-spend-fixture-v1', original=manifest['sha256'],
        originalOrdinal=int(scope['ordinal']), pool='ironwood', creator=creator['tip'],
        sourceSha256=digest(raw), anchor=final['known']['anchor'], fixture=final['known'],
        issuer=program(args.issuer), miner=program(args.miner), commitments=roots,
        signingDelta=3, economics=payout)))


def execute(args, names=NAMES, historical=False):
    from nu8_acceptance_projection import LIVE_PROFILE
    from nu8_protocol_sinsemilla import Session, ROLE_LAYOUT, program, file_info, wire

    out = args.out
    sources = read_json(out / 'suffix.json')
    init, advance = args.prefix / 'initialize.jsonl', args.prefix / 'advance.jsonl'
    profile = ROOT / 'profiles/configured-regtest-nu7.json' if historical else LIVE_PROFILE
    options = ['--parallel','4','--local-sinsemilla','--local-bonsai']
    if historical:
        options.append('--legacy-h600')
    providers = {k: args.providers / f'target-{slot}' / 'release' / exe for k, (slot, exe) in ROLE_LAYOUT.items()}
    rid = dict(worker=program(args.worker), programs={k: program(v) for k,v in providers.items()},
               genesis=file_info(init), advance=file_info(advance), profile=file_info(profile), options=options)
    (out / 'execution.json').write_bytes(wire(rid))
    cmd = [str(args.worker),str(out/'observer.jsonl'),'603' if historical else '604',*options,str(profile),str(init),str(advance),
           *(str(providers[k]) for k in ('sha','blake','native','pq')),rid['programs']['pq']['sha256'],
           digest((ROOT/'crates/bonsai-native/Cargo.lock').read_bytes()),str(providers['shielded']),'599']
    with Session(cmd,cwd=ROOT,timeout=400,step_timeout=400,stdout_path=out/'stdout.jsonl',stderr_path=out/'stderr') as child, \
         (out / 'requests.jsonl').open('xb') as tape:
        row = child.receive()

        def send(op, status, *, observe=False, **fields):
            nonlocal row
            request = wire(dict(op=op, owner=row['owner'], observe=observe, **fields))
            tape.write(request)
            row = child.exchange(request)
            require(row['status'] == status, (op, row['status'], [a.get('reason') for a in row['attempts']]))
            return row

        send('policy','checked',limits=dict(anchor='research',retainedFrom=599,maxUndo=None))
        rank = 0
        prior_rank = 0
        for name in names:
            frame = sources[name]
            rank = send('receive','pending',parent=rank,notice=frame)['rank']
            send('check','checked',rank=rank,block=frame,budget=1)
            if name == names[-2]:
                prior_rank = rank
                parent = send('inspect','checked',observe=True,rank=rank)['detail']
        t = send('plan','checked')['ticket']
        final = send('publish','published',observe=True,ticket=t['owner'],budget=len(names))
        if historical:
            detached = send('detach','checked',observe=True,rank=prior_rank)
            require(detached['state'] == parent and detached['owner'][1] > final['owner'][1], 'wrong detached state')
            stale = wire(dict(op='publish',owner=final['owner'],ticket=t['owner'],budget=1,observe=False))
            tape.write(stale)
            status = child.exchange(stale)
            require(status['status'] == 'stale' and not status['attempts'], 'stale published owner re-entered validator')
            t = send('plan','checked')['ticket']
            again = send('publish','published',observe=True,ticket=t['owner'],budget=1)
            require(again['state'] == final['state'] and again['owner'][1] > detached['owner'][1],
                    'reapplication did not preserve complete accepted state')
        child.finish()


def read(out):
    result = read_json(out/'issued.json')
    frame = read_json(out/'suffix.json')[NAMES[-1]]
    original = bytes.fromhex(frame['sourceHex'])
    known = result['fixture']
    require(digest(original) == result['sourceSha256'] and original[4:36].hex() == reverse(result['creator']), 'wrong signed spender original')
    rows = lines(out/'stdout.jsonl')
    observed = lines(out/'observer.jsonl')
    require(len(observed) == 2 and rows[-1]['status'] == 'published', 'positive published spend missing')
    parent = next(r['detail']['historical'] for r in rows if r['detail'] and r['detail']['historical']['snapshot'][0]['state']['tip'] == result['creator'])
    child = rows[-1]['state']['historical']
    old = parent['snapshot'][0]['state']
    new = child['snapshot'][0]['state']
    require(new['ironwoodValueBalance'] == old['ironwoodValueBalance'] - 3 and known['oldValue'] == 3,
            'positive old-value and installed delta disagreement')
    require(reverse(known['nullifier']) not in dict(parent['maps']['ironwoodNullifiers']) and
            dict(child['maps']['ironwoodNullifiers']).get(reverse(known['nullifier'])) == reverse(known['nullifier']),
            'wrong selected insertion')
    require(known['anchor'] == reverse(old['ironwoodRoot']) and reverse(known['anchor']) in dict(parent['maps']['ironwoodAnchors']),
            'inadmissible anchor')
    fixture = read_json(out/'fixture.json')
    indexed = fixture['actions'][known['creatorAction']]
    require(indexed['position'] == known['position'] and bytes.fromhex(indexed['effect'])[96:128].hex() == known['commitment'],
            'wrong original note creator')
    for r in observed:
        src = r['source']
        bundle = src['bundle']
        start, stop = map(int, src['scope']['proofs'][0])
        require(r['pool'] == 4 and r['height'] == 604 and r['original'] == reverse(result['sourceSha256'])
                and r['formal'] is True and r['native'] == [True]*4 and bundle['balance'] == 3
                and bundle['actions'][known['spendAction']]['nf'] == known['nullifier']
                and original[start:stop].hex() == bundle['proof'], 'incorrect original proof use')
    print(json.dumps({'qualified': 'positive-old-value-ironwood-v7', 'anchor': known['anchor'], 'position': known['position'],
                      'nativeAndFormal': True, 'oldValue': 3, 'creator': result['creator']}, sort_keys=True))


def historical(args):
    from nu8_protocol_sinsemilla import wire
    from nu8_selection_scenarios import raw, historical as frames

    args.out.mkdir()
    original = read_json(args.mined)
    raw_spend = bytes.fromhex(original['sourceHex'])
    require(digest(raw_spend) == HISTORICAL_ORCHARD, 'wrong original historical Orchard continuation')
    sources = {n: (args.suffix / (n+'.raw')).read_bytes() for n in LEGACY_NAMES[:-1]}
    sources[LEGACY_NAMES[-1]] = raw_spend
    plans = {n: dict(sourceHex=b.hex(),receivedAt=int.from_bytes(b[100:104],'little')+1) for n,b in sources.items()}
    (args.out/'suffix.json').write_bytes(wire(plans))
    record = read_json(args.notes)
    note = record['notes']['orchard']
    source = note['origin']
    require((source['height'],source['ordinal'],source['index'],source['position'],source['note']['value'],
             source['nullifierWire']) == (483,1,1,21,723380,'6338ec31035e8ffd13eb06b06b6ee539ff33ef758f7486303b713590ce849f3b'),
            'wrong source origin and fixture note')
    original_creator = raw(frames(args.prefix/'advance.jsonl',1,599)[483])
    (args.out/'historical-creator.raw').write_bytes(original_creator)
    fields = {k: v for k,v in source.items() if k not in ('keySeed','note','pathWire')}
    fields['commitmentWire'] = source['note']['commitmentWire']
    fields['oldValue'] = source['note']['value']
    fields['spenderAction'] = note['realSpend']
    fields['creatorSha256'] = digest(original_creator)
    fields['spenderSha256'] = HISTORICAL_ORCHARD
    (args.out/'historical-link.json').write_bytes(wire(fields))
    execute(args,LEGACY_NAMES,historical=True)
    read_historical(args.out)


def read_historical(out):
    original = bytes.fromhex(read_json(out/'suffix.json')[LEGACY_NAMES[-1]]['sourceHex'])
    fields = read_json(out/'historical-link.json')
    creator = (out/'historical-creator.raw').read_bytes()
    require(digest(original) == fields['spenderSha256'] == HISTORICAL_ORCHARD and
            digest(creator) == fields['creatorSha256'] and creator.count(bytes.fromhex(fields['commitmentWire'])) == 1,
            'historical source or creator commitment')
    rows = lines(out/'stdout.jsonl')
    published = [r for r in rows if r['status'] == 'published']
    require(len(published) == 2 and published[0]['state'] == published[1]['state'] and published[0]['owner'] != published[1]['owner'],
            'missing detach/reapply state confirmation')
    require([r for r in rows if r['status'] == 'stale' and not r['attempts']], 'old owner not challenged')
    parent = next(r['detail']['historical'] for r in rows if r['detail'] and r['detail']['historical']['snapshot'][0]['state']['height'] == 602)
    child = published[-1]['state']['historical']
    require(reverse(fields['anchorWire']) in dict(parent['maps']['orchardAnchors']) and
            reverse(fields['nullifierWire']) not in dict(parent['maps']['orchardNullifiers']) and
            dict(child['maps']['orchardNullifiers']).get(reverse(fields['nullifierWire'])) == reverse(fields['nullifierWire']),
            'wrong historical-anchor/current-insertion namespaces')
    action_rows = [r for r in lines(out/'observer.jsonl') if r['pool'] == 3]
    require(len(action_rows) == 3, 'missing actual original proof invocations')
    for r in action_rows:
        bundle = r['source']['bundle']
        p0,p1 = map(int,r['source']['scope']['proofs'][0])
        require(r['original'] == reverse(HISTORICAL_ORCHARD) and r['formal'] is True and r['native'] == [True]*4
                and bundle['actions'][fields['spenderAction']]['nf'] == fields['nullifierWire']
                and bundle['anchor'] == fields['anchorWire'] and original[p0:p1].hex() == bundle['proof'],
                'wrong original historical-spend evidence')
    print(json.dumps({'qualified':'historical-to-v7-orchard','position':fields['position'],'oldValue':fields['oldValue'],
                      'nativeAndFormal':True,'detachReapply':True},sort_keys=True))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='operation', required=True)
    for op, paths in [('issue',('funded','out','issuer','miner','providers')), ('execute',('out','prefix','providers','worker')),
                      ('historical',('out','prefix','providers','worker','suffix','mined','notes')),
                      ('read',('out',)), ('read-historical',('out',))]:
        parser = sub.add_parser(op)
        for name in paths:
            parser.add_argument('--'+name, type=lambda s: Path(s).resolve(), required=True)
    args = p.parse_args()
    if args.operation == 'issue':
        issue(args)
    elif args.operation == 'execute':
        execute(args)
        read(args.out)
    elif args.operation == 'historical':
        historical(args)
    elif args.operation == 'read-historical':
        read_historical(args.out)
    else:
        read(args.out)


if __name__ == '__main__':
    main()
