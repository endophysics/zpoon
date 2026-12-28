#!/usr/bin/env python3
"""Detached readback of current NU8 production actor observations, not execution."""
import argparse
from hashlib import blake2b, sha1
import json
from pathlib import Path, PurePosixPath
import shlex
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from nu8_local_recovery_cases import (
    BASE, BRANCH, COMPARISON_FAULTS, FUND, HELPERS, OLD_SEALS, OVERLAY, OVERLAY_NOTICES,
    PROTOCOL, RETAINED, REVIEW_BASE, decode, digest, distort, emit, frame, header, hexd, identity, kdf,
    launch_options, load, need, ock, recovery, rows, same, source, tip, v6_donor, vectors, wire,
)
from nu8_local_recovery_run import (
    LANES, LAKE_TARGETS, LOCK, PROBE, REVISED, SHIELD_FAULTS, TOOLS, WORKERS,
    coinbase_shielded, revised_schedule, shielded_reply,
)

ROLE = 'nu8-ironwood-runtime'
RUNTIME = '6bea54f9b505a6754b1d47f3ee1b35002ea09e3d'
ORDERED_SOURCE = 'd374709dfbf25d0121acad2e7c3ef232c1797038'
ORDERED_PARENT = '46b13c7aa024f566f310beddc55389440277bec0'
BUILT_WORKERS = dict(nu8_acceptance='2e9fc7164c564b36359df2e7d416541c5d26e7aeace8bf1784d605ef0592295b',
                     nu8_selection='bef98b9c1fcb6e871c8e6aa949efb77e0f20f49d15f2bf21dcf529df1c545405')
# Historical paths are data: all exact roles resolve below these independently
# selected original launch roots, never from a path supplied by command.json.
PRODUCER_WORKTREE = PurePosixPath('/Users/generic/src/zcash/zpoon-next-crypto-export/01-ironwood')
PRODUCER_PROVIDERS = PurePosixPath('/Users/generic/src/zcash/zpoon-sqnp/02/nu8-selected-conformance/providers')
AMBIENT_ENVIRONMENT_SHA256 = '2752da116baff24993e5c3025eeab30ccc486ea51f95d5afc37d52648d11d67d'
AMBIENT_ENVIRONMENT = ('PATH','HOME','TMPDIR','NU8_ROUTE_PYTHON')
ACCEPT = ['admitted', 'prepared', 'planned', 'collected', 'authorized', 'built', 'constructed']
LATE = ACCEPT[:3]
EXECUTION_SUFFIXES = {'.raw', '.jsonl', '.json', '.py', '.lean', '.toml', '.lock', '.stdout', '.stderr',
                      '.exit', '.trace', '.rsp', '.patch', '.request', '.response', '.transmitted',
                      '.commit', '.ls-tree', '.log', '.txt', ''}
MAGICS = {b'\xfe\xed\xfa\xcf', b'\xcf\xfa\xed\xfe', b'\xca\xfe\xba\xbe', b'\xbe\xba\xfe\xca',
          b'\xca\xfe\xba\xbf', b'\xbf\xba\xfe\xca', b'\xfe\xed\xfa\xce', b'\xce\xfa\xed\xfe', b'\x7fELF'}


def files(root):
    out = {}
    for path in root.rglob('*'):
        need(not path.is_symlink(), 'indirect archive member: ' + path.name)
        if path.is_dir():
            continue
        need(path.is_file() and path.stat().st_nlink == 1, 'nonregular archive member: ' + path.name)
        need(path.suffix in EXECUTION_SUFFIXES or path.name == 'lean-toolchain', 'unselected file type: ' + path.name)
        with path.open('rb') as f:
            need(f.read(4) not in MAGICS, 'object or executable in runtime payload: ' + path.name)
        rel = path.relative_to(root).as_posix()
        if rel != 'manifest.json':
            out[rel] = identity(path)
    return out


def check_runtime_tree(root, revised=False):
    fs = root/'fixtures'
    for rel, pin in OLD_SEALS.items():
        same(identity(fs/rel)['sha256'], pin, 'pinned original: ' + rel)
    prior = load(fs/'overlay/producer.json')
    for name, pin in prior['inputs'].items():
        same(identity(fs/'overlay'/name), pin, 'prior original: ' + name)
    for d, pin in (('funded', FUND), ('overlay', OVERLAY)):
        d = fs/d
        profile = load(d/'profile.json')
        init, = rows(d/'initialize.jsonl')
        same(init['profileSha256'], pin, 'historical input deployment')
        same(init['consensus'], profile['consensus'], 'profile/genesis agreement')
        same(profile['consensus']['activations'].get('nu8'), 600 if d.name == 'funded' else None,
             'funded genesis deployment versus legacy activation overlay')
        with (d/'advance.jsonl').open('rb') as full, (d/'through598.jsonl').open('rb') as prefix:
            n = 0
            for i, line in enumerate(prefix):
                same(line.hex(), next(full).hex(), 'historical source prefix bytes')
                same(decode(line)['generation'], i, 'historical generation')
                n += 1
            same(n, 598, 'historical prefix cardinality')
            h599, = decode(next(full))['blocks']
            same(load(d/'h599.json'), h599, 'exact historical continuation frame')
            same(full.read().hex(), '', 'historical prefix remainder')
    full = load(fs/'funded/h599-state.json')['state']['snapshot'][0]['state']
    h599 = hexd(load(fs/'funded/h599.json')['request']['sourceHex'])
    same([full['height'], full['tip'], full['profileSha256']], [599, tip(h599), FUND], 'original funded retained parent')
    receipt = load(fs/'funded/v6-receipts.json')
    for case in ('valid', 'invalid-note'):
        label = 'live-h602' if case == 'valid' else 'live-h602-invalid-note'
        raw = (fs/'funded'/(label+'.raw')).read_bytes()
        _, (a, b), _, req = source(raw, 602)
        exact = (fs/'funded'/f'v6-{case}.raw').read_bytes()
        same(raw[a:b].hex(), exact.hex(), 'original signed V6 coinbase occurrence')
        report = receipt['cases'][case]
        same(digest(exact), report['sha256'], 'fixture factory source')
        auth, sdk = report['calls'][-2:]
        same(auth['request'], auth['response']['request'], 'original fixture authorization owner')
        same([c['accepted'] for c in auth['response']['calls']], [True]*4, 'original fixture proof and signature verification')
        same(sdk['request'], dict(req, rawSha256=digest(exact)), 'source-bound SDK transaction-scope comparator')
    deploy = root/'deployment'
    need(not (deploy/'tools/nu8_header_provider.py').exists() and not (deploy/'absent-recovery-worker').exists(),
         'unavailable deployed local providers')
    for rel in (*('tools/'+n for n in TOOLS), LOCK):
        same(identity(deploy/rel), prior['source'][rel], 'deployed tool or lock: ' + rel)
    for n, pin in HELPERS.items():
        same(identity(deploy/'tools'/n)['sha256'], pin, 'pinned independent reader: ' + n)
    return prior, check_actor(root/'actors',revised)


def git_object(kind, data):
    return sha1(f'{kind} {len(data)}\0'.encode()+data).hexdigest()


def check_actor(folder, revised=False):
    m = load(folder/'measured.json')
    same([m['sourceBase'], m['protocol'], m['leanThreads'], m['command'],m['path']],
         [BASE, PROTOCOL, 2, ['lake','build',*([] if revised else ['-v']),*LAKE_TARGETS], str(PRODUCER_WORKTREE)],
         'scope of producer build')
    if revised:
        same([m['sourceRevision'],m['reviewBase']], [ORDERED_SOURCE,REVIEW_BASE], 'ordered worker production cut')
        same((folder/'command.txt').read_text().splitlines(),
             [ORDERED_SOURCE,'LEAN_NUM_THREADS=2 lake build nu8_acceptance nu8_selection'], 'ordered producer command receipt')
        need('Build completed successfully' in (folder/'build.log').read_text(), 'ordered producer success log')
        same({k:v['binary']['sha256'] for k,v in m['workers'].items()}, BUILT_WORKERS, 'actual revised linked executables')
    same(m['sourceIdentity'], identity(folder/'initial-runtime.patch'), 'producer original tracked patch')
    cut = (folder/'producer.commit').read_bytes()
    same(git_object('commit',cut), ORDERED_SOURCE if revised else RUNTIME, 'exact committed runtime source identity')
    head = cut.decode().split('\n\n',1)[0].splitlines()
    same(head[1], 'parent '+(ORDERED_PARENT if revised else BASE), 'runtime commit parent')
    entries = {}
    for line in (folder/'producer.ls-tree').read_text().splitlines():
        details, rel = line.split('\t', 1)
        _, kind, sha = details.split()
        if kind == 'blob':
            need(rel not in entries, 'duplicate Git source path')
            entries[rel] = sha
    same((folder/'build.exit').read_text().strip(), '0', 'producer build exit')
    need('version 4.37.1' in m['compiler']['version'] and '6be762c4573d467cf3159beda61a8e74cc269a36' in m['compiler']['version'],
         'compiler/toolchain lock')
    graph = m['graph']; src = folder/'source'
    same(set(m['workers']) == set(graph['targets']) == set(LAKE_TARGETS), True, 'exact production root set')
    for n, digest_ in graph['locks'].items():
        same(identity(src/'lean'/n)['sha256'], digest_, 'build lock: ' + n)
    same(identity(src/'lean/lakefile.toml')['sha256'], graph['configuration'], 'production target configuration')
    for name, desc in graph['modules'].items():
        path = src/desc['source']
        current = path.read_bytes()
        same(digest(current), desc['sha256'], 'producer source: ' + name)
        same(git_object('blob',current), entries[desc['source']], 'committed source identity: '+name)
    for rel in (PROBE, 'toolchains.lock.toml', 'lean/lakefile.toml', *('lean/'+k for k in graph['locks'])):
        same(git_object('blob',(src/rel).read_bytes()), entries[rel], 'committed toolchain/probe source: '+rel)
    used = set()
    for exe in LAKE_TARGETS:
        actor = m['workers'][exe]
        trace = load(folder/(exe+'.trace'))
        rsp = shlex.split((folder/(exe+'.rsp')).read_text())
        same(trace['synthetic'], False, 'real link trace')
        same(trace['outputs'], actor['output'], 'Lake actor link descriptor')
        name, entries = trace['inputs'][0]
        same(name, graph['targets'][exe]['root']+':linkInfo', 'actual actor root')
        tag, objects = entries[0]
        same(tag, 'Module.moreLinkObjs', 'actual object link list')
        same([p for p, _ in objects], rsp[:len(objects)], 'actual link closure')
        for path, stamp in objects:
            if path.startswith('$ROOT/lean/.lake/packages/'):
                continue
            prefix, suffix = '$ROOT/lean/.lake/build/ir/', '.c.o.export'
            need(path.startswith(prefix) and path.endswith(suffix), 'foreign compiled object')
            n = path[len(prefix):-len(suffix)].replace('/', '.')
            same(m['groups'][n]['linkedHash'], stamp, 'producer object link stamp: ' + n)
            expected = {'.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig'} if graph['modules'][n]['modular'] else {'.olean'}
            same(set(m['groups'][n]['parts']) == expected, True, 'required module companion inventory: ' + n)
            used.add(n)
    same(used == set(m['groups']), True, 'unused or missing compiled module identity')
    return m


def prefix_check(a, calls, stage, operation, good=None):
    """Independently verify the successful prefix and the exact first failed predicate."""
    roles = recovery.ROLES[:len(calls)]
    same([c['role'] for c in calls], list(roles), 'ordered successful call prefix')
    need(all(set(c) == {'role', 'input', 'output'} for c in calls), 'exact primitive row DTO')
    cv, nf, cmx, epk = a[:32], a[32:64], a[96:128], a[128:160]
    def supplied(i, inp, width):
        same(calls[i]['input'], inp.hex(), 'primitive input for ' + roles[i])
        return hexd(calls[i]['output'], width)
    key = ock(a)
    same(supplied(0, b'Zcash_Orchardock'+bytes(32)+cv+cmx+epk, 32).hex(), key.hex(), 'zero OVK derivation')
    def rejected(k, ciphertext):
        try:
            recovery._decrypt(k, ciphertext)
        except ValueError as e:
            same(str(e), 'AEAD authentication', 'independent authentication failure')
        else:
            raise ValueError('independent source authenticated an allegedly invalid ciphertext')
    out = a[740:820]
    if operation == 'out':
        same([stage, len(calls)], ['authenticationFailure', 1], 'outgoing failure position')
        rejected(key, out)
        return
    clear = recovery._decrypt(key, out)
    same(supplied(1, key+bytes(12)+out, 64).hex(), clear.hex(), 'authenticated outgoing plaintext')
    pkd, esk = clear[:32], clear[32:]
    scalar = int.from_bytes(esk, 'little')
    if stage == 'outgoingScalar':
        need(len(calls) == 2 and not 0 < scalar < recovery.R, 'independent scalar-domain refusal')
        return
    need(0 < scalar < recovery.R, 'preceding valid scalar')
    if operation == 'pkd':
        try:
            recovery._point(pkd)
        except ValueError:
            return
        raise ValueError('independent decoder accepted allegedly invalid recipient')
    point = recovery._point(pkd)
    same(supplied(2, pkd, 64).hex(), b''.join(x.to_bytes(32, 'little') for x in point).hex(), 'recipient affine coordinates')
    shared = recovery._encode(recovery._mul(scalar, point))
    same(supplied(3, esk+pkd, 32).hex(), shared.hex(), 'shared-secret point')
    key = kdf(a, shared)
    same(supplied(4, b'Zcash_OrchardKDF'+shared+epk, 32).hex(), key.hex(), 'note cipher key')
    ct = a[160:740]
    if operation == 'note':
        same([stage, len(calls)], ['authenticationFailure', 5], 'note failure position')
        rejected(key, ct)
        return
    plaintext = recovery._decrypt(key, ct)
    same(supplied(5, key+bytes(12)+ct, 564).hex(), plaintext.hex(), 'exact authenticated note plaintext')
    if stage == 'plaintextVersion':
        need(len(calls) == 6 and plaintext[0] != 3, 'independent version refusal')
        return
    same(plaintext[0], 3, 'preceding valid note version')
    seed = plaintext[20:52]
    def expand(i, rest, modulus):
        m = seed+rest
        v = blake2b(m, digest_size=64, person=b'Zcash_ExpandSeed').digest()
        same(supplied(i, b'Zcash_ExpandSeed'+m, 64).hex(), v.hex(), 'expand-seed result')
        return int.from_bytes(v, 'little') % modulus
    derived = expand(6, b'\4'+nf, recovery.R)
    if stage == 'eskMismatch':
        need(len(calls) == 7 and derived != scalar, 'independent nullifier-as-rho disagreement')
        return
    same(derived, scalar, 'preceding valid seed-derived scalar')
    if stage is None:
        return  # full clean branch is checked by check_action, including remaining inputs.
    need(good is not None, 'late commitment or epk needs unchanged SDK donor')
    for idx in range(7, len(calls)):
        same(calls[idx], good['calls'][idx], 'late case retained original bound primitive result')
    if stage == 'commitmentMismatch':
        need(len(calls) == 11 and calls[10]['output'] != cmx.hex(), 'first commitment mismatch')
    else:
        same(stage, 'ephemeralKeyMismatch', 'known late stage')
        need(len(calls) == 12 and calls[10]['output'] == cmx.hex() and calls[11]['output'] != epk.hex(), 'first epk mismatch')


def check_probe(root, actors):
    probe = root/'probe'
    same(load(probe/'exit.json')['exit'], 0, 'action probe process exit')
    need((probe/'stderr').stat().st_size == 0, 'action probe diagnostics')
    meta = load(probe/'command.json')
    same([meta['argv'], meta['compiler'], meta['source']],
         [['lake','env','lean','--run','../'+PROBE], actors['compiler'], identity(root/'actors/source'/PROBE)], 'scoped probe executable and input owner')
    vecs = vectors(root/'fixtures')
    same(load(probe/'plan.json'), [dict(label=n, stage=s, operation=op, completed=count) for n, _, s, op, count in vecs], 'exact Action probe plan')
    _, donor = v6_donor(root/'fixtures')
    for (name, action, stage, op, count), sent, got in zip(vecs, rows(probe/'stdin'), rows(probe/'stdout'), strict=True):
        same(sent, action.hex(), 'constructed authenticated witness: ' + name)
        same([got['ok'], got['rho'], len(got['calls'])], [stage is None, action[32:64].hex(), count], 'probe case: ' + name)
        if stage is None:
            same(got['calls'], donor['calls'], 'clean call agreement')
            same(got['plaintext'], donor['sdkPlaintext'], 'clean complete SDK plaintext agreement')
            plain = hexd(got['plaintext'], 564)
            same([got['recipient'], got['value'], got['plaintextVersion']],
                 [(plain[1:12]+hexd(donor['calls'][1]['output'])[:32]).hex(), int.from_bytes(plain[12:20], 'little'), 3], 'clean note summary')
        else:
            same([got['stage'], got['operation']], [stage, op], 'exact probe first failure: ' + name)
            prefix_check(action, got['calls'], stage, op, donor)
    return [n for n, *_ in vecs]


def sdk_positive(result, request):
    same(result['ok'], True, 'actual native positive')
    checked = []
    for i, (action, trace, output) in enumerate(zip(request['actions'], result['ironwoodRecovery'], result['recoveredOutputs'], strict=True)):
        semantic = recovery.check_action(hexd(action, 820), trace, request['rawSha256'], request['branchId'], i, output)
        checked.append(semantic)
    return checked


def authority(root):
    f = root/'fixtures'
    overlay, = (r for row in rows(f/'overlay/prior-serial.jsonl') for a in row['attempts'] for r in a.get('recovery', []))
    same(overlay['exit'], 0, 'prior scoped SDK exit')
    _, _, _, q = source((f/'overlay/h602.raw').read_bytes(), 602)
    same(overlay['request'], q, 'prior V7 source association')
    positive = load(f/'funded/v6-receipts.json')['cases']['valid']['calls'][-1]
    return {q['rawSha256']: sdk_positive(overlay['response'], q),
            identity(f/'funded/live-h602.raw')['sha256']: sdk_positive(positive['response'], positive['request'])}, overlay['response'], positive['response']


def shielded_evidence(folder, attempts, revised=False):
    """Match every provider packet, independent of send order or filename clock."""
    packets = {}
    for p in (folder/'native').glob('*'):
        if revised:
            meta = load(p/'exit.json')
            same([meta['kind'],meta['sdkExecutable'],meta['nativeExit'],meta['shimExit']],
                 ['shielded',str(PRODUCER_PROVIDERS/'target-4/release/shielded-native'),0,0], 'revised actual shielded SDK launch')
            need(not (p/'stderr').stat().st_size, 'shielded native diagnostics')
            need(meta['mode'] in (None,'shielded-negative'), 'shielded transport fault family')
            modified = 0
            for q,r,t in zip(rows(p/'stdin'),rows(p/'stdout'),rows(p/'transmitted'),strict=True):
                revise = meta['mode'] == 'shielded-negative' and coinbase_shielded(q)
                modified += int(revise)
                same(t, shielded_reply(q,r) if revise else r, 'exact injected aggregate proof receipt')
                key = wire(q)
                need(key not in packets, 'duplicate shielded native request')
                packets[key] = t
            same(modified, int(meta['mode'] is not None), 'one shielded control per scheduled fault')
        elif p.suffix == '.request':
            need(not p.with_suffix('.transmitted').exists(), 'unexpected shielded provider fault')
            need(not p.with_suffix('.stderr').stat().st_size, 'shielded native diagnostics')
            q, = rows(p)
            r, = rows(p.with_suffix('.response'))
            key = wire(q)
            need(key not in packets, 'duplicate shielded native request')
            packets[key] = r
    for a in attempts:
        for record in a.get('shielded', []):
            q, r = record['request'], record['response']
            scope = q['scope']
            # The proxy records both exact provider output and actual transmission.
            same(packets.pop(wire(q)), r, 'captured shielded packet equals consumed response')
            same(r['request'], q, 'native shielded reply bound to request')
            if 'owner' in scope:
                keys = ('session','generation','block','fingerprint')
                got = [scope['owner'][k] for k in keys]
            else:
                keys = ('generation','block','fingerprint')
                got = [scope['job'],hexd(scope['header'],32)[::-1].hex(),hexd(scope['fingerprint'],32)[::-1].hex()]
            same(got,[a['scope'][k] for k in keys], 'shielded proof request belongs to same attempt')
    need(not packets, 'unused native shielded provider packets')


def economic_evidence(a, raw, coordinate, status, *, local_signatures=True, ordered=False):
    version, (start,stop), spans, _ = coordinate
    q, = (r['request'] for r in a['shielded'] if r['request']['pool'] == 'ironwood')
    r, = (r['response'] for r in a['shielded'] if r['request']['pool'] == 'ironwood')
    scope = q['scope']
    if 'owner' in scope:
        owner = scope['owner']
        same([owner['transaction'],owner['version'],owner['original'],owner['cut']['profile'],
              owner['cut']['parentId'],owner['cut']['revision']],
             [0,version,raw[start:stop].hex(),a['profile'],raw[4:36].hex(),PROTOCOL], 'exact authorized coinbase source and parent')
    else:
        same([scope['ordinal'],scope['start'],scope['stop'],scope['source'],scope['cut']['profile'],
              scope['cut']['parentId'],scope['cut']['revision']],
             [0,start,stop,raw[start:stop].hex(),a['profile'],raw[4:36].hex(),PROTOCOL], 'exact ordinary shielded coinbase source')
    same([(c['role'],c['index'],c['accepted']) for c in r['calls']],
         [('aggregateProof',None,not ordered),('actionSignature',0,True),('actionSignature',1,True),('binding',None,True)],
         'ordered Ironwood authorization before any later recovery')
    if local_signatures:
        sig = a['redpallas']
        same([(c['pool'],c['role'],c['index'],c['accepted'],c['native']) for c in sig],
             [('ironwood','actionSignature',0,True,True),('ironwood','actionSignature',1,True,True),
              ('ironwood','binding',None,True,True)], 'actual local RedPallas joined with native authorization')
    else:
        need('redpallas' not in a and 'redjubjub' not in a, 'unexpected local signature profile')
    pq, = a['transparent']['pq']
    same([pq['outcome'], [(e['operation'],e.get('accepted')) for e in pq['events']]],
         ['ok',[('verify',True)]], 'one consequential Bonsai authorization')
    economics = a['resolution']
    gross, deposits, scheduled, additional, subsidy, fees, mandatory, miner, reserve, voluntary = (
        83333355,20833336,104166666,19,104166685,13,7,6,23626,2) if version == 6 else (
        104166693,0,104166666,21,104166687,13,7,6,25964,2)
    values = (deposits,scheduled,additional,subsidy,fees,mandatory,miner,reserve,voluntary)
    same([economics[k] for k in ('deposits','scheduled','additional','subsidy','grossFees','mandatory',
                                  'miner','childReserve','voluntary')], list(map(str,values)),
         'funding, fees and reserve on source-selected economic proposal')
    cb = economics['rows'][0]
    same([cb['version'],cb['grossOut'],cb['flows'][4]], [str(version),str(gross),['0','5']],
         'source-resolved economic contribution for both recovered outputs')
    if status == 'ok':
        need((not local_signatures or len(a['action']) > 96) and a['sapling'], 'selected tree work')
    else:
        same([a['action'],a['sapling']], [[],[]], 'recovery failure precedes tree installation')


def local_row(row, raw, a, coordinate, refs, invalid):
    version, (start, stop), spans, req = coordinate
    same(row['implementation'], 'lean-ironwood-v3', 'local origin (not SDK)')
    same([row['generation'], row['revision'], row['coinbaseStart'], row['coinbaseStop'], row['request']],
         [a['generation'], a['revision'], start, stop, req], 'local job source/deployment owner')
    response = row['response']
    if not spans:
        same(response, dict(ok=True, outputs=[]), 'zero-work original absence V'+str(version))
        return
    need(len(spans) == 2 and len(set(req['actions'])) == 2, 'two distinguishable occurrences')
    if invalid:
        same({k: response[k] for k in ('ok','outputs','stage','operation','actionIndex')},
             dict(ok=False, outputs=[], stage='authenticationFailure', operation='out', actionIndex=0), 'first failed original action')
        prefix_check(hexd(req['actions'][0]), response['calls'], 'authenticationFailure', 'out')
        return
    same(set(response) == {'ok','outputs'}, True, 'positive local answer fields')
    same(response['ok'], True, 'positive local result')
    converted = []
    for i, ((x, y), o) in enumerate(zip(spans, response['outputs'], strict=True)):
        same([o['actionIndex'], o['actionStart'], o['actionStop'], o['rho']], [i, x, y, raw[x+32:x+64].hex()],
             'ordered local action span/index/nullifier')
        synthetic = dict(rawSha256=req['rawSha256'], branchId=BRANCH, actionIndex=i,
                         action=raw[x:y].hex(), calls=o['calls'], sdkPlaintext=o['plaintext'])
        projection = dict(outputIndex=i, recipient=o['recipient'], value=o['value'], plaintextVersion=o['plaintextVersion'])
        # `synthetic` adapts to the prior checker schema; only references below are actual SDK observations.
        converted.append(recovery.check_action(raw[x:y], synthetic, req['rawSha256'], BRANCH, i, projection))
    same(converted, refs[req['rawSha256']], 'local result equals independent native observations, including memo')


def pool(a, expected, session, revised=False):
    p = a['parallel']
    same([p['session'], p['generation'], p['workers']], [session,a['generation'],2], 'parallel ownership')
    need(p['startedNs'] <= p['finishedNs'], 'parallel enclosing interval')
    tasks = [t for t in p['tasks'] if t['family'] == 'recovery']
    same(len(tasks), expected, 'single recovery job or zero for true absence/earlier failure')
    for t in p['tasks']:
        stamps = [p['startedNs'],t['dispatchNs'],t['startNs'],t['endNs'],t['joinNs'],p['finishedNs']]
        same(stamps, sorted(stamps), 'joined tasks and drain before state publication')
    if tasks:
        t, = tasks
        same([t['slot'],t['occurrence'],t['input'],t['speculative']], [0,0,0,False], 'source-order recovery task attribution')
        recs = a['recovery']
        req = recs[0]['request']
        if revised:
            local, native = ([recs[0]],recs[1:]) if recs[0].get('implementation') == 'lean-ironwood-v3' else ([],recs)
            need(len(native) <= 1, 'only one actual recovery SDK frame')
            same([t['requestBytes'],t['responseBytes']],
                 [native[0]['requestBytes'],native[0]['responseBytes']] if native else [0,0],
                 'native-only task byte attribution')
            same(t.get('localDiagnosticBytes'), len(wire(local[0])) if local else None,
                 'separately attributed local diagnostics')
        else:
            same(t['requestBytes'], len(wire(req)), 'historical synthetic request accounting')
            need(t['responseBytes'] > 0, 'historical diagnostic presence')
        same(t['operations'], len(req['actions']) if a['status'] == 'ok' else 0, 'successful output operation attribution')


def capture_rows(folder):
    captures = {}
    for p in (folder/'recovery-native').glob('*'):
        meta = load(p/'exit.json')
        req, = rows(p/'stdin')
        captures.setdefault(meta['label'], []).append((p, meta, req))
    return captures


def compare_capture(c, expected_q, mode, native, expected_refs, foreign, donor, revised=False):
    p, meta, q = c
    same(q, expected_q, 'raw SDK stdin scope')
    same(meta['mode'], mode, 'SDK control identity')
    if revised:
        same([meta['kind'],meta['sdkExecutable']], ['recovery',str(PRODUCER_PROVIDERS/'target-4/release/shielded-native')],
             'revised recovery SDK executable path')
        raw_response = b'' if mode == 'unavailable' else (p/'transmitted').read_bytes()
        same({k:native[k] for k in ('requestBytes','responseBytes','responseFrame')},
             dict(requestBytes=(p/'stdin').stat().st_size, responseBytes=len(raw_response), responseFrame=raw_response.decode()),
             'actual bounded SDK request/response frame bytes including line feed')
        native = {k:native[k] for k in ('request','exit','response')}
    if mode == 'unavailable':
        same(meta, dict(meta, nativeExit=None, shimExit=65), 'no SDK execution after injected provider refusal')
        same(native, dict(request=q, exit=13, response=''), 'transported process refusal')
        return
    same([meta['nativeExit'],meta['shimExit']], [0,0], 'SDK and shim completed')
    need((p/'stderr').stat().st_size == 0, 'actual SDK diagnostics')
    original, = rows(p/'stdout')
    if original['ok']:
        same(sdk_positive(original, q), expected_refs[q['rawSha256']], 'fresh original full SDK result')
    else:
        same(original, dict(ok=False, code='invalid-note', actionIndex=0, request=q), 'fresh exact SDK invalid note')
        need(q['rawSha256'] not in expected_refs, 'unexpected SDK refusal on original positive')
    reply, = rows(p/'transmitted')
    same(reply, original if mode is None else distort(mode, q, original, foreign if mode == 'foreign' else donor),
         'exact independently generated provider control')
    same(native, dict(request=q, exit=0, response=reply), 'native exchange observed by production actor')


def attempt(a, raw, d, mode, parallel, session, generation, height, status, reason, fault, captured, refs, foreign, donor,
            clock=None, *, revised=False, local_signatures=True):
    expected_profile = FUND if d == 'funded' else OVERLAY
    same([a['height'],a['profile'],a['generation'],a['parent'],a['receivedAt'],a['status'],a.get('reason')],
         [height,expected_profile,generation,raw[4:36][::-1].hex(),
          frame(raw)['receivedAt'] if clock is None else clock,status,reason or None],
         'exact attempted occurrence and owner at H'+str(height))
    fingerprint, block = digest(raw), tip(raw)
    if height == 599:
        same([a['raw'],a['session']], [fingerprint,session], 'historical retained edge')
        need('recovery' not in a, 'historical source credited as new recovery')
        return
    same(a['scope'], dict(block=block, fingerprint=fingerprint, generation=generation, session=session), 'scope exact source')
    same(a['stages'], ACCEPT if status == 'ok' else LATE, 'first failure milestone')
    eq = dict(job=generation,raw=raw[:header(raw)].hex(),n=200,k=9)
    local_eq = a['localEquihash']
    same([local_eq['implementation'],local_eq['session'],local_eq['request'],local_eq['result']],
         ['lean-equihash-counted',session,eq,dict(request=eq,valid=True)], 'actual local Equihash')
    need('equihash' not in a, 'native Equihash was not selected')
    same([a.get('actionMode'),a['saplingTreeMode']],
         ['local-sinsemilla' if local_signatures else None,'local-pedersen'], 'selected tree modes')
    coordinate = source(raw, height)
    version, _, spans, q = coordinate
    recs = a.get('recovery', [])
    ordered = reason == 'shielded authorization' and fault in SHIELD_FAULTS
    if ordered:
        same([a.get('recovery'),captured],[None,[]], 'earliest shielded failure precludes later recovery')
    need(reason != 'shielded input' or not recs, 'recovery must not run after earlier shielded refusal')
    if parallel:
        pool(a, int(bool(recs and spans)), session, revised)
    else:
        need('parallel' not in a, 'unexpected parallel pool on serial attempt')
    if reason == 'shielded input':
        return
    if spans:
        economic_evidence(a,raw,coordinate,status,local_signatures=local_signatures,ordered=ordered)
    if ordered:
        return
    invalid = d == 'funded' and version == 6 and fingerprint not in refs and bool(spans)
    if mode != 'native':
        need(recs, 'no local recovery observation after authorization')
        local_row(recs[0], raw, a, coordinate, refs, invalid)
    if mode == 'local' or not spans:
        same(len(recs), int(mode != 'native'), 'no native recovery in local-only or absent path')
        same(captured, [], 'no launched recovery worker')
        return
    index = int(mode == 'comparison')
    same(len(recs), index+1, 'one native recovery exchange')
    c, = captured
    compare_capture(c, q, fault, recs[index], refs, foreign, donor, revised)


def check_deployment_command(root, lane, name, prior, actors):
    revised = name in REVISED
    deploy, mode, parallel, selector = (REVISED if revised else LANES)[name]
    fs = root/'fixtures'/deploy
    cmd = load(lane/'command.json')
    actor = LAKE_TARGETS[selector]
    same([cmd['actor'],cmd['mode'],cmd['deployment'],cmd['workerMissing'],cmd['parent']],
         [actor,mode,deploy,True,'replayed-original-prefix'], 'launch identity: '+name)
    lock = prior['source'][LOCK]['sha256']
    wanted = ['@actor', *launch_options(mode,parallel,deploy == 'overlay',local_signatures=not name.startswith('ordered-'),
                        recovery_worker='' if name == 'revised-native' else None), '@profile', '@initialize', '@advance',
              '@sha','@blake','@native','@pq',prior['programs']['pq']['sha256'],lock,'@shielded', *(['598'] if selector else [])]
    same(cmd['argv'], wanted, 'actual launch mode options: '+name)
    origin = PRODUCER_WORKTREE.parent/'evidence/01'/('ordered' if revised else 'runtime')
    shadow, capture = origin/'deployment', origin/'lanes'/name
    inputs = origin/'fixtures'/deploy
    paths = {k:PRODUCER_PROVIDERS/f'target-{n}/release'/exe for k,(n,exe) in WORKERS.items()}
    shielded_sdk = paths['shielded']
    paths.update(actor=PRODUCER_WORKTREE/'lean/.lake/build/bin'/actor,
                 profile=inputs/'profile.json', initialize=inputs/'initialize.jsonl',
                 advance=inputs/('through598.jsonl' if selector else 'advance.jsonl'),
                 recovery=shadow/'recovery-worker', missing=shadow/'absent-recovery-worker',
                 shielded=shadow/('shielded-worker' if revised else 'tools/nu8_redjubjub_run.py'))
    same(cmd['realArgv'], [str(paths[x[1:]]) if x.startswith('@') else x for x in wanted],
         'actual process argv contradicts selected launch: '+name)
    same(cmd['cwd'],str(shadow),'actual process cwd contradicts selected deployment: '+name)
    env = cmd['environment']
    ambient = {k:env[k] for k in AMBIENT_ENVIRONMENT}
    same(digest(wire(ambient)), AMBIENT_ENVIRONMENT_SHA256, 'recorded producer ambient environment: '+name)
    bindings = dict(LEAN_NUM_THREADS='2', PYTHONDONTWRITEBYTECODE='1',
        NU8_RED_JUBJUB_CAPTURE=str(capture),NU8_RED_JUBJUB_NATIVE=str(shielded_sdk),NU8_ROUTE_CAPTURE=str(capture),
        NU8_ROUTE_DEPLOY=str(shadow),NU8_ROUTE_DONOR=str(capture/'donor.json'))
    same(env, ambient|bindings, 'actual process environment contradicts selected launch: '+name)
    if revised:
        same(cmd['paths'],{k:str(v) for k,v in paths.items()},'revised measured path roles: '+name)
        same(PurePosixPath(env['NU8_ROUTE_PYTHON']).name,cmd['pythonIdentity']['name'],'revised interpreter path identity')
    same(cmd['actorIdentity'], actors['workers'][actor]['binary'], 'actor identity: '+name)
    same(cmd['providerIdentities'], {n: prior['programs'][n] for n in WORKERS}, 'retained provider identities: '+name)
    same(cmd['inputs'], {k: identity(fs/v) for k,v in dict(profile='profile.json', initialize='initialize.jsonl',
            advance='through598.jsonl' if selector else 'advance.jsonl').items()}, 'actual initialization and parent input: '+name)
    ex = load(lane/'exit.json')
    same({k: ex[k] for k in ('exit','nativeHeaderMissing','workerMissing')}, dict(exit=0,workerMissing=True,nativeHeaderMissing=True), 'clean exit: '+name)
    need(type(ex['elapsedNs']) is int and ex['elapsedNs'] > 0 and not (lane/'stderr').stat().st_size, 'execution receipt: '+name)
    return deploy, mode, parallel, selector, fs


def retained_schedule(name):
    for label, blocks, detach, status, reason in RETAINED:
        if name == 'comparison' and label == 'healthy-v6':
            for ctrl in COMPARISON_FAULTS:
                expected = 'malformed recovery' if ctrl == 'wrong-generation' else 'recovery process' if ctrl == 'unavailable' else 'recovery comparison'
                yield ctrl, blocks, 0, 'provider', expected, ctrl
            yield 'lie-positive', ('live-h602-invalid-note',), 0, 'provider', 'recovery comparison', 'lie-positive'
            yield 'stale-attempt', blocks, 0, 'stale', 'session/generation', None
        yield label, blocks, detach, status, reason, None
        if name == 'native' and label == 'healthy-v6':
            yield 'native-memo-counterexample', blocks, 1, 'ok', '', 'changed-memo'


def outcome_state(state, raw, height, profile):
    detail = state['historical']['snapshot'][0]['state']
    same([detail['height'],detail['tip'],detail['profileSha256'],state['nu8Activation']],
         [height,tip(raw),profile,600], 'state belongs to installed source/protocol')
    return detail


def check_retained(name, init, receipts, captured, raw, refs, foreign, donor):
    revised = name in REVISED
    session, gen = init['session'], 0
    same([init['height'],init['status'],init['generation'],init['issued'],init['attempts'],init['basis']],
         [599,'initialized',0,[],[],'funded-history'], 'retained funded anchor')
    outcome_state(init['observed'], raw['h599'], 599, FUND)
    chain = [('h599',None)]
    last = init
    mode, parallel = (REVISED if revised else LANES)[name][1:3]
    by_label = {}
    spec = revised_schedule(name) if revised else retained_schedule(name)
    for (step, cmd, row), (label, blocks, detach, status, reason, fault) in zip(receipts, spec, strict=True):
        same(step, dict(label=label,blocks=list(blocks),status=status,reason=reason,fault=fault), 'exact scheduled case: '+label)
        prefix = chain[:len(chain)-detach]
        same(cmd, dict(op='switch',session=session,generation=gen-int(status=='stale'),
                       detach=[g for _,g in reversed(chain[len(prefix):])], blocks=[frame(raw[b]) for b in blocks]),
             'actual retained command: '+label)
        same([row['status'],row['reason'],row['session']], [status,reason,session], 'retained result: '+label)
        attempts = row['attempts']
        if status == 'stale':
            same(attempts, [], 'no recovery or speculative work after stale ownership')
        else:
            for i,(att, block) in enumerate(zip(attempts, blocks, strict=True)):
                data = raw[block]
                same(data[4:36][::-1].hex(), tip(raw[prefix[-1][0] if not i else blocks[i-1]]), 'source ancestry: '+label)
                terminal = i+1 == len(blocks)
                # Only one nonempty SDK recovery job is authorized by this switch.
                a_capture = captured.pop(label, []) if source(data,599+len(prefix)+i)[2] else []
                attempt(att,data,'funded',mode,parallel,session,gen+i,599+len(prefix)+i,
                        status if terminal else 'ok',reason if terminal else '',fault if terminal else None,
                        a_capture,refs,foreign,donor,revised=revised,local_signatures=not name.startswith('ordered-'))
        progress = len(attempts) - int(status not in ('ok','stale'))
        same(row['progress'], progress, 'private progress at retained publication barrier')
        if status == 'ok':
            chain = prefix+[(b,gen+i) for i,b in enumerate(blocks)]
        else:
            same(row['observed'], last['observed'], 'full installed state survived '+label)
        gen += len(attempts)
        same([row['generation'],row['height'],row['issued']],
             [gen,598+len(chain),[g for _,g in reversed(chain[1:])]], 'retained generation and installed handles')
        outcome_state(row['observed'],raw[chain[-1][0]],row['height'],FUND)
        last = row
        by_label[label] = row
    need(not captured, 'unused SDK recovery captures: '+name)
    return by_label


def selector_schedule(deploy, revised=False):
    yield 'settle', 'policy', 'checked', None, None, ()
    if deploy == 'overlay':
        notices = OVERLAY_NOTICES
        first, last = 'h603-v7','h604-zero'
        first_blocks = ('h599','h600','h601','h602','h603-v7')
        last_blocks = ('h603-v6','h604-zero')
    else:
        notices = (('h599',None,'checked'),('live-h600','h599','checked'),('live-h601','live-h600','checked'),
                   ('live-h602-invalid-note','live-h601','rejected'),('live-h602','live-h601','checked'),('live-h603','live-h602','checked'))
        first, last = 'live-h601','live-h603'
        first_blocks = ('h599','live-h600','live-h601')
        last_blocks = ('live-h602','live-h603')
    for name,parent,status in notices:
        yield 'receive-'+name, 'receive', 'pending', name, parent, ()
        if revised and name == 'h602':
            yield 'compare-contradiction-h602','check','blocked',name,parent,(name,)
        yield 'check-'+name, 'check', status, name, parent, (name,)
        if name in (first,last):
            yield 'plan-'+name, 'plan', 'checked', name, parent, ()
            yield 'publish-'+name, 'publish', 'published', name, parent, first_blocks if name == first else last_blocks


def check_selection(deploy, init, receipts, captured, raw, historical, refs, foreign, donor, revised=False):
    session, gen, rev = init['owner']
    same([init['height'],init['status'],init['rank'],init['issued'],gen,rev], [598,'checked',0,[],598,0], 'selection anchor')
    anchor = raw['h599'][4:36][::-1].hex()
    same(init['tip'], anchor, 'historical anchor original source')
    rank = {None:0}
    installed, by_label = [], {}
    last, plan = init, None
    for (step, cmd, row), (label,op,status,b,parent,blocks) in zip(receipts, selector_schedule(deploy,revised), strict=True):
        fault = 'changed-memo' if label == 'compare-contradiction-h602' else None
        same(step, dict(label=label,status=status,blocks=list(blocks),reason=None,fault=fault), 'selection roster: '+label)
        expected = dict(op=op,owner=[session,gen,rev],observe=True)
        reported_rank = rank.get(b)
        if op == 'policy':
            expected['limits'] = dict(anchor=dict(height=598,block=anchor),retainedFrom=598,maxUndo=None)
            reported_rank = None
        elif op == 'receive':
            data = frame(raw[b]) if b != 'h599' else dict(sourceHex=historical['request']['sourceHex'],receivedAt=historical['receivedAt'])
            expected.update(parent=rank[parent],notice=data)
            rank[b] = reported_rank = len(rank)
        elif op == 'check':
            data = frame(raw[b]) if b != 'h599' else historical
            expected.update(rank=rank[b],block=data,budget=1)
        elif op == 'plan':
            plan = row['ticket']
            same([plan['owner'],plan['rank']], [[session,gen,rev],rank[b]], 'fresh plan owner and target')
        elif op == 'publish':
            expected.update(ticket=plan['owner'],budget=1024)
        same(cmd, expected, 'exact selector input: '+label)
        same([row['rank'],row['status']], [reported_rank,status], 'selector result: '+label)
        for att,n in zip(row['attempts'],blocks,strict=True):
            h = int(n.split('h')[1][:3])
            reason = 'recovery comparison' if fault else None if status != 'rejected' else (
                'invalid-note' if deploy == 'funded' else 'shielded input')
            c = captured.pop(label,[]) if n != 'h599' and source(raw[n],h)[2] else []
            attempt(att,raw[n],deploy,'comparison' if revised else 'local',True,session,gen,h,
                    'provider' if fault else 'rejected' if reason else 'ok',reason,fault,c,refs,foreign,donor,
                    clock=historical['receivedAt'] if n == 'h599' else None,revised=revised)
            gen += 1
        same(row['owner'][0:2], [session,gen], 'fresh selector generations')
        expected_rev = rev+int(op in ('receive','policy','check'))
        # Publication updates generation without advancing the notice journal revision.
        same(row['owner'][2],expected_rev,'selector revision progression: '+label)
        rev = expected_rev
        if status == 'published':
            cut = plan['cut']
            installed = installed[:cut-598] + [[rank[n],session,a['generation'],a['receivedAt']] for n,a in zip(blocks,row['attempts'],strict=True)]
            same([row['height'],row['tip'],row['progress'],row['issued']],
                 [598+len(installed),tip(raw[b]),len(blocks),installed], 'publication installed exact owned path')
            outcome_state(row['state'],raw[b],row['height'],FUND if deploy == 'funded' else OVERLAY)
        else:
            same([row[k] for k in ('state','issued','tip','height','work')], [last[k] for k in ('state','issued','tip','height','work')],
                 'private selection work did not install: '+label)
        last = row
        by_label[label] = row
    need(not captured, 'unexpected selector recovery captures')
    return by_label


def check_lane(root, name, prior, actors, refs, foreign, donor):
    lane = root/'lanes'/name
    d, _, _, selector, fs = check_deployment_command(root,lane,name,prior,actors)
    data = {p.stem:p.read_bytes() for p in fs.glob('*.raw') if not p.stem.startswith('v6-')}
    historical = load(fs/'h599.json')
    data['h599'] = hexd(historical['request']['sourceHex'])
    init, *states = rows(lane/'stdout.jsonl')
    revised = name in REVISED
    shielded_evidence(lane, (a for state in states for a in state['attempts']),revised)
    triples = zip(rows(lane/'steps.jsonl'), rows(lane/'requests.jsonl'), states, strict=True)
    captured = capture_rows(lane)
    if selector:
        return check_selection(d,init,triples,captured,data,historical,refs,foreign,donor,revised)
    return check_retained(name,init,triples,captured,data,refs,foreign,donor)


def aggregate(root, l):
    serial, parallel, native, compare = (l[n] for n in ('serial','parallel','native','comparison'))
    for label, *_ in RETAINED:
        for lane in (parallel,native,compare):
            same(lane[label]['observed'], serial[label]['observed'], 'complete serial/parallel/native/comparison state: '+label)
        for a,b in zip(serial[label]['attempts'],parallel[label]['attempts'],strict=True):
            same(a['recovery'],b['recovery'],'exact serial/parallel recovery replay: '+label)
    same(l['funded-selection']['publish-live-h601']['state'],serial['v5-absent']['observed'],
         'full funded H601 selector state contradicts serial H601')
    same(l['funded-selection']['publish-live-h603']['state'],serial['healthy-next']['observed'],
         'selection and retained installed H603 state')
    orig = {r['tip']:r for r in rows(root/'fixtures/overlay/prior-selection.jsonl') if r['status']=='published'}
    for label in ('publish-h603-v7','publish-h604-zero'):
        row = l['selection'][label]
        same(row['state'],orig[row['tip']]['state'],'current overlay publication full state vs prior native origin')
    counterexample = native['native-memo-counterexample']
    same(counterexample['observed'], native['healthy-v6']['observed'], 'native-only route admitted memo inconsistent with authenticated output')
    same(compare['changed-memo']['observed'], compare['v5-absent']['observed'], 'strict comparison kept original H601 parent')
    redjubjub = l['selection']['publish-h604-zero']['attempts'][-1]
    need(len(redjubjub['redjubjub']) == 3 and all(c['accepted'] is True for c in redjubjub['redjubjub']),
         'consequential RedJubjub on accepted greatest-work replacement')
    need(len(redjubjub['sapling']) > 64, 'nonempty local Sapling tree work after authorized RedJubjub')
    return dict(role=ROLE, label='detached reconsumption of scoped current execution, not a new execution',
                completed={n:len(r) for n,r in l.items()},
                recoveryFormats=['absent V5','nonempty V6','nonempty V7'],
                actorSource=RUNTIME,
                caseOutcomes={n:[dict(label=label,status=r['status'],
                                   firstFailures=[a['reason'] for a in r['attempts'] if 'reason' in a])
                                 for label,r in lane.items()] for n,lane in l.items()},
                deployment=['funded-original-from-genesis','legacy-profile-with-explicit-H600-overlay'],
                comparisonControls=list(COMPARISON_FAULTS)+['lie-positive','stale-attempt'],
                scopeLimits={'wrong-generation':'foreign generation wire field is malformed; actual old generation refused before work',
                             'unavailable':'injected failed handoff, no SDK result, provider not semantic refusal',
                             'raw Action controls':'authentication-preserving test-only notes, no block admission claim'},
                stateCoordinates='full observed state, retained handles, source ancestry, publication progress and generation',
                behavioralControl=dict(name='skip-full-local-native-comparison', nativeOnly='accepted', checkedComparison='provider',
                                       stimulus='same raw V6, memo-only native transcript substitution',
                                       status='observed composition counterexample; not a new compiled mutant'))


def verify_revised(root, original=None):
    """Check the corrected workers independently; optionally join prior state observations."""
    prior, actors = check_runtime_tree(root, True)
    for n,arg in (('recovery-worker','recovery-proxy'),('shielded-worker','shielded-proxy')):
        actual = (root/'deployment'/n).read_text()
        expected = '#!/bin/sh\nexec "$NU8_ROUTE_PYTHON" -B "$NU8_ROUTE_DEPLOY/tools/nu8_local_recovery_run.py" '+arg+'\n'
        same(actual,expected,'actual control wrapper: '+n)
    driver = (root/'deployment/tools/nu8_local_recovery_run.py').read_bytes()
    earlier = (root/'deployment/tools/nu8_local_recovery_run_pre_selector.py').read_bytes()
    # The five earlier lanes ran with the first driver; only the unused
    # selector expectation changed before running the separate selector lane.
    needle = b"call('compare-contradiction-h602', 'check', 'blocked'"
    same(driver.count(needle),1,'exact revised selector expectation')
    same(earlier,driver.replace(needle,needle.replace(b"'blocked'",b"'provider'")),
         'driver revision difference limited to selector status expectation')
    refs, foreign, donor = authority(root)
    parallel_counts = {}
    lanes = {n:check_lane(root,n,prior,actors,refs,foreign,donor) for n in REVISED}
    for name,lane in lanes.items():
        for label,row in lane.items():
            charged = [{k:t[k] for k in ('requestBytes','responseBytes','operations','status')} |
                       {'localDiagnosticBytes':t.get('localDiagnosticBytes')}
                       for a in row['attempts'] for t in a.get('parallel',{}).get('tasks',[]) if t['family']=='recovery']
            if charged:
                parallel_counts[f'{name}/{label}'] = charged
    for mode in ('local','comparison'):
        serial = lanes[f'ordered-{mode}-serial']
        parallel = lanes[f'ordered-{mode}-parallel']
        same(list(serial),list(parallel),'serial/parallel ordered case roster')
        for label in serial:
            s,p = serial[label],parallel[label]
            same(s['observed'],p['observed'],'ordered serial/parallel full state: '+label)
            for x,y in zip(s['attempts'],p['attempts'],strict=True):
                same(x.get('recovery'),y.get('recovery'),'ordered serial/parallel recovery results: '+label)
    expected = lanes['ordered-local-serial']['healthy-next']['observed']
    for name in ('revised-native','ordered-comparison-serial'):
        same(lanes[name]['healthy-next']['observed'], expected, 'revised full-state continuation: '+name)
    if original is not None:
        original_serial = list(rows(original/'lanes/serial/stdout.jsonl'))[-1]
        same(lanes['ordered-local-serial']['healthy-next']['observed'],original_serial['observed'],
             'revised and original healthy continuation complete state')
    reference = original/'lanes/selection/stdout.jsonl' if original is not None else root/'fixtures/overlay/prior-selection.jsonl'
    old = {r['tip']:r['state'] for r in rows(reference) if r['status']=='published'}
    for label in ('publish-h603-v7','publish-h604-zero'):
        selected = lanes['revised-selection'][label]
        same(selected['state'],old[selected['tip']],'revised selection complete publication: '+label)
    return dict(actorSource=ORDERED_SOURCE,completed={k:len(v) for k,v in lanes.items()},productionActors=BUILT_WORKERS,
        cases={k:{label:dict(status=r['status'],firstFailure=next(
                    (a['reason'] for a in r['attempts'] if 'reason' in a),None))
                 for label,r in lane.items()} for k,lane in lanes.items()},
        parallelRecoveryBytes=parallel_counts,
        scope='fresh ordered-gate production executions over original deployed regtest ancestry; shielded fault is a transmitted receipt control',
        attribution={'unavailable':'request offered to a reached interposer; SDK not executed; no stdout handed to Lean',
                     'local':'local diagnostics are not native bytes',
                     'prior':'pre-fix accounting preserved verbatim as historical data'})


def verify(root, sealed=True):
    if sealed:
        m = load(root/'manifest.json')
        same([m['role'],m['schemaVersion'],m['siblings']], [ROLE,1,[]], 'standalone component identity')
        same(files(root),m['files'],'capsule content seal')
    prior, actors = check_runtime_tree(root)
    probe = check_probe(root, actors)
    refs, foreign, donor = authority(root)
    lanes = {n: check_lane(root,n,prior,actors,refs,foreign,donor) for n in LANES}
    return aggregate(root,lanes) | {'rawActionControls':probe,
        'residual': ['native shielded proofs and remaining providers','pinned SDK DiversifyHash and NoteCommit are shared comparison components',
                     'supplied historical receipts and configured deployment','logical proof/private audit role separate','not whole-pair qualification']}


def rehashed_control(root, case='local-rho-rehashed'):
    with tempfile.TemporaryDirectory() as work:
        copy = Path(work)/'changed'
        shutil.copytree(root, copy)
        if case == 'local-rho-rehashed':
            p = copy/'lanes/serial/stdout.jsonl'
            records = list(rows(p))
            note, *_ = records[-2]['attempts'][0]['recovery'][0]['response']['outputs']
            note['rho'] = '00'*32
            p.write_bytes(b''.join(wire(r) for r in records))
            diagnostic = 'ordered local action span/index/nullifier'
        elif case == 'published-parent':
            p = copy/'lanes/funded-selection/stdout.jsonl'
            records = list(rows(p))
            start = next(i for i,r in enumerate(records) if r['status']=='published' and r['height']==601)
            stop = next(i for i,r in enumerate(records) if r['status']=='published' and r['height']==603)
            for row in records[start:stop]:
                entries = row['state']['entries']
                original = next(e for e in entries if e['payload'].get('value')==83333351)
                original['payload']['value'] += 1
            p.write_bytes(b''.join(wire(r) for r in records))
            diagnostic = 'full funded H601 selector state contradicts serial H601'
        else:
            p = copy/'lanes/serial/command.json'
            record = load(p)
            if case == 'actual-argv':
                record['realArgv'][record['realArgv'].index('--local-recovery')] = '--compare-recovery'
                diagnostic = 'actual process argv contradicts selected launch: serial'
            elif case == 'actual-provider-path':
                index = record['argv'].index('@native')
                record['realArgv'][index] = str(PurePosixPath(record['realArgv'][index]).with_name('foreign-provider'))
                diagnostic = 'actual process argv contradicts selected launch: serial'
            elif case == 'actual-cwd':
                record['cwd'] = str(PurePosixPath(record['cwd']).with_name('other-deployment'))
                diagnostic = 'actual process cwd contradicts selected deployment: serial'
            elif case == 'actual-environment':
                record['environment']['NU8_RED_JUBJUB_NATIVE'] += '-substitute'
                diagnostic = 'actual process environment contradicts selected launch: serial'
            else:
                raise ValueError('unknown rehashed control: '+case)
            emit(p,record)
        m = load(copy/'manifest.json')
        m['files'][p.relative_to(copy).as_posix()] = identity(p)
        emit(copy/'manifest.json',m)
        try:
            verify(copy)
        except ValueError as e:
            same(str(e),diagnostic,'rehashed control must reach intended ordinary semantic check')
            return dict(name=case,status='semantic rejection by ordinary reader',diagnostic=str(e))
        raise ValueError('ordinary semantic reader accepted rehashed '+case)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('bundle', type=lambda s: Path(s).resolve())
    p.add_argument('--controls', action='store_true')
    p.add_argument('--before-sealing', action='store_true')
    p.add_argument('--revised', action='store_true')
    a = p.parse_args()
    out = verify_revised(a.bundle) if a.revised else verify(a.bundle,sealed=not a.before_sealing)
    if a.controls:
        out['rehashedControl'] = rehashed_control(a.bundle)
    print(json.dumps(out,sort_keys=True))


if __name__ == '__main__':
    main()
