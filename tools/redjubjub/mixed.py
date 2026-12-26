"""Produce or reconsume two independent installed NU7 sessions with a shared H428 parent."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import mixed_plan as p
import mixed_trace
from mixed_plan import require, same, wire, identity, frame, rows, receipts, sapling

NATIVE = ['native', '--primitives', '--profile', 'profile.json', '--prefix-index', 'checkpoint-index.jsonl']
ACTOR = ['redjubjub_history', 'sha', 'blake', '--local-redjubjub', 'initialize.jsonl', '--note-tree', 'native']
DEFAULT = '9d1ed339e79670afb13d8b95b6b85fd75715f2f48ba446ef331180c64dbcfce8'
WORKER = '9ed5eae4888baea0fbb5346e3c9debb959855d403fe313f628f74e42ca71d6b5'
ZEBRA = '534549fe6b4c851b4785515fd03380cbea9e1a23'
AGREED = dict(status='ok', completionEqual=True, headerEqual=True, stateEqual=True)


def project(row, keys):
    return {k: row[k] for k in keys}


def launch(data, label, command, programs, requests):
    paths = [data/(label + '.' + channel + '.raw') for channel in ('stdin','stdout','stderr')]
    with paths[0].open('xb') as sent:
        sent.writelines(map(wire, requests))
    actors = {k: identity(programs[k]) for k in command if k in programs}
    with paths[0].open('rb') as sent, paths[1].open('xb') as got, paths[2].open('xb') as err:
        proc = subprocess.run([programs.get(arg,arg) for arg in command], stdin=sent, stdout=got, stderr=err,
                              cwd=data, timeout=600, check=True)
    same({k:identity(programs[k]) for k in actors}, actors, label + ': actor changed during launch')
    (data/(label+'.launch.json')).write_bytes(wire(dict(argv=command, programs=actors, exit=proc.returncode,
        streams={path.name:identity(path) for path in paths})))


def exchange(data, label, command, programs, requests):
    paths = [data/(label + '.' + channel + '.raw') for channel in ('stdin','stdout','stderr')]
    measured = frame((data/(label+'.launch.json')).read_bytes())
    expected = dict(argv=command, programs={k: programs[k] for k in command if k in programs}, exit=0,
                    streams={path.name:identity(path) for path in paths})
    same(measured, expected, label + ': actor, invocation or output changed')
    require(not paths[2].stat().st_size, label + ': unexpected diagnostics')
    for i,(got,sent) in enumerate(zip(rows(paths[0]),requests,strict=True)):
        same(got,sent,f'{label} frame {i}: input schedule')
    return rows(paths[1])


def source(item, profile):
    expected = p.bundle(item, profile)
    row = sapling(receipts(item))
    same(project(row['job'],expected.job),expected.job,'Sapling original job')
    same(row['saplingAuthorization'],expected.observation,'Sapling original batch')
    obs = expected.observation
    same([row[k] for k in ('ok','code','proofs','spendSignatures','bindingSignatures')],
         [True,'ok',len(obs['spends'])+len(obs['outputs']),len(obs['spends']),1],'Sapling native counts')
    return dict(job=row['job'], **project(obs,('sighash','bindingKey','bindingSignature')),
                spends=[dict(index=i,**project(s,('rk','signature'))) for i,s in enumerate(obs['spends'])])


def read_native(data, programs, prefix, tips, profile):
    plan = list(p.native_plan(prefix,tips,profile))
    stream = exchange(data,'native',NATIVE,programs,p.native_frames(plan))
    hello = next(stream)
    same([hello[k] for k in ('schemaVersion','outcome','profileId','profileSha256','sourcePin')],
         [2,'ok','configured-regtest-nu7',p.PINS['profile.json'],ZEBRA],'native profile')
    native = {}
    for label,item,jobs in plan:
        projection,reply = next(stream),next(stream)
        same([projection['outcome'],projection['block']['rawSha256'],projection['block']['hash'],reply['outcome']],
             ['ok',jobs[0]['rawSha256'],jobs[0]['blockHash'],'ok'],label+': native projection')
        answer = reply['receipts']
        if '-' not in label:
            expected = receipts(item) if label in tips else [sapling(receipts(item))]
            same(answer,expected,label+': original receipt comparison')
        else:
            key,role = label.split('-')
            good = receipts(tips[key])
            end = good.index(sapling(good))
            same(answer[:-1],[dict(r,job=job) for r,job in zip(good[:end],jobs[:end],strict=True)],
                 label+': unrelated refusal before Sapling')
            failure = answer[-1]
            same([failure[k] for k in ('job','ok','code','saplingFailure','proofs','spendSignatures','bindingSignatures')],
                 [jobs[end],False,'sapling','batch',0,0,0],label+': wrong native failure')
            require('saplingAuthorization' not in failure,label+': failed item claiming authorization')
            changed = p.bundle(item,profile).observation
            original = sapling(good)['saplingAuthorization']
            sig = changed['spends'][0]['signature'] if role=='spend' else changed['bindingSignature']
            require(int.from_bytes(bytes.fromhex(sig)[32:],'little') >= 2**255 and changed['sighash']==original['sighash'],
                    label+': control did not isolate an invalid scalar at the original digest')
        native[label] = answer
    require(next(stream,None) is None,'extra native result')
    return native


def advance(before, baseline, item, consensus):
    height = baseline['installed']['height']
    tree = before['saplingTree']
    txs = baseline['block']['transactions']
    balance = before['saplingValueBalance'] - sum(tx['saplingBalance'] for tx in txs)
    if height >= consensus['activations']['sapling']:
        app, = [r for r in receipts(item) if r['job']['kind']==7]
        same(app['job']['saplingFrontier'],tree['frontier'],'wrong prior Sapling frontier')
        tree = dict(active=True,root=app['saplingRoot'],frontier=app['saplingFrontier'],
                    leafCount=tree['leafCount'] + sum(len(tx['saplingCommitments']) for tx in txs))
    expected = dict(baseline['installed'],profile='configured-regtest-nu7',profileSha256=p.PINS['profile.json'])
    same(expected.get('saplingValueBalance',balance),balance,'Sapling value delta')
    return dict(expected,saplingValueBalance=balance,saplingTree=tree)


def expected_failure(label, ordinal):
    if label in p.HINTS:
        return 'provider','redjubjub-discrepancy',dict(txIndex=ordinal)
    if label in p.ASSOCIATION:
        return 'association','redjubjub',None
    if label == 'false-refusal':
        return 'provider','redjubjub-native-item',dict(txIndex=ordinal)
    kind = 'signature-invalid' if label.startswith('invalid-') else 'disagreement'
    role = label.rsplit('-',1)[1]
    return kind,role,dict(txIndex=ordinal,spend=0 if role=='spend' else None)


def gate_inputs(tips,profile):
    for key,tip in tips.items():
        for role in ('good',*p.ROLES):
            item = p.deepcopy(tip) if role=='good' else p.changed(tip,profile,role)
            item['request']['id'] = key+'-'+role
            sapling(receipts(item))['saplingAuthorization'] = p.bundle(item,profile).observation
            yield item


def gate(data, *, run=False):
    """Pristine vs weakened gates, over matching synthetic reports, before downstream header checks."""
    _,tips = p.originals(data)
    profile = (data/'profile.json').read_bytes()
    source_path = Path(__file__).with_name('Mixed.lean')
    cmd = ['lake','env','lean','--run','../tools/redjubjub/Mixed.lean']
    sent = b''.join(map(wire,gate_inputs(tips,profile)))
    out = data/'gate.stdout.raw'
    if run:
        result = subprocess.run(cmd,cwd=source_path.parents[2]/'lean',input=sent,capture_output=True,timeout=90)
        if result.returncode:
            sys.stderr.buffer.write(result.stdout+result.stderr)
            result.check_returncode()
        require(not result.stderr,'gate diagnostics')
        out.write_bytes(result.stdout)
        (data/'gate.stdin.raw').write_bytes(sent)
        (data/'gate.launch.json').write_bytes(wire(dict(command=cmd,source=identity(source_path),exit=result.returncode,
                                                       stdout=identity(out),stdin=identity(data/'gate.stdin.raw'))))
    same(frame((data/'gate.launch.json').read_bytes()),dict(command=cmd,source=identity(source_path),exit=0,
        stdout=identity(out),stdin=identity(data/'gate.stdin.raw')),'gate launch observations')
    require((data/'gate.stdin.raw').read_bytes()==sent,'gate inputs must follow original signatures')
    expected = [dict(id=key+'-'+role,original=role=='good',compared=True,ignoreLocal=True,omitBinding=role!='spend',
                     binding=role!='binding',constantKey=False) for key in p.FORKS for role in ('good',*p.ROLES)]
    same(list(rows(out)),expected,'omitted binding, ignored local verifier or constant key did not separate')
    return len(expected)


def read(data):
    prefix,tips = p.originals(data)
    profile = (data/'profile.json').read_bytes()
    same(p.digest(data/'default.stdout.raw'),DEFAULT,'original reference prefix')
    programs = frame((data/'programs.json').read_bytes())
    same(programs['redjubjub_history']['sha256'],WORKER,'standalone worker')
    native = read_native(data,programs,prefix,tips,profile)
    consensus = frame(profile)['consensus']
    runs = {key:exchange(data,key,ACTOR,programs,p.fork_frames(key,prefix,tips,profile,native)) for key in p.FORKS}
    references = rows(data/'default.stdout.raw')
    issued = rows(data/'issued-states.jsonl')
    init = next(references)
    same(init,next(issued),'issued genesis')
    g = consensus['genesis']
    state = dict(init['installed'],saplingValueBalance=0,saplingTree=dict(active=False,leafCount=0,
                 root=g['emptySaplingRoot'],frontier=g['emptySaplingFrontier']))
    modern = init['modern']
    for stream in runs.values():
        same(next(stream),dict(init,installed=state,saplingSignatureMode='local-redjubjub'),'initial installed state')
    sites = {}
    for h,item in enumerate(prefix,1):
        baseline = next(references)
        same(dict(id=item['request']['id'],**project(baseline,('before','status','installed','modern'))),next(issued),
             f'H{h}: authenticated prefix')
        child = advance(state,baseline,item,consensus)
        checks = [source(item,profile)] if h in p.PREFIX else []
        if checks:
            sites[h] = [checks[0]['job']['txIndex'],sapling(receipts(item))['saplingAuthorization']['format']]
        for stream in runs.values():
            got = next(stream)
            expected = dict(request=item['request'],receivedAt=item['receivedAt'],status='ok',before=state,installed=child,
                            modern=baseline['modern'],preparedJobs=[r['job'] for r in receipts(item)],
                            redJubjub=checks,pureFinish=AGREED,saplingSignatureMode='local-redjubjub',block=baseline['block'])
            same(project(got,expected),expected,f'H{h}: original projection, signature rows or publication')
            mixed_trace.check(got,item,checks)
        state,modern = child,baseline['modern']
    require(state['height']==428,'wrong fork height')
    results = {}
    for key,stream in runs.items():
        tip = tips[key]
        expected = source(tip,profile)
        obs = sapling(receipts(tip))['saplingAuthorization']
        same([obs['format'],len(obs['spends']),len(obs['outputs'])],[int(key[1]),1,2],key+': original scope')
        require(obs['outputs'][0]!=obs['outputs'][1],key+': indistinguishable Outputs')
        baseline = next(references) if key=='v6' else frame((data/'v5-baseline.json').read_bytes())
        child = advance(state,baseline,tip,consensus)
        child_modern = dict(baseline['modern'],profileSha256=p.PINS['profile.json'])
        outcomes = []
        for got,(label,item) in zip(stream,p.attempts(key,tips,profile,native),strict=True):
            request = dict(item['request'],id=f'{key}-{label}',job=429+len(outcomes))
            common = dict(before=state,request=request,receivedAt=item['receivedAt'],saplingSignatureMode='local-redjubjub',
                          provider='lean-staged',preparedJobs=[r['job'] for r in receipts(p.changed(tip,profile,label.rsplit('-',1)[-1])
                          if label.startswith(('invalid-','false-success-')) else tip)])
            same(project(got,common),common,f'{key}-{label}: prepared context or parent')
            if label == 'continue':
                mixed_trace.check(got,dict(item,request=request),[expected])
                verdict = dict(status='ok',installed=child,modern=child_modern,pureFinish=AGREED,redJubjub=[expected],
                               **project(baseline,('block','combined','occurrences','authorizationRoot','transactionRoot')))
            else:
                kind,code,detail = expected_failure(label,expected['job']['txIndex'])
                verdict = dict(status='refused',installed=state,modern=modern,retained=True,kind=kind,code=code,detail=detail,
                               pureFinish=dict(status='staged-refused'))
                require('block' not in got and 'occurrences' not in got,key+': refusal published success')
                verdict.update(redJubjub=[],saplingTrace=[],noteTreeTrace=[],historyTrace=[],saplingTreeTrace=[])
            same(project(got,verdict),verdict,f'{key}-{label}: wrong decision, signature site or publication')
            outcomes.append([label,got['status'],got.get('kind'),got.get('code')])
        results[key]=dict(parent=state['tip'],tip=child['tip'],outcomes=outcomes)
    require(results['v5']['tip']!=results['v6']['tip'],'collapsed sibling cases')
    return dict(prefixSites=sites,forks=results,gateCases=gate(data))


def produce(args):
    data = args.data.resolve()
    programs = dict(native=args.native.resolve(),redjubjub_history=args.actor.resolve(),
                    sha=args.hashes.resolve()/'sha256-batch',blake=args.hashes.resolve()/'blake2b256-batch')
    measured = {k:identity(path) for k,path in programs.items()}
    same(measured['redjubjub_history']['sha256'],WORKER,'expected the original actor, not a later rebuild')
    if args.resume:
        same(frame((data/'programs.json').read_bytes()),measured,'changed executable selection')
    else:
        data.mkdir()
        for name in (*p.PINS,'default.stdout.raw'):
            shutil.copyfile(args.history/name,data/name)
        for name,(origin,pin,_) in p.SLICES.items():
            same(p.digest(args.siblings/origin),pin,'older source: '+origin)
            with (args.siblings/origin).open('rb') as stream:
                for line in stream:
                    last = line
            (data/name).write_bytes(last)
        (data/'programs.json').write_bytes(wire(measured))
    prefix,tips = p.originals(data)
    profile = (data/'profile.json').read_bytes()
    if not (data/'native.launch.json').exists():
        launch(data,'native',NATIVE,programs,p.native_frames(p.native_plan(prefix,tips,profile)))
    native = read_native(data,measured,prefix,tips,profile)
    for key in p.FORKS:
        if not (data/(key+'.launch.json')).exists():
            launch(data,key,ACTOR,programs,p.fork_frames(key,prefix,tips,profile,native))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_subparsers(dest='operation',required=True)
    run = action.add_parser('run')
    for arg in ('history','siblings','actor','native','hashes'):
        run.add_argument('--'+arg,type=Path,required=True)
    run.add_argument('--resume',action='store_true',help='reuse previously completed launches with identical actors')
    for command in (run,action.add_parser('read'),action.add_parser('gates')):
        command.add_argument('data',type=Path)
    args = parser.parse_args()
    if args.operation=='run':
        produce(args)
    if args.operation in ('run','gates'):
        gate(args.data,run=True)
    if args.operation!='gates':
        print(json.dumps(read(args.data),sort_keys=True))
