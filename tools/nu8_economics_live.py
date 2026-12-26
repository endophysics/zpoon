"""Execute two funded sessions on the external NU8 production controller.

This driver only sends switch requests. It has no installation function. The
separate economic comparison runs afterwards on the original raw buffers.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import platform
import re
import shutil
import subprocess

import nu8_economics_cases as cases
from nu8_economics_live_check import INVENTORY, PARENTS, SESSIONS, expected, verify_live
from nu8_economics_qualification import OUT, PRODUCTION, ROOT, digest, encoded, identities, invoke, load, probe, save
from nu8_economics_reconsume import entry, ledger, loads, require, wire
from nu8_economics_review import encode, forbidden

LIVE = OUT/'live'
PROFILE = 'fixtures/nu8-acceptance/configured-regtest-nu8-history.json'
ROLES = ('worker','sha','blake','native','pq','shielded')


def retain(dest, path):
    require(path.is_file() and not path.is_symlink(), 'indirect campaign input: '+path.name)
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(path,dest)


def capture(controller, programs):
    from mutation_module_closure import Closure
    from lean_artifacts import module_files, require_package
    require_package(controller / 'lean')
    modules = load(LIVE/'integration/inventory.json')
    closure = Closure(controller, ['Zcash.Experimental.NU8.Acceptance', 'Zcash.Runtime.NU8AcceptanceProbe'],
                      None, package_audit=True)
    require(modules.keys() == closure.sources.keys(),'incorrect combined audit roots')
    sources = {PROFILE, 'lean/lakefile.toml','lean/lean-toolchain','lean/lake-manifest.json',
               'decisions/modern-conformance.json','profiles/configured-regtest-nu7.json',
               'crates/bonsai-native/Cargo.lock','crates/offline-native/Cargo.lock',
               'tools/nu8_header_provider.py','tools/nu8_transport_exchange.py','tools/nu8_recovery_exchange.py',
               'tools/nu8_acceptance_audit.py','tools/nu8_live_suffix.py','tools/nu8_funded_prefix.py',
               'tools/nu8_funded_prefix_mine.py','tools/nu8_suffix.py'}
    for module, fingerprint in closure.sources.items():
        name = module.replace('.','/')
        source = closure.source_files[module].relative_to(controller).as_posix()
        sources.add(source)
        roles = module_files(controller / 'lean/.lake/build/lib/lean' / (name + '.olean'))
        require(modules[module] == dict(source=fingerprint,artifacts={k:digest(v) for k,v in roles.items()}),
                'combined audit drift: '+module)
        for p in re.findall(r'include_str\s+"([^"]+)"',(controller/source).read_text()):
            sources.add(((controller/source).parent/p).resolve().relative_to(controller).as_posix())
    return dict(sources={p:digest(controller/p) for p in sorted(sources)},
                programs={n:dict(name=p.name,sha256=digest(p),bytes=p.stat().st_size,excluded=True)
                          for n,p in programs.items()})


def retain_tree(path, original_hash):
    require(digest(path) == original_hash, 'wrong mined tree input')
    tree = load(path)
    for row in tree['blocks']:
        row['file'] = Path(row['file']).name
    save(LIVE/'ironwood.json',dict(tree,originalSha256=original_hash,
                                 normalization='Only the original local directory of each block file is omitted.'))


def prepare(controller, qualified, prefix):
    for name in ('initialize.jsonl','advance.jsonl','h599.json'):
        retain(LIVE/'LivePrefix'/name,qualified/'LivePrefix'/name)
    retain(LIVE/'h505.json',prefix/'FundedPrefix/h505.json')
    rows = []
    for h in range(506,600):
        folder = prefix/'FundedPrefixSuccessors'
        path = folder/f'h{h}.json'
        r = load(path)
        state = r['state']['snapshot'][0]['state']
        require(r['status']=='ok' and r['height']==state['height']==h and r['tip']==state['tip'], 'foreign historical result')
        rows.append(dict(height=h,tip=r['tip'],reserve=state['nsmValueBalance'],deferred=state['deferredValueBalance'],
                         raw=(folder/f'h{h}.raw').read_bytes().hex(),reportSha256=digest(path)))
    save(LIVE/'prehistory.json',rows)
    retain(LIVE/'suffix.json',controller/'fixtures/nu8-acceptance/live-suffix.json')
    suffix = load(LIVE/'suffix.json')
    retain(LIVE/'factory.json',qualified/'LiveFixtures/V6/receipts.json')
    retain_tree(qualified/'ShieldedFixtures/live-h602-ironwood.json',suffix['ironwood'])
    require(digest(LIVE/'factory.json')==suffix['v6Receipts'] and
            all(digest(LIVE/'LivePrefix'/k) == v for k,v in suffix['prefix'].items()),'wrong campaign input identities')
    blocks = {}
    for n in PARENTS:
        original = (qualified/'MixedFixtures'/(n+'.raw')).read_bytes()
        require(hashlib.sha256(original).hexdigest()==suffix['cases'][n]['sha256'],'foreign suffix: '+n)
        blocks[n] = dict(sourceHex=original.hex(), receivedAt=suffix['cases'][n]['receivedAt'])
    return blocks


def execute(controller, programs, blocks, origin):
    p = programs
    args = [p['worker'],controller/PROFILE,LIVE/'LivePrefix/initialize.jsonl',LIVE/'LivePrefix/advance.jsonl',
            p['sha'],p['blake'],p['native'],p['pq'],digest(p['pq']),digest(controller/'crates/bonsai-native/Cargo.lock'),p['shielded']]
    folder = LIVE/'Campaign'
    with (folder/(origin+'.stderr')).open('xb') as err, subprocess.Popen(args,cwd=controller,stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,stderr=err) as child:
        def receive(name):
            line = child.stdout.readline()
            require(line.endswith(b'\n'), 'production controller stopped: '+name)
            (folder/(name+'.json')).write_bytes(line)
            r = loads(line)
            print(name,r['status'],r['reason'],r['generation'],flush=True)
            return r
        prev = receive(origin)
        for name,drop,attach in SESSIONS[origin]:
            request = encoded(dict(session=prev['session'],generation=prev['generation'],op='switch',
                                   detach=prev['issued'][:drop],blocks=[blocks[n] for n in attach]))
            (folder/(name+'.request.json')).write_bytes(request)
            child.stdin.write(request)
            child.stdin.flush()
            prev = receive(name)
        child.stdin.close()
        require(not child.stdout.read() and child.wait()==0,'unclean exit: '+origin)
        # Production emits one Bonsai JSON receipt on stderr per PQ spend.
        stderr_size = err.tell()
    return {'origin':origin,'exit':child.returncode,'stderrBytes':stderr_size}


def run(args):
    controller = args.controller.resolve(strict=True)
    programs = {r:getattr(args,r).resolve(strict=True) for r in ROLES}
    blocks = prepare(controller,args.qualified,args.prefix)
    before = capture(controller,programs)
    for path, fingerprint in before['sources'].items():
        if (ROOT/path).is_file() and digest(ROOT/path) == fingerprint:
            continue
        require(not forbidden((controller/path).read_bytes()),'opaque integration overlay: '+path)
        retain(LIVE/'overlay'/path,controller/path)
    (LIVE/'Campaign').mkdir()
    with ThreadPoolExecutor(max_workers=2) as pool:
        receipts = list(pool.map(lambda origin:execute(controller,programs,blocks,origin),SESSIONS))
    after = capture(controller,programs)
    require(before == after,'controller, module, source or provider changed during execution')
    save(LIVE/'identity.json',dict(before=before,after=after,sessions=receipts,host=platform.system()+'-'+platform.machine(),
        revisionBase=invoke(['git','rev-parse','HEAD'],cwd=controller)[0].decode().strip(),
        lean=invoke(['lean','--version'],cwd=controller/'lean')[0].decode().strip(),
        scope='Local production worker with exact effective sources and overlay, not a clean revision claim. Excluded builds and vendor provenance remain conditional.'))


def compare():
    executions,frames = [],{}
    for name, parent in PARENTS.items():
        previous = load(LIVE/'Campaign'/(parent+'.json'))['observed']
        s,balances,reserve = ledger(previous)
        result = load(LIVE/'Campaign'/(name+'.json'))
        block, = load(LIVE/'Campaign'/(name+'.request.json'))['blocks']
        ident = 'joined-'+name
        q = cases.original(ident,result['generation'],s['height']+1,'history',reserve,balances,
                           list(map(entry,previous['entries'])),bytes.fromhex(block['sourceHex']),wire(s['tip']),s['history']['root'])
        framing = cases.block_ref.expected({k:q[k] for k in ('id','job','sourceHex','start','limit','budget','countBudget')}
                                          | {'framingOnly':True})
        frames[name] = [[int(o['format'][1:]),o['span'][1]] for o in framing['occurrences']]
        executions.append((ident,'live',dict(id=ident,request=q,mode='observed',reply=None),expected(name,previous)))
    native = identities()
    observed = probe(executions,PRODUCTION)
    require(identities()==native==load(OUT/'native.json'),'wrong economic probe identities')
    pairs = {}
    for name,(_,_,request,want),result in zip(PARENTS,executions,observed,strict=True):
        require(result['pure']==result['staged']==want,name+': wrong economic verdict: '+str(result['pure'])[:350])
        pairs[name] = dict(input=request,expectation=want,observation=result,spans=frames[name])
    save(LIVE/'economics.json',dict(native=native,cases=pairs))
    print(len(pairs),'separate funded probe comparisons')


def freeze():
    classes = {'live':'funded-execution','live/overlay':'controller-source-overlay',
               'live/integration':'combined-history-proof','live/Campaign':'funded-history-controller',
               'live/LivePrefix':'funded-history-input','components':'profile-and-matcher',
               'paired':'paired-settlement-fault'}
    files, rows = {}, {}
    for folder in ('live','paired','components'):
        for path in sorted((OUT/folder).rglob('*')):
            if not path.is_file():
                continue
            name = path.relative_to(OUT).as_posix()
            kind = classes.get(path.parent.relative_to(OUT).as_posix(),classes[folder])
            if name.startswith('live/overlay/'):
                kind = 'controller-source-overlay'
            if name == 'live/economics.json':
                kind = 'funded-probe'
            files['evidence/'+name] = path.read_bytes()
            rows[name] = {'class':kind,'sha256':digest(path)}
    for path in (*load(LIVE/'identity.json')['before']['sources'],*load(LIVE/'factory.json')['sources']):
        if (ROOT/path).is_file():
            files['source/current/'+path] = (ROOT/path).read_bytes()
    files['evidence/lean.json'] = (OUT/'lean.json').read_bytes()
    result = verify_live(files,{r['name']:r['sha256'] for r in load(OUT/'native.json')},anchored=False)
    print(result)
    inventory = dict(sessions={n:[label for label,_,_ in steps] for n,steps in SESSIONS.items()},
                     economic=list(PARENTS),files=rows)
    with INVENTORY.open('xb') as f:
        f.write(encode(inventory))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command',required=True)
    launch = sub.add_parser('run')
    for arg in ('controller','qualified','prefix',*ROLES):
        launch.add_argument('--'+arg,type=Path,required=True)
    sub.add_parser('compare')
    sub.add_parser('freeze',help='write a new reviewed inventory; never overwrite an existing one')
    args = parser.parse_args()
    if args.command == 'run':
        run(args)
    elif args.command == 'compare':
        compare()
    else:
        freeze()
