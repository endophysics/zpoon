"""Private audit and optional adjacent-checkout ShieldedState consumer."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from lean_artifacts import module_files
from lean_header import read_header
from mutation_module_closure import Closure
from observations import canonical_hash
from review_transport import archive_files, require, digest
from v7_digest_json import encoded

ROOTS = ['Tests.NU8PolicyDependencies', 'Tests.NU8PolicySelection', 'Tests.NU8PolicyLimits', 'Tests.NU8PolicySigops']
OWNER = 'Zcash.Experimental.NU8.ShieldedState.'
STATE = 'lean/Zcash/Experimental/NU8/ShieldedState'
JOIN = 'tests/nu8-policy/Joined.lean'
FIXTURES = ('r-coinbase','r-mixed-v5-v7-v6','r-signed-single')


def order(directory):
    ordered = []
    def visit(name):
        if name in ordered:
            return
        source = directory/(name+'.lean')
        require(source.is_file() and source.resolve() == source, 'missing direct state source: '+name)
        for entry in read_header(source.read_text()).imports:
            if entry.module.startswith(OWNER):
                visit(entry.module.removeprefix(OWNER))
        ordered.append(name)
    visit('Proofs')
    return ordered


def extensions(root, state):
    imports = [entry.module for name in order(state)
               for entry in read_header((state/(name+'.lean')).read_text()).imports
               if entry.module.startswith('Zcash.') and not entry.module.startswith(OWNER)]
    existing = set(Closure(root, ROOTS, None).order)
    return [module for module in Closure(root,imports,None).order if module not in existing]


def requests(rows):
    by_id = {i:q for i,_,q,_ in rows}
    return b''.join(encoded(by_id[i]) for i in FIXTURES)


def compile_join(root, issued, directory, rows, lean, env):
    extra = directory/'state'
    extra.mkdir()
    for name in order(issued/STATE):
        shutil.copyfile(issued/STATE/(name+'.lean'), extra/(name+'.lean'))
    payload = directory/'join.jsonl'
    payload.write_bytes(requests(rows))
    env = dict(env, ZPOON_POLICY_JOIN_REQUESTS=str(payload))
    # Lean chooses one search root per top-level namespace. Use a single
    # fresh copy of the exact audit companions, never a fallback LEAN_PATH.
    packages = directory/'candidate'
    packages.mkdir()
    baseline = Path(env['LEAN_PATH'])
    imported = []
    for module in Closure(root, ROOTS, None).order:
        for path in module_files(Path(Closure.relative(module)).with_suffix('.olean')).values():
            target = packages/path
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(baseline/path,target)
            imported.append(target)
    env['LEAN_PATH'] = str(packages)
    with (directory/'joined.stdout').open('xb') as stream:
        for module in extensions(root,extra) + [OWNER+n for n in order(extra)]:
            rel = Closure.relative(module)
            target = packages/rel
            target.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(extra/target.name if module.startswith(OWNER) else root/'lean'/rel,target)
            subprocess.run([lean,'-R',packages,'-o',target.with_suffix('.olean'),target], cwd=root/'lean',
                           stdout=stream,stderr=subprocess.STDOUT,env=env,check=True,timeout=140)
        subprocess.run([lean,'-R',root/'tests/nu8-policy',root/JOIN],cwd=root/'lean',env=env,
                       stdout=stream,stderr=subprocess.STDOUT,check=True,timeout=140)
    log = directory/'joined.stdout'
    log.write_bytes(log.read_bytes().replace(str(directory).encode(),b'<proofs>')
                    .replace(str(root).encode(),b'<source>'))
    for target in imported:
        require(digest(target)==digest(baseline/target.relative_to(packages)), 'changed joined companion')
        target.unlink()


def run(root, directory, rows, tools, state, retained=None):
    directory.mkdir()
    modules = directory/'modules'
    if retained is None:
        with tempfile.TemporaryDirectory() as tmp:
            c = Closure(root, ROOTS, Path(tmp).resolve()/'compiled')
            c.retain(c.directory,modules,c.order,c.inventory)
    else:
        shutil.copytree(retained,modules,symlinks=True)
    c = Closure(root,ROOTS,None)
    c.verify_retained(modules,c.order,compiler=tools['lean'],sysroot=tools['sysroot'])
    env = {k:v for k,v in os.environ.items() if k not in ('LEAN_SYSROOT','LEAN_SRC_PATH')}
    env['LEAN_PATH'] = str(modules)
    lean = Path(subprocess.check_output(['lean','--print-prefix'],cwd=root/'lean',text=True).strip())/'bin/lean'
    require(digest(lean)==tools['lean'], 'compiler changed')
    for name, source in [('audit','lean/Tests/NU8PolicyDependencies.lean'),
                         ('downstream','examples/downstream/NU8Policy.lean')]:
        with (directory/(name+'.stdout')).open('xb') as stream:
            subprocess.run([lean,'-R', (root/source).parent, root/source],cwd=root/'lean',env=env,
                           check=True,stdout=stream,stderr=subprocess.STDOUT,timeout=240)
    compile_join(root,state,directory,rows,lean,env)
    return verify(root,directory,rows,tools)


def verify(root, directory, rows, tools):
    require({p.name for p in directory.iterdir()} == {'modules','state','candidate','audit.stdout',
            'downstream.stdout','joined.stdout','join.jsonl'}, 'wrong proof selection')
    c = Closure(root,ROOTS,None)
    c.verify_retained(directory/'modules',c.order,compiler=tools['lean'],sysroot=tools['sysroot'])
    titles = (directory/'audit.stdout').read_text()
    require(not (directory/'downstream.stdout').read_bytes() and 'error:' not in titles, 'failed policy consumer')
    for decl in ['select_iff','admit_iff','metadataAllowed_iff','checkLimits_iff','timing_iff',
                 'Ready.original','prepareState_sound','preflight_iff','submit_sound','staged_sound',
                 'PreparedFrom.original','Completed.resources','Completed.generation','attempt_retained']:
        require(titles.count('nu8-policy: audited Zcash.Experimental.NU8.Policy.'+decl+':') == 1,
                'absent or duplicate declaration audit '+decl)
    policy = 'Zcash.Experimental.NU8.Policy.'
    probe = 'Zcash.Runtime.NU8PolicyProbe.run'
    for root_name, relation, deps in [
        (probe, 'uses', ['Zcash.Runtime.NU8PolicyProviders.collect','Zcash.Runtime.V7PQ.drive',
                         'Zcash.Runtime.V7LegacyProbe.collect',policy+'resolve',policy+'finish',policy+'retain']),
        (policy+'preflight','independent of',['Zcash.Experimental.NU8.Authorization.submit',
                                           'Zcash.Runtime.V7PQ.drive','Zcash.Runtime.V7LegacyProbe.collect']),
        (policy+'Conditions','independent of',[policy+k for k in ('preflight','admit','timing','charge')]),
        (policy+'PreparedFrom.original','uses',['Zcash.Experimental.NU8.Block.Resolver.original_index']),
        (policy+'Completed.resources','uses',['Zcash.Experimental.NU8.Authorization.PQ.interval_cost',
                                            policy+'charge_dynamic_256'])]:
        for dep in deps:
            require(titles.splitlines().count(f'nu8-policy: {root_name} {relation} {dep}')==1,
                    'missing or repeated dependency audit '+dep)
    for decl in ['Conditions','Selected','Ready','Completed','preflight','resolve','charge','finish','staged']:
        prefix = 'structure ' if decl in ('Ready','Conditions','Completed') else 'def '
        require(any(line.startswith(prefix+'Zcash.Experimental.NU8.Policy.'+decl+' ')
                    for line in titles.splitlines()), 'missing expanded type or definition '+decl)
    require((directory/'join.jsonl').read_bytes()==requests(rows),'foreign joined controls')
    state = directory/'state'
    modules = order(state)
    require(archive_files(state)=={n+'.lean' for n in modules}, 'unbound state source')
    candidate = directory/'candidate'
    files = set()
    for module in extensions(root,state) + [OWNER+n for n in modules]:
        rel = Path(Closure.relative(module))
        files.add(str(rel))
        source = state/rel.name if module.startswith(OWNER) else root/'lean'/rel
        require(digest(candidate/rel)==digest(source),'candidate source substitution')
        files.update(str(f) for f in module_files(rel.with_suffix('.olean')).values())
    require(archive_files(candidate)==files, 'unbound state companions')
    out = (directory/'joined.stdout').read_text()
    require('error:' not in out and 'sorryAx' not in out and
            out.count("Tests.JoinedPolicy.joined' depends on axioms: [propext, Classical.choice, Quot.sound]")==1,
            'unproved or failed joined consumer')
    lengths = {i:len(e['versions']) for i,_,_,e in rows if i in FIXTURES}
    require([line for line in out.splitlines() if line.startswith('joined ')] == [
        f'joined {i} rows={lengths[i]} epoch=refused history=refused pool=refused frontier=refused'
        for i in FIXTURES], 'wrong state observations')
    return {'state':{n:digest(state/(n+'.lean')) for n in modules},
            'stateBuild':canonical_hash({k:digest(candidate/k) for k in sorted(files)}),
            'privateBuild':digest(directory/'modules/inventory.json'), 'audit':digest(directory/'audit.stdout'),
            'joined':digest(directory/'joined.stdout'), 'modules':len(c.order)}
