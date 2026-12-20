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
FIXTURES = ('r-coinbase','r-mixed-v5-v7-v6','r-signed-single','j-mixed-events','j-late-20001')
# State preparation owner revision 9faba530; bind the reviewed sources rather
# than accepting any self-consistent set of supplied sources and companions.
STATE_SOURCES = {
    'EventExec': '2c29459ef3a2a6b4b75fc88f33da485ff4682f7cd024deaa378e4ea257b664f0',
    'EventProofs': '14d15ca719f466f70837c1dce10cf188c65d233b08b803388010b0becd7bedd3',
    'EventSpec': '6cc9f7fa7753b86c90fc14acaf6da6479f6c1ab5098a76d21185489a657bc2ce',
    'Exec': '880562d7c2baafacd36c54cef9f7f59828d3a5696d8b0d1c0fb22287953f20dd',
    'InventoryExec': '838f3f4737c4b923dd30d06a28dd0f345307ef2a07892276f422ec4ae0c6fbed',
    'InventoryHistory': '0f680df2394603f6b526317d2afee94e97fdd94832f037e85f3216d461c7456d',
    'InventoryProofs': '250dc9129e072896698e5a95bd9cb81662ad3287b3b15ed68777c074d7a3a0e2',
    'Proofs': '80d46ed1c41dbeb3a26b39e11f0babbbd5399817b4956a9fe11524eb982f7d94',
    'Spec': '0cb5830a5deb0d4e705f942f99c6c8b4084571c30714313c6d32fc46f093f560',
    'TreeExec': 'd5d2885af79608579b32bb6d036c699ecbe2ce67949cb6116ac5c14fefbf1d3f',
    'TreeProofs': '0c5567f80edbe2db189dd722084c5ef53c31707c91f6f8896e65f45ebfbdd782',
    'Types': '3bdb65d50421abc7ae90e4d32555affd94f501bc878f1cc09060590fca3264ab',
}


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
    selected = [(i, q) for i, _, q, _ in rows if i in FIXTURES]
    require(len(selected) == len(FIXTURES) and {i for i, _ in selected} == set(FIXTURES),
            'missing or duplicate joined fixtures')
    by_id = dict(selected)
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
                 'Ready.original_pq_script_size','Completed.legacyCoveredTiming','Completed.pqCoveredTiming',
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
        (policy+'Ready.original_pq_script_size','uses',[policy+'admitted_pq_script_size',
            'Zcash.Transaction.V7.Transparent.site_auth_original_bytes']),
        ('Zcash.Experimental.NU8.Authorization.PQ.oversized_first','uses',[
            'Zcash.Experimental.NU8.Authorization.PQ.oversized_replay']),
        *[(policy+'Completed.'+kind+'CoveredTiming','uses',
           [policy+'PreparedFrom.original',policy+'charge_row',policy+'transparent_site_index',
            policy+kind+'_jobsFor_site',policy+'txLockTime',policy+'Eligible'])
          for kind in ('legacy','pq')],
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
    require({n:digest(state/(n+'.lean')) for n in modules} == STATE_SOURCES,
            'foreign state source identity')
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
            all(out.count(f"Tests.JoinedPolicy.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]") == 1
                for name in ('joined', 'joined_completed', 'joined_completed_limit')),
            'unproved or failed joined consumer')
    original = {'r-coinbase': 1, 'r-mixed-v5-v7-v6': 3, 'r-signed-single': 2}
    expected = [f'joined {i} rows={count} epoch=refused history=refused pool=refused frontier=refused'
                for i, count in original.items()]
    expected += [
        f'joined {i} rows=4 commitments=2,2,3 fields=matched activation=prior-history retained=nonempty '
        f'completion={"refused" if i == "j-late-20001" else "ok"} '
        'epoch=refused history=refused pool=refused frontier=refused '
        'anchor=refused omission=refused order=refused'
        for i in FIXTURES if i.startswith('j-')]
    require([line for line in out.splitlines() if line.startswith('joined ')] == expected,
            'wrong state observations')
    return {'state':{n:digest(state/(n+'.lean')) for n in modules},
            'stateBuild':canonical_hash({k:digest(candidate/k) for k in sorted(files)}),
            'privateBuild':digest(directory/'modules/inventory.json'), 'audit':digest(directory/'audit.stdout'),
            'joined':digest(directory/'joined.stdout'), 'modules':len(c.order)}
