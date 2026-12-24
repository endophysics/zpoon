"""Recompute both original reports in memory from the supplied delivery and relocated inputs.
Run from the independently chosen NU8 checkout. No production work or expectation writes.
"""
from measure import q,obs,root
from pack import info,scan,LIMIT
from review_transport import load,require
from pathlib import Path
import sys,statistics,json,hashlib,tarfile
import delivery_check, receipts

if not __debug__: raise RuntimeError('use normal Python assertions')
w=Path(sys.argv[1]).resolve();d=w/'delivery';mount=w/'readback';logs=d/'review-logs'
delivery_check.verify(d)
tracks=('main','nu8');scopes=['source','compiler','mixed','checks'];historical=['blake-retained','sync-runtime-retained','transition-retained']
expected={track+'-'+k for track in tracks for k in scopes}|set(historical)|{'recipes','nu8-activation','nu8-concrete'}
entries=load(d/'index.json')
require(set(entries)==expected,'wrong delivery scope set')
assert {p.name for p in d.glob('*.tar.xz')}=={s+'.tar.xz' for s in expected}
for name,item in entries.items():
    p=d/(name+'.tar.xz');assert item['name']==p.name and item['bytes']<=LIMIT and info(p)=={k:item[k] for k in ('bytes','sha256')}
    if name.endswith('-source'):assert obs.sha256(d/(name+'.inventory.json'))==item['manifestSha256']
    if 'manifest' in item:assert obs.sha256(mount/name/item['manifest'])==item['manifestSha256']


def compare_report(p,obj):
    data=(json.dumps(obj,sort_keys=True,ensure_ascii=True,indent=1)+'\n').encode()
    require(p.read_bytes()==data,'recomputed report differs: '+p.name)


def file(track,label):
    if label.startswith(('build/','audit/')):scope='compiler'
    elif label.startswith(('mixed/','activation/','concrete/')):scope=label.split('/')[0]
    else:scope='checks'
    return mount/(track+'-'+scope)/label


def read(track,label): return load(file(track,label))


current='fresh execution of current changed code'; reused='reuse with checked unchanged dependencies'
prior='original fresh execution';replay='reconsumed original evidence';blocked='unavailable/blocked'
gates=[];identities={};samples={};summary={}
fields=['wallSeconds','selfCpuSeconds','reapedChildCpuSeconds']

def sample(track,ref,row,label=None,roles=None):
    if not all(key in row for key in fields):raise ValueError((ref,list(row)))
    assert all(type(row[k]) in (int,float) and row[k]>=0 for k in fields)
    record=[ref,row.get('sample'),label or row['stage'],*[row[k] for k in fields],row.get('exitCode'),row.get('concurrency'),len(row.get('Built',[])) if 'command' in row else None,roles or row.get('roles')]
    samples.setdefault(track,[]).append(record)


def gate(track,scope,cases,paths,reason,origin=current,status='passed within scope'):
    for path in paths:
        if ':' in path:
            capsule,member=path.split(':',1)
            assert capsule in entries
            if 'manifest' not in entries[capsule]:
                with tarfile.open(d/entries[capsule]['name'],'r|xz') as archive:
                    require(any(m.isfile() and m.name.removeprefix('./').startswith(member) for m in archive),path)
                continue
            target=mount/capsule/member
        elif path.startswith('review-logs/'):target=d/path
        else:target=file(track,path)
        assert target.exists(),(track,path)
    gates.append(dict(track=track,scope=scope,cases=cases,evidence=paths,applicability=reason,origin=origin,status=status))


def time_records(track):
    for kind in scopes[1:]+(['activation'] if track=='nu8' else []):
        base=mount/(track+'-'+kind)
        for p in sorted(base.rglob('stages.jsonl')):
            for i,line in enumerate(p.read_bytes().splitlines()):sample(track,str(p.relative_to(base))+':'+str(i+1),json.loads(line))
        if kind not in ('compiler','checks'):continue
        for folder in ('build','audit','extra','native','native/rust','native/rust-missing-default-component','public','stages','quick','impact','guard','aggregate'):
            for p in sorted((base/folder).glob('*.json')):
                if p.stat().st_size>4_000_000:continue
                row=load(p)
                if not isinstance(row,dict) or not all(k in row for k in fields) or 'stage' not in row:continue
                sample(track,str(p.relative_to(base)),row)
    for gate_name in ('catalog-integrity','lean-integrity','linux'):
        item=gate_name+'/receipt.json';receipt=read(track,item);x=receipt['execution']
        roles=x.get('roles') or q.gate_assessment('linux-supervisor')['roles']
        sample(track,item+'#execution',x,receipt['gate'],roles)
    for k in ['project','history','common','native']+(['activation'] if track=='nu8' else []):
        name=track+'-'+k+'-reader.log';row=json.loads((logs/name).read_bytes().splitlines()[-1]);assert row['sample']==k
        sample(track,'review-logs/'+name,row)


def describe(track):
    get=lambda name:read(track,name)
    identity=get('audit/identity.json');decision=get('audit/decision.json');project=get('build/project.json')
    clean=get('build/clean.json');warm=get('build/warm.json');groups=get('audit/groups.json')
    assert len(groups['groups'])==len(project['modules']) and clean['exitCode']==warm['exitCode']==0
    assert not warm.get('Built') and project['contract']==decision['prior'] and decision['expected']==identity['contractDigest']
    assert decision['delta']==['semantics backlog changed'] and not decision['violations'] and not decision['differences']
    for k in scopes:
        entry=entries[track+'-'+k]['identity'];assert all(entry[n]==identity[n] for n in ('producer','sourceSha256','tree','contractDigest','compiler'))
    baseline=get('impact/baseline-impact.json');providers=get('native/providers.json')
    src=mount/(track+'-source');checks=mount/(track+'-checks');workspace=Path(project['workspace'])
    extra_count=receipts.extra(track,src,checks/'extra')
    quick=receipts.quick_clients(checks,workspace)
    receipts.installed(track,checks,workspace,'path')
    installation=receipts.installed(track,checks,workspace,'git')[0]
    pin=installation['manifest']['packages'][0]['rev']
    receipts.script_launches(src,checks,workspace,groups['programs'],providers['programs']['native'])
    if track=='nu8':receipts.nu8_launches(checks,workspace,groups['programs'],providers['programs']['native'])
    priorSelection=get('audit/prior.json')
    assert (priorSelection['producer'],priorSelection['digest'])==(clean['producer'],project['contract'])
    timeline={}
    for k in ('stages','native','public','guard','aggregate','build','audit','quick','impact'):
        for p in sorted(file(track,k+'/dummy').parent.glob('*.json')):
            if p.stat().st_size>4_000_000:continue
            row=load(p)
            if isinstance(row,dict) and 'startUTC' in row and 'producer' in row:
                timeline.setdefault(row['producer'],[]).append(k+'/'+p.stem)
    identities[track]=dict(selected={k:identity[k] for k in ('producer','tree','sourceSha256','sourcePolicy','contractDigest','vendor','zipFileCount')},
        baseline=dict(revision=clean['producer'],contract=project['contract'],source=baseline['sourceSha256']),installedGitRevision=pin,
        launchHEADs=timeline,compiler=project['compiler'],architecture=project['architecture'],programIndex='compiler:audit/groups.json',
        buildAndOptions='compiler:build/{project,clean}.json; exact compiler/tool hashes, argv, inputs and release in audit/identity.json',
        suppliedRust=dict(revision=providers['producer'],differences=providers['changed'],identities='checks:native/{historical-build,providers}.json',scope='supplied binaries matched original program and producer-input hashes; not built from selected Rust sources'),
        selection='R2 selected the new backlog after builds. HEADs are sampled by the wrapper at exit, not claims of a pristine checkout. Use build/project.json hashes and audit/decision.json, not just HEAD. R1 changed the NU8 guard and registration; Q2 changed the consumer runner. Neither changed any Lean build input. No qualification transfer to future changes.')
    gate(track,'Lean project','%d module groups, %d executables; all library, test, meta, exporter and app targets'%(len(groups['groups']),len(groups['programs'])),['build/project.json','build/clean.json','build/warm.json','audit/groups.json'],'Empty project cache at baseline; actual Lean, profile, lock and Lake inputs match the selected source. Full source/companion trace and module group closure checked locally. Detached mode checks inventory, not excluded executables or oleans.')
    gate(track,'R2 and formal integrity',dict(claims=decision['claims'],declarations=decision['declarations'],exportedModules=decision['modules']),['audit/decision.json','audit/environment.json','audit/policy.json','stages/semantics.stdout.log','stages/docs.json','stages/config.json'],'Current library and separate worker exports, resolved private bodies, premises, axioms, allowed partial loops and substitutions. Exactly one changed gap before digest; explicit selection then non-writing check. Route review in recipes:r2/.')
    gate(track,'external public API','path + installed local Git; each public, Blake2b and Blake2s clients interpreted and linked; positive plus %d negative visibility probes'%(3 if track=='nu8' else 2),['public/path.stdout.log','public/git.stdout.log','public/git.json','quick/reference.json'],'Real isolated macOS runs; Git pins predate R2 prose/selection and, on NU8, removal of the old downstream Python test and its documentation update. Neither touched the runner or installed Lean inputs. Source closure and every resolved edge compared. Not Linux isolation or a remote registry install.')
    gate(track,'concrete recovery, mixed Script and default/local dispatch','Sapling H412, two Ironwood inputs; 478 accepted steps per mode; 483 native, 494 local, 483 ordinary attempts; 4 traps; 11 controls',['native/ironwood-captured.stdout.log','native/ironwood-captured-second.stdout.log','mixed/observed.json','mixed/launches.json','mixed/programs.json'],'Current Lean apps, supplied Rust backends, original configured inputs. Poisoned digest refusals followed by healthy continuation. No public-origin assumption discharged.')
    gate(track,'original Script V1, effective V2, V3, V4',get('native/original-script/observations.json')['summary'],['native/original-script/observations.json','native/original-script/reference.jsonl','native/original-script/provider.jsonl','native/original-script/actor.stdout.log'],'Current reference, ordered primitive calls and original-byte actor responses including retired contexts; not a new instrumented Zebra comparison.')
    gate(track,'Script VM through V5 and V6',get('native/script/cases.json')['executions'],['native/script/cases.json','native/script/input.jsonl','native/script/probe.stdout.log'],'Current probe and reference schedule with supplied native primitive provider. Mixed consumer is a separate observation.')
    for name in ('catalog-integrity','lean-integrity','linux','extra'):
        path=name+('/executions.json' if name=='extra' else '/receipt.json')
        receipt={'executions':extra_count} if name=='extra' else get(path)
        if name!='extra':require(receipt['status']=='passed' and receipt['executions']>0, 'not a passed gate: '+name)
        gate(track,{'catalog-integrity':'catalog, source and case-identity controls','lean-integrity':'private/integrity and semantic faults','linux':'Linux whole-process supervision','extra':'duplicate/escaped/nested JSON keys, companion loss, stale private identity and scoped controls'}[name],receipt['executions'],[path],{'catalog-integrity':'Mandatory module, discovery and execution identities; no count-only substitution.','lean-integrity':'All registered intended mutations with pristine baseline, not just failure exit codes.','linux':'Linux x86_64 supervisor only; checked local test/script identities.','extra':'Focused controls using qualification discovery. Not a complete domain gate.'}[name])
    gate(track,'infrastructure classifications','pristine success; missing tool: infrastructure; unrelated target: unreached',['extra/infrastructure/outcomes.json'],'Actual local launches; neither error credited as a consensus rejection.')
    rust=['native/rust/recovery.stdout.log']+(['native/rust/shielded.stdout.log'] if track=='nu8' else [])
    for p in rust:assert 'test result: ok. ' in file(track,p).read_text() and 'test result: ok. 0 passed' not in file(track,p).read_text()
    gate(track,'current Rust unit tests','SDK recovery'+('; shielded refusal and duplicate-key tests' if track=='nu8' else ''),rust+['native/rust/compiler.stdout.log'],'Offline locked Rust 1.91.0 scoped tests, not replacements for the supplied provider executables.')
    if track=='nu8':
        gate(track,'R1 opt-in NU8 consumer','14 import/target controls; unchanged + nested-comment aggregate',['guard','aggregate/comparison.json','aggregate/comment/NU8Consumer.lean','catalog-integrity/receipt.json'],'Current parser, exact targets, standalone and workflow invocations. Real compiler on both aggregate forms.')
        gate(track,'NU8 compiler audits and V7 legacy restrictions','acceptance, selection, premise checks, legacy outcomes and controls',['acceptance-audit/inventory.json','selection-audit/inventory.json','stages/premises.stdout.log','native/legacy/inventory.json'],'Fresh current workers and audit artifacts; original observations reader. Not the entire V7 campaign.')
        gate(track,'concrete BLAKE and Bonsai','19 BLAKE2b and 18 BLAKE2s observations including baselines; 45 hashes, 56 signatures, 11 VM cases, H602 acceptance and publication',['concrete/primitives','concrete/bonsai/identities.json','stages/bonsai.stdout.log','stages/concrete-readback.stdout.log'],'Current probes and native/local workers; separate reference and proof controls. Reconsumed Ironwood subfolder remains historical, not credited as a new launch.')
        gate(track,'parameterized acceptance and continuation','a642, fault; header refusals, local-future retry, operational/stale continuation',['activation/a642/observations.json','activation/fault/observations.json'],'Compared requests and responses with the original references except bound nonces. Configured checkpoint only.')
        gate(track,'selection and publication',{n:get('activation/'+n+'.json')['commands'] for n in ('cross','faults','legacy')},['activation/input-derivation.json','activation/producer.json','activation/sessions','stages/selector.json','stages/cross-read.json'],'Fresh worker sessions. First cross readback lacked original fork H599 parent; restored original input and verified same recorded session. No worker rerun counted.')
    else:
        gate(track,'primitive-only mutation witnesses','same 19 + 18 observations, not extra executions',['nu8-concrete:concrete/primitives'], 'Verified equality of every source selected by the isolated NU8 mutation recipe and same compiler; see primitiveInputs. Main proof build, clients, recovery and history executed independently.',reused)
    medians={}
    for mode in ('before','after'):
        times=[get('quick/'+mode+'-'+str(i)+'.json') for i in range(1,4)]
        assert all(not x.get('Built') and x['exitCode']==0 for x in times)
        medians[mode]=statistics.median(r['wallSeconds'] for r in times)
    summary[track]=dict(on=project['machine'],os=project['os'],buildThreads=clean['concurrency'],clean=clean['wallSeconds'],warm=warm['wallSeconds'],jobs=[len(x.get('Built',[])) for x in (clean,warm)],
        warmClientMedians=medians,bindings=len(quick['bindings']),nodes=len(quick['nodes']),client=quick['result'],edits={})
    for tag in ('implementation','private','comment'):
        delta=get('impact/'+tag+'-impact.json');record={x:get('impact/'+tag+'-'+x+'.json') for x in ('proof','client')}
        summary[track]['edits'][tag]=dict(source=delta['sourceSha256'],changed=delta['differentFromPristine'],jobs={x:v.get('Built',[]) for x,v in record.items()},wallSeconds={x:v['wallSeconds'] for x,v in record.items()})
    time_records(track)

for track in tracks:describe(track)
drift=read('nu8','extra/catalog-source-drift/catalog-integrity.json')
assert drift['exitCode']!=0 and read('nu8','extra/catalog-source-drift/receipt.json')['status']=='failed'
sample('not credited','nu8-checks:extra/catalog-source-drift/catalog-integrity.json',drift)
for folder,label in [('before-loop-policy','select'),('before-test-relocation','bind'),('before-script-inventory','components'),('guard-before-trivia-fix','cases')]:
    ref=folder+'/'+label+'.json';attempt=load(mount/'recipes'/ref)
    assert attempt['exitCode']!=0;sample('not credited','recipes:'+ref,attempt)
import blake_mutations as bm
primitive={}
for family in bm.FAMILIES:
    a,b=[bm.sources(mount/(track+'-source')/'lean',family) for track in tracks]
    assert a==b
    primitive[family]={n:hashlib.sha256(v.encode()).hexdigest() for n,v in a.items()}
for name,entry in entries.items():
    if 'measurement' in entry:
        sample('transport',name,entry['measurement']);log=logs/(name+'.log')
        sample('transport',log.name,json.loads(log.read_bytes().splitlines()[-1]))
for track in tracks:
    for label in ('project','history','native','common')+ (('activation',) if track=='nu8' else ()):
        assert (logs/(track+'-'+label+'-reader.log')).stat().st_size

gate('historical','reported BLAKE delivery + review','historical 4.37.1 producers only',['blake-retained:original/','recipes:historical/blake/status.json'],'Original handoffs and recorded identities, not current source. Historical paths and full distributions referenced there remain external.',prior,'historical only')
gate('historical','BLAKE, Ironwood and Bonsai retained outputs','old + follow-up scopes',['blake-retained:evidence/','blake-retained:legacy/','recipes:historical/blake/relocated-current.log','recipes:historical/blake/relocated-legacy.log'],'Earlier EthLib-era inputs; legacy missing mutant stdout, reconstructed acceptance JSONL and absent selection wire remain labeled. Not current binary evidence.',replay,'historical only')
for item in load(mount/'recipes/historical/behavior/status.json')['items']:
    if item['id']=='transition-finite-queries-and-cross-activation':gate('historical',item['id'],{k:item[k] for k in ('producer_revision','producer_compiler_pin','selected_contract_sha256','reader_base')},['transition-retained:delivery/transition.json','review-logs/transition-retained.log'],'Reconstructed byte-identical archived input with 28 separately authenticated upstream objects, then checked 69 queries with independently chosen historical reader. Not current 4.37.1 execution.',replay,'historical only')
    if item['id']=='historical-script-vm-and-v7-legacy-runtime':gate('historical',item['id'],{k:item[k] for k in ('producer_revision','producer_compiler_pin','selected_contract_sha256')},['sync-runtime-retained:metadata/','recipes:historical/behavior/sync-detached-readback.log'],'Supplemental membership and original hashes only. Current probes independently executed above.',replay,'hash-only; semantic gate not credited')
gate('both','missing exact pre-maintenance sealed full 4.37.1 campaigns and current full native closure','not credited',['recipes:historical/behavior/status.json','recipes:historical/blake/status.json'],'Scoped supplier programs, current Lean probes and Rust tests do not establish full source-matched rebuilds, full instrumented independent reference campaigns, or qualification of other agents’ changes.',blocked,'partial')
gate('nu8','fully verified configured H1–105 and public origin','not credited',['transition-retained:delivery/transition.json'],'Only configured checkpoint inputs. No chain ancestry, crypto truth, shielded proof or JoinSplit authorization conclusion.',blocked,'not established')
compare_report(d/'applicability.json',dict(status='partial; scoped observations only',identities=identities,primitiveInputs=primitive,external=load(mount/'recipes/external.json'),evidence='Paths relative to track-checks unless prefixed build/ or audit/ (track-compiler), mixed/ (track-mixed), activation/ or concrete/ (nu8 scopes). Historical inventory notes predate fresh checks. index.json authenticates the actual delivered scopes.',gates=gates))
compare_report(d/'turnaround.json',dict(summary=summary,columns=['reference','sample','stage',*fields,'exitCode','LEAN_NUM_THREADS','BuiltLogCount','gateRoles'],samples=samples,
    interpretation='Single shared host except linux receipts. Each row is a raw observation, seconds. Inclusive wrappers, child stages, role labels and concurrent jobs overlap; never add them as elapsed time. Child CPU counts reaped descendants, not remote services. Null means not recorded; Built log counts are Lake jobs, not module counts. Absolute paths are labels. See applicable target, raw commands, cache state, source hashes and launch HEADs in the indexed files. A nonzero selector wrapper is the first incomplete cross readback; see cross-read. The default Rust toolchain startup failure is retained, not counted as qualification.'))
print('tracks',len(identities),'gates',len(gates),'samples',{k:len(rows) for k,rows in samples.items()},'capsules',len(entries))
