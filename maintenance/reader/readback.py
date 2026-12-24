"""RETAINED DATA ONLY. Run with independently reviewed source as cwd, after relocate.py.
No Lean, external provider, worker, saved Python program or submitted command is run.
"""
from measure import root,q,obs,cpu
import sys,os,time,json,tomllib,re
from pathlib import Path
import source_inventory as si,integrity,catalog,offline_config,script_vm_qualification as vm
from review_transport import load,require
import receipts
from receipts import same
from historical_v5_bytes import _strict_equal as equal

if not __debug__:raise RuntimeError('use normal Python assertions')
base=Path(sys.argv[1]).resolve();track=sys.argv[2]
require(track in ('main', 'nu8') and sys.argv[3:], 'select a track and at least one readback scope')
def scope(name): return base/(track+'-'+name)
src=scope('source');build=scope('compiler');audit=build/'audit';checks=scope('checks')


workspace=Path(load(build/'build/project.json')['workspace'])


def project():
    s=load(audit/'identity.json');project=load(build/'build/project.json')
    obs.check_source(src,s['sourceSha256'],policy=obs.SOURCE_POLICY)
    obs.check_source(root,s['sourceSha256'],policy=obs.SOURCE_POLICY)
    assert s['compiler']['source_commit'] in project['compiler'] and s['compiler']['release']=='v4.37.1'
    assert {k:obs.sha256(src/k) for k in project['inputs']}==project['inputs']
    groups=load(audit/'groups.json');registry=tomllib.loads((src/'lean/lakefile.toml').read_text())
    assert {k:v['module'] for k,v in groups['programs'].items()}=={e['name']:e['root'] for e in registry['lean_exe']}
    modules={p.relative_to(src/'lean').with_suffix('.olean').as_posix() for p in (src/'lean').rglob('*.lean')}
    assert set(groups['groups'])==modules=={k[1:].replace('.','/')+'.olean' for k in project['modules']}
    from lean_header import read_header
    for n,roles in groups['groups'].items():
        expected={'.ilean','.trace','.olean'}
        if read_header((src/'lean'/n).with_suffix('.lean').read_text()).is_module:expected.update(('.olean.server','.olean.private','.ir','.ir.sig'))
        assert set(roles)==expected and all(re.fullmatch('[a-f0-9]{64}',v) for v in roles.values())
    for tag in ('clean','warm'):
        row=load(build/f'build/{tag}.json');assert row['exitCode']==0 and row['inputs']==obs.canonical_hash(project['inputs'])
        for stream in ('stdout','stderr'):same(build/f'build/{tag}.{stream}.log',row[stream])
    assert load(build/'build/clean.json')['command']==load(build/'build/warm.json')['command']
    decision=load(audit/'decision.json');same(audit/'environment.json',decision['environment'])
    selected=src/'requirements/current-contract.json';same(selected,decision['selected'])
    assert s['contractDigest']==decision['expected'] and not decision['violations'] and not decision['differences']
    export=load(audit/'environment.json');model=catalog.load(src);policy=load(audit/'policy.json')
    model['configuration_inputs']=offline_config.check(src)
    for f in ('lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'):model['configuration_inputs'][f]=obs.sha256(src/f)
    assert policy['configuration_inputs']==model['configuration_inputs']
    library,apps=si.selected_modules(src)
    assert policy['import_policy']==integrity.selected_import_policy(library,apps)
    assert policy['runtime_partial_loops']==s['compiler']['checking']['runtime_partial_loops']
    assert policy['allowed_axioms']=={'global':s['compiler']['checking']['permitted_axioms'],'claims':{}}
    assert set(library+apps)<={m['module'] for m in export['modules']}
    result=integrity.check(src,model|policy,export,selected,s['contractDigest'])
    assert result.ok and result.expected_digest_used
    print('retained export accepted:',len(modules),'module inventories',len(groups['programs']),'app identities',len(export['declarations']),'declarations',flush=True)


def cases(folder,rows):
    total=0
    for row in rows:
        assert row['exitCode']==0 and row['executions']>0
        for stream in ('stdout','stderr'):same(folder/Path(row[stream]['path']).name,row[stream])
        if 'script' in row:same(src/'tests'/Path(row['script']['path']).name,row['script'])
        if row.get('mutations'):
            raw=''.join((folder/Path(row[k]['path']).name).read_text() for k in ('stdout','stderr'))
            seen=re.findall(r'^rejected: (.+?) \(',raw,re.M)
            if row['label']=='upgrade_identity_lean_controls':seen.append('modeled upgrade missing from projection')
            if row['label']=='lean_integrity_mutations':assert 'passed: alternate private proof (unchanged logical contract)' in raw
            assert sorted(seen)==row['mutations'] and len(seen)==row['executions']
        if row.get('discovery'):
            script=src/'tests'/Path(row['script']['path']).name;d=row['discovery']
            for k in ('stdout','stderr'):same(folder/Path(d[k]['path']).name,d[k])
            def text(call):return ''.join((folder/Path(call[k]['path']).name).read_text() for k in ('stdout','stderr'))
            found=q.discovery_identities(script,text(d));ran,skipped=q.parse_unittest_count(text(row),script.stem)
            ids=q.unittest_identities(text(row),script.stem,ran,script.stem)
            assert not skipped and found==ids==row['passedTestIds'] and {script.stem+'.'+v for v in q.MANDATORY_CASES.get(script.name,())}<=set(ids)
        total+=row['executions']
    return total


def common():
    for name in ('catalog-integrity','lean-integrity','linux'):
        folder=checks/name;report=load(folder/'receipt.json');rows=report['cases']
        assert report['status']=='passed' and report['executions']==cases(folder,rows)==sum(report['families'].values())
        if name=='catalog-integrity':assert [Path(r['script']['path']).name for r in rows]==list(q.CATALOG_TESTS)
        if name=='lean-integrity':assert {x for r in rows for x in r['mutations']}==q.MUTATION_CONTROLS
        if name=='linux':
            for n,sha in report['execution']['inputs'].items():
                script=Path(__file__).with_name(n) if n=='supervision.py' else src/n
                assert obs.sha256(script)==sha
        print(name,report['executions'])
    print('extra', receipts.extra(track, src, checks/'extra'))
    assert {k:v['classification'] for k,v in load(checks/'extra/infrastructure/outcomes.json').items()}=={'pristine':'pristine success','missing-tool':'infrastructure-failure-or-timeout','unrelated-build':'unreached-target'}
    baseline=load(checks/'impact/baseline-impact.json')
    for tag in ('implementation','comment','private'):
        row=load(checks/f'impact/{tag}-impact.json');edited={**baseline['source'],**row['edits']}
        assert row['sourceSha256']!=baseline['sourceSha256'] and obs.source_digest(sorted(edited.items()))==row['sourceSha256']
        assert load(checks/f'impact/restore-{tag}-impact.json')['sourceSha256']==baseline['sourceSha256']
        if tag=='private':assert 'Zcash/Primitives/Blake2b/CompressionProofs.olean.private' in row['differentFromPristine']
    receipts.quick_clients(checks,workspace)
    import public_consumer as pc
    for kind in ('path','git'):
        clients=receipts.installed(track,checks,workspace,kind)
        for c in clients:
            assert len(c['executable_sha256'])==64 and c['bindings']
            nodes=pc._scan(src/'examples/public'/(c.get('client','PublicClient')+'.lean'),src/'lean')
            assert nodes.keys()==c['sources'].keys()
            edges=[]
            for name,node in sorted(nodes.items()):
                recorded=c['sources'][name]
                assert node|{'source':recorded['source']}==recorded
                edges.extend(dict(importer=name,**edge) for edge in node['imports'])
            assert edges==[{k:b[k] for k in e} for b,e in zip(c['bindings'],edges,strict=True)]
            for edge in c['bindings']:
                assert edge['artifact'].endswith('/lib/lean/'+edge['module'].replace('.','/')+'.olean')
                assert re.fullmatch('[a-f0-9]{64}',edge['artifact_sha256'])
                assert all(re.fullmatch('[a-f0-9]{64}',r['sha256']) for r in edge['available_regions'])
        print('retained sandboxed',kind,'observations',len(clients))


def native():
    p=checks/'native';inventory=load(audit/'groups.json');groups=inventory['programs'];providers=load(p/'providers.json')['programs']
    summary=receipts.script_launches(src,checks,workspace,groups,providers['native'])
    if track=='nu8':receipts.nu8_launches(checks,workspace,groups,providers['native'])
    prior=load(p/'historical-build.json')['programs']
    for k,row in providers.items():assert prior[k]=={field:row[field] for field in ('bytes','sha256')}
    for label in ('ironwood-captured','ironwood-captured-second'):
        row=load(p/(label+'.json'))
        cmd=row['command']
        receipts.launch(p,row,label,cmd,cwd=workspace)
        assert cmd==[groups['concrete_recovery']['path'],str(Path(cmd[1]).parent/'sapling-recovery-nu7-h412.json'),str(Path(cmd[1]).parent/(label+'.json'))]
        assert all((p/'inputs'/Path(name).name).is_file() for name in cmd[1:])
        assert 'healthy, poisoned full digests, healthy continuation' in (p/(label+'.stdout.log')).read_text()
    req,expected,_,_,inv=vm._schedule();data=p/'script';case=load(data/'cases.json')
    equal(vm.records((data/'input.jsonl').read_bytes()),req,'Script inputs')
    equal(vm.records((data/'probe.stdout.log').read_bytes()),expected,'Script reference')
    assert case['executions']==len(req)==len(case['cases']) and [r[0] for r in case['cases']]==[r['id'] for r in req]
    assert [tuple(x) for x in case['cases']]==[(key,family) for key,family,scope,file in inv if file=='component.json' and scope!='replay']
    for name in ('recovery','shielded') if track=='nu8' else ('recovery',):
        row=load(p/'rust'/(name+'.json'))
        assert row['exitCode']==0 and {'--offline','--locked'}<=set(row['command'])
        for stream in ('stdout','stderr'):same(p/'rust'/Path(row[stream]['path']).name,row[stream])
        text=(p/'rust'/(name+'.stdout.log')).read_text()
        expected={'sapling_recovery_checks_all_sdk_bytes'} if name=='recovery' else {'refusal_categories_are_closed_and_bound_to_the_request','duplicate_fields_are_rejected_before_dispatch'}
        assert expected<={s.split('::')[-1] for s in re.findall(r'^test (\S+) \.\.\. ok$',text,re.M)}
    print('Script',len(req),'observations checked')
    import original_script
    pre=p/'original-script'
    historical=original_script.verify(pre,vm.historical.schedule())
    equal(historical,summary,'original Script trials')
    print(historical)
    if track=='nu8':
        import v7_legacy_qualification as v,nu8_selection_audit as sa
        _,rows,_,actual=v.original_observations(src,p/'legacy')
        equal(actual,load(p/'legacy/inventory.json')['cases'],'V7 cases')
        print('V7',len(rows),'observations and classifications checked')
        sa.verify(src,checks/'selection-audit')
        for name in ('acceptance','selection'):
            for module,item in load(checks/(name+'-audit')/'inventory.json').items():
                stem=module.replace('.','/');group=inventory['groups'][stem+'.olean']
                assert item['source']==obs.sha256(src/('lean/'+stem+'.lean')) and item['artifacts']=={k:group[k] for k in ('.olean','.olean.server','.olean.private','.ir','.ir.sig')}
        r=load(checks/'aggregate/comparison.json');same(src/'examples/downstream/NU8Consumer.lean',r['original']);same(checks/'aggregate/comment/NU8Consumer.lean',r['edited'])
        assert r['original']['sha256']!=r['edited']['sha256'] and len(r['libraries'])==14


def history():
    import concrete_blake_qualification as cb
    folder=scope('mixed')/'mixed';programs=load(folder/'programs.json');bins=load(audit/'groups.json')['programs']
    for key,n in cb.build.ACTORS.items():assert programs[key]['sha256']==bins[n]['sha256']
    launches=load(folder/'launches.json');assert [r['label'] for r in launches]==[*cb.AUDITS,'nu8','default',*cb.sessions.MODES,'ordinary',*('trap-'+k for k in cb.TRAPS)]
    for row in launches:
        assert row['exitCode']==(78 if row['label'].startswith('trap-') else 0) and not row['timedOut']
        for k in ('stdin','stdout','stderr'):
            if k in row:same(folder/Path(row[k]['path']).name,row[k])
    from mixed import check
    equal(json.loads(json.dumps(check(src,folder))),load(folder/'observed.json'),'mixed reconsumption')
    print('default + native/local + ordinary + four traps + negative controls matched')


def activation():
    import blake_reconsume as bl,nu8_selection_observations as so,nu8_selection_reader as rd,nu8_transition as tr
    from v7_digest_json import loads
    work=scope('activation')/'activation';rec=load(work/'producer.json')
    programs=load(audit/'groups.json')['programs']
    supplied=load(checks/'native/providers.json')['programs']
    for table in (rec['producer'],load(scope('concrete')/'concrete/bonsai/identities.json')):
        for role,program in table.items():
            expected=supplied[role] if role in supplied else programs[Path(program['path']).name]
            assert program['sha256']==expected['sha256']
            if table is rec['producer']:assert program['bytes']==expected['bytes']
    inputs=load(work/'input-derivation.json')['files']
    assert inputs=={str(p.relative_to(work/'originals')):obs.sha256(p) for p in (work/'originals').rglob('*') if p.is_file()}
    for key in ('cross','faults','legacy'):
        result=so.session(work,src,key,rec,rd.trees(work,key,rec))
        equal(dict(commands=len(result.script.steps),oldAttempts=result.old_jobs,modernAttempts=result.jobs,pq=len(result.pq),publications=result.publications),load(work/(key+'.json')),'selection '+key)
        print('selector',key,len(result.script.steps),'commands')
    from activation import current
    lanes={lane.name:lane for lane in tr.ALL}
    for lane in (lanes['a642'],lanes['fault']):
        f=work/lane.name
        evidence=load(f/'observations.json')
        ids=evidence['programs']
        worker=programs['nu8_acceptance_controls' if lane.name in tr.UNPAIRED else 'nu8_acceptance']
        assert ids[0]=={k:worker[k] for k in ('bytes','path','sha256')}
        assert evidence['command'][0]==worker['path']
        assert {k['sha256'] for k in ids[1:]}=={k['sha256'] for k in supplied.values()}
        assert evidence['command'][-7:]==[supplied[key]['path'] for key in ('sha','blake','native','pq')]+[supplied['pq']['sha256'],obs.sha256(src/'crates/bonsai-native/Cargo.lock'),supplied['shielded']['path']]
        records={key:loads(data) for (key,_),data in zip(lane.sequence(),(f/'responses.jsonl').read_bytes().splitlines(),strict=True)}
        outcomes=current(f,lane,f/'reference',records)
        equal(outcomes,evidence['outcomes'],'parameterized outcomes')
        print('acceptance',lane.name,len(outcomes),'records')
    bl.verify(scope('concrete')/'concrete',legacy=False)

for name in sys.argv[3:]:
    t,own,children=time.monotonic(),time.process_time(),cpu()
    {'project':project,'common':common,'native':native,'history':history,'activation':activation}[name]()
    print(json.dumps(dict(stage='retained readback',sample=name,wallSeconds=time.monotonic()-t,selfCpuSeconds=time.process_time()-own,reapedChildCpuSeconds=cpu()-children)),flush=True)
