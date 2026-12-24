"""Targeted additions to, not replacement of, the two registered common gates."""
from measure import q,root,obs,git,dump,cpu
import historical_mutation as hm
from pathlib import Path
import sys,os,time,json,platform,subprocess

def extra_suites(track):
    if track not in ('main', 'nu8'):
        raise ValueError(f'unknown extra-control track: {track}')
    tests=('test_lean_json_transport.py','test_mutation_module_closure.py')
    if track=='nu8':
        tests+=('mutation_module_closure_controls.py','test_blake_mutations.py','test_bonsai_typed.py','test_bonsai_state.py','test_bonsai_session.py')
    return tests

def timed(label,fn,*args,**kwargs):
    start,own,child=time.monotonic(),time.process_time(),cpu()
    try: return fn(*args,**kwargs)
    finally:
        t=dict(stage=label,wallSeconds=time.monotonic()-start,selfCpuSeconds=time.process_time()-own,reapedChildCpuSeconds=cpu()-child)
        with (out/'stages.jsonl').open('a') as f:print(json.dumps(t),file=f)


# The missing tool fails before spawning, not while building the absent target.
INFRASTRUCTURE_TARGETS = {
    'pristine': '+Tests.Blake2b256Migration',
    'missing-tool': '+Tests.Blake2b256Migration',
    'unrelated-build': '+Tests.AbsentControlFixture',
}


def failures():
    path=out/'infrastructure';path.mkdir()
    tests={}
    for key,target in INFRASTRUCTURE_TARGETS.items():
        runs=[];case=path/key;case.mkdir()
        tool=str(case/'missing-lake') if key=='missing-tool' else 'lake'
        os.environ['ZPOON_LAKE']=tool
        try:
            transcript,_,rc=timed(key,hm.build_lean,root/'lean',case,target,runs,seconds=120,memory_mib=4096)
            result='pristine success';detail=None
            assert key=='pristine' and rc==0 and 'Build completed successfully' in transcript
        except (FileNotFoundError,q.QualificationError) as exc:
            result=hm.classify_error(exc);detail=str(exc)
            if key=='missing-tool':
                assert isinstance(exc,FileNotFoundError) and exc.filename==tool and result=='infrastructure-failure-or-timeout'
            else:
                assert key=='unrelated-build' and result=='unreached-target' and runs[-1]['exitCode']!=0
                assert 'AbsentControlFixture' in ''.join(Path(runs[-1][k]['path']).read_text() for k in ('stdout','stderr'))
        finally: del os.environ['ZPOON_LAKE']
        print(key,result,flush=True)
        tests[key]=dict(target=target,lake=tool,classification=result,detail=detail,launches=runs)
    dump(path/'outcomes.json',tests)


def controls():
    tests=extra_suites('nu8' if (root/'examples/downstream/NU8Consumer.lean').exists() else 'main')
    orig=q.discover_unittest
    def discover(root,output,script,args):return timed('discovery '+script.stem,orig,root,output,script,args)
    q.discover_unittest=discover
    calls=[]
    for f in tests:
        family='transport' if f=='test_lean_json_transport.py' else 'artifact and actor controls'
        counts,rows,_=timed('inclusive '+f,q.run_unittest_controls,root,out,gate='selected',family=family,tests=(f,))
        print(f,counts,flush=True);calls.extend(rows)
    dump(out/'executions.json',dict(cases=calls,executions=sum(c['executions'] for c in calls),partial=True))


def startup():
    cmds=[]
    for n in range(3):
        for name,argv in [('python-start',[sys.executable,'-IB','-c','import sys; print(sys.version)']),('lean-start',['lake','env','lean','--version'])]:
            timed(name,q.run_process,root/'lean',out,name+'-'+str(n+1),argv,cmds)
    dump(out/'startup.json',cmds)

if __name__=='__main__':
    out=Path(sys.argv[1]).resolve();out.mkdir(exist_ok=True,parents=True)
    for name in sys.argv[2:]: {'startup':startup,'failures':failures,'controls':controls}[name]()
