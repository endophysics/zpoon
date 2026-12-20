"""Issue or read a portable NU8 policy capsule. Never execute issued code."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import nu8_policy_fast as fast_reader
import nu8_policy_qualification as gate
import review_transport as transport
import v7_block_review as review
import v7_pq_cases as pq_cases
import v7_pq_reference as pq_reference
from observations import canonical_hash
from review_transport import archive_files, require, digest
from v7_digest_json import encoded, equal, load, loads

MANIFEST = 'nu8-policy-delivery.json'
SCHEMA = 'zpoon.nu8-policy.v3'
PQ_PROBE = 'lean/.lake/build/bin/v7_pq_probe'
CHECKS = {
    'config': ['config','check'], 'docs': ['docs','--check'], 'diff': ['contract','diff'],
    'contract': ['check'], 'fast': ['adversarial','--tier','fast','--run-dir','<campaign>']}
BUILD = {
    'policy': ('lean',['lake','build','nu8_policy_probe','v7_pq_probe','+Tests.V7PQVM',
                      '+Tests.V7PQDependencies','+Tests.NU8PolicyDependencies',
                      '+Tests.NU8PolicySelection','+Tests.NU8PolicyLimits','+Tests.NU8PolicySigops']),
    'consumer': ('examples/downstream',['lake','build','NU8Policy']),
    'native': ('crates/bonsai-native',['cargo','+1.98.1','build','--release','--locked','--offline','--target-dir','<target>']),
    'legacy': ('crates/offline-native',['cargo','+1.98.1','build','--release','--locked','--offline','--target-dir','<target>',
              '--no-default-features','--bin','historical-canopy-reference'])}


def commands(contract):
    return {**BUILD, 'pq-boundary':('lean',['.lake/build/bin/v7_pq_probe','<target>/release/bonsai-native',
                                           '<native-sha256>', '<lock-sha256>', '--trace']),
            **{k:('.', ['python3','-B','tools/zpoon.py','--expected-contract-digest',contract,*args])
                       for k,args in CHECKS.items()}}


def build_info(root,target):
    return {'probe':review.content(root/gate.PROBE),
            'native':review.content(target/'release/bonsai-native'),
            'legacy':review.content(target/'release/historical-canopy-reference')}


def boundary():
    return [pq_cases.script_boundary(n) for n in (174080,174081)]


def dependencies(root, pq_probe):
    return dict(pqProbe=pq_probe,protocol=review.PIN,lean=(root/'lean/lean-toolchain').read_text().strip(),
                nativeLock=digest(root/gate.mutations.LOCK),legacyLock=digest(root/'crates/offline-native/Cargo.lock'),
                vectors=digest(root/'fixtures/v7-pq/signatures.json'),stateSources=gate.proofs.STATE_SOURCES,
                reader=digest(root/'tools/nu8_policy_review.py'))


def issuing_tools(root):
    """Select launchers here, never by resolving a path from a supplied report."""
    lake = os.environ.get('ZPOON_LAKE','lake')
    prefix = Path(subprocess.check_output([lake,'env','lean','--print-prefix'],
                                         cwd=root/'lean',text=True).strip())
    def launcher(name):
        path = shutil.which(name)
        require(path is not None, 'missing selected launcher: '+name)
        label = name.replace(str(root),'<source>').replace(str(Path.home()),'<home>')
        return fast_reader.identity(Path(path),label)
    return dict(lake=launcher(lake),python=launcher(sys.executable),
                toolchain={name:digest(prefix/'bin'/name) for name in ('lake','lean')})


def checks(directory, target, contract):
    root = review.ROOT
    directory.mkdir()
    require(not directory.resolve().is_relative_to(root) and not target.is_relative_to(root),'use external output')
    before = canonical_hash(review.sources(root,root/'vendor/zebra'))
    launchers = issuing_tools(root)
    env = dict(os.environ,CARGO_BUILD_JOBS='4')
    results = {}
    with tempfile.TemporaryDirectory(prefix='nu8-policy-check-') as tmp:
        campaign = Path(tmp).resolve()/'fast'
        def normalize(data):
            for path, label in ((target,'<target>'),(campaign,'<campaign>'),(root,'<source>'),(Path.home(),'<home>')):
                data = data.replace(str(path).encode(),label.encode())
            return data
        for name,(cwd,args) in commands(contract).items():
            print('checking',name,flush=True)
            argv = [arg.replace('<target>',str(target)).replace('<campaign>',str(campaign)) for arg in args]
            if argv[0] == 'python3':
                argv[0] = sys.executable
            elif argv[0] == 'lake':
                argv[0] = env.get('ZPOON_LAKE','lake')
            payload = None
            if name == 'pq-boundary':
                argv[2:4] = [digest(target/'release/bonsai-native'),digest(root/gate.mutations.LOCK)]
                payload = b''.join(map(encoded,boundary()))
                (directory/'pq-boundary.stdin').write_bytes(payload)
            result = subprocess.run(argv,cwd=root/cwd,input=payload,capture_output=True,env=env,timeout=2400)
            (directory/(name+'.stdout')).write_bytes(normalize(result.stdout))
            (directory/(name+'.stderr')).write_bytes(normalize(result.stderr))
            results[name] = {'exitCode': result.returncode,
                             'stdout': review.content(directory/(name+'.stdout')),
                             'stderr': review.content(directory/(name+'.stderr'))}
            require(result.returncode==0,name+': failed; see retained stdout and stderr')
        (directory/'fast.json').write_bytes(normalize((campaign/'adversarial.json').read_bytes()))
        plan = fast_reader.plan(root,contract,launchers)
        work = campaign/'experiments'
        for name in plan['streams'] + plan['scripts']:
            path = directory/'fast'/name
            path.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(work/name,path)
        # Re-read the actual programs independently of adversarial.json while
        # they still exist. Only their identities travel in the capsule.
        programs = {name:dict(path=fast_reader.BASE+name,**review.content(work/name))
                    for name in sorted(plan['programs'])}
    require(equal(issuing_tools(root),launchers), 'fast tool selection changed during checks')
    require(before==canonical_hash(review.sources(root,root/'vendor/zebra')), 'source drift during checks')
    tools = {name:subprocess.check_output([name,'+1.98.1',flag],text=True).strip()
             for name,flag in [('rustc','-Vv'),('cargo','-V')]}
    data = dict(commands=commands(contract),results=results,sourceSha256=before,contractDigest=contract,
                tools=tools,fastTools=launchers,fastExecutables=programs,executables=build_info(root,target),
                pqProbe=review.content(root/PQ_PROBE),status='passed')
    (directory/'checks.json').write_bytes(encoded(data))
    return check_records(directory,data,root)


def _check_data(directory, root, info, record, fast, plan):
    contract = info['contractDigest']
    require(archive_files(directory)=={'checks.json','fast.json','pq-boundary.stdin'} |
            {'fast/'+name for name in plan['streams'] + plan['scripts']} |
            {k+'.'+stream for k in commands(contract) for stream in ('stdout','stderr')}, 'wrong check files')
    require(equal(record['fastTools'],plan['tools']), 'unselected fast tools')
    require(equal(record['commands'],commands(contract)) and record['status']=='passed' and
            all(equal(record[k],info[k]) for k in ('executables','sourceSha256','contractDigest')) and
            set(record['tools'])=={'rustc','cargo'} and all('1.98.1' in x for x in record['tools'].values()),
            'foreign maintained checks')
    results = record['results']
    require(set(results) == set(commands(contract)), 'missing command results')
    for name, result in results.items():
        require(set(result) == {'exitCode','stdout','stderr'} and type(result['exitCode']) is int and
                result['exitCode'] == 0 and
                all(equal(result[stream],review.content(directory/(name+'.'+stream)))
                    for stream in ('stdout','stderr')), 'invalid command result: '+name)
    require('integrity contract '+contract+' (external expectation checked)' in (directory/'contract.stdout').read_text()
            and 'proposed '+contract in (directory/'diff.stdout').read_text(), 'missing external contract check')
    return fast_reader.validate(root,fast,info,plan,directory/'fast',record['fastExecutables'])


def check_records(directory,info,root,*,_plan=None):
    record = load(directory/'checks.json')
    require(set(record) == {'commands','results','sourceSha256','contractDigest','tools','fastTools',
                            'fastExecutables','executables','pqProbe','status'},
            'incomplete maintained checks: require v3 tool, executable and stream evidence')
    fast = load(directory/'fast.json')
    plan = _plan or fast_reader.plan(root,info['contractDigest'],record['fastTools'])
    details = _check_data(directory,root,info,record,fast,plan)
    pair = boundary()
    expected = [pq_reference.expected(q) for q in pair]
    require(equal(record['pqProbe'],info['pqProbe']) and
            (directory/'pq-boundary.stdin').read_bytes()==b''.join(map(encoded,pair)) and
            not (directory/'pq-boundary.stderr').read_bytes() and
            equal(expected,[loads(line) for line in (directory/'pq-boundary.stdout').read_bytes().splitlines()]) and
            expected[0]['scope']=='conditional-pq' and expected[1]['error']=='script' and
            expected[1]['attempts'][0]['failure']==dict(phase='parse',reason='scriptSize',pc=None),
            'wrong standalone PQ boundary or earlier failure')
    fixture = load(root/'fixtures/nu8-policy/review.json')
    require(equal(fixture,load(review.ROOT/'fixtures/nu8-policy/review.json')), 'foreign reader controls')
    controls = []
    if _plan is None:
        controls = fast_reader.controls(directory,fixture['fastRejections'],
                                        lambda trial: check_records(trial,info,root,_plan=plan))
    return {'tools':record['tools'],**details, 'controls':controls,
            'commands':list(commands(info['contractDigest'])), 'digest':gate.seal(directory)}


def inventory(root,vendor):
    rows = review.sources(root,vendor)
    files = {path for path,_ in rows if path!='vendor/zebra'} | set(review.EXTRA)
    manifest = load(root/review.ZIP_MANIFEST)
    model = load(root/'requirements/model.json')
    obligation, = [o for o in model['obligations'] if o['id']=='obligation:transaction:experimental-nu8-policy']
    for p in obligation['provisions']:
        name = p['path']
        if name.startswith(review.PREFIX):
            identity, = [row for row in manifest['files'] if row['path']==name.removeprefix(review.PREFIX)]
            require(equal(review.content(root/name),{k:identity[k] for k in ('bytes','sha256')}),'wrong protocol: '+name)
            files.add(name)
            selected = root/name
        else:
            require(name.startswith('vendor/zebra/'),'unrecognized authority: '+name)
            selected = vendor/name.removeprefix('vendor/zebra/')
        lines = selected.read_text().splitlines(keepends=True)
        require(hashlib.sha256(''.join(lines[p['line_start']-1:p['line_end']]).encode()).hexdigest()==p['digest'],
                'changed source provision: '+p['locator'])
    files.add('vendor/zebra/'+review.VECTOR)
    return files


def verify_payload(root,output,checks_dir,descriptor,vendor):
    review.trusted(root)
    for fixture in ('v7-pq/signatures.json','nu8-policy/joined.json','nu8-policy/review.json'):
        require(digest(review.ROOT/'fixtures'/fixture)==digest(root/'fixtures'/fixture),
                'foreign anchored fixture: '+fixture)
    require(equal(review.external(vendor,root),descriptor['vendor']) and
            digest(root/'vendor/zebra'/review.VECTOR)==digest(vendor/review.VECTOR), 'external Zebra differs')
    result = gate.verify(root,output,descriptor['contractDigest'],vendor)
    info = result['selection']
    require(all(equal(info[k],descriptor[k]) for k in ('sourceSha256','executables','contractDigest')),
            'selection differs from independent descriptor')
    standalone = descriptor['dependencies']['pqProbe']
    require(equal(dependencies(root,standalone),descriptor['dependencies']) and
            standalone['bytes'] > 0 and re.fullmatch('[0-9a-f]{64}',standalone['sha256']),
            'foreign dependency selection')
    launchers = descriptor['fastTools']
    require(equal(launchers,load(checks_dir/'checks.json')['fastTools']) and
            launchers['python']['sha256'] == result['tools']['python'] and
            equal(launchers['toolchain'],{k:result['tools'][k] for k in ('lake','lean')}),
            'fast tools differ from the selected gate')
    return dict(gate=result,checks=check_records(checks_dir,dict(info,pqProbe=standalone),root))


def export(args):
    root = review.ROOT
    output, vendor, checks_dir = (p.resolve(strict=True) for p in (args.output,args.vendor,args.checks))
    require(not output.is_relative_to(root) and not checks_dir.is_relative_to(root) and
            re.fullmatch('[0-9a-f]{40}',args.revision), 'wrong external output or revision')
    descriptor = dict(schema=SCHEMA,revision=args.revision,contractDigest=args.expected_contract_digest,
                      fastTools=issuing_tools(root),
                      sourceSha256=canonical_hash(review.sources(root,vendor)),vendor=review.external(vendor,root),
                      dependencies=dependencies(root,review.content(root/PQ_PROBE)),
                      executables=build_info(root,args.target.resolve(strict=True)))
    result = verify_payload(root,output,checks_dir,descriptor,vendor)
    files = {'source/'+name:root/name for name in inventory(root,vendor)}
    for group,path in [('gate',output),('checks',checks_dir)]:
        files.update({group+'/'+name:path/name for name in archive_files(path)})
    # Store byte-identical pristine companions only once, without links. The
    # reader rematerializes each logical path as its own independent file.
    objects, members = {}, {}
    for name,path in sorted(files.items()):
        review.portable(path)
        identity = review.content(path)
        objects.setdefault('objects/'+identity['sha256'],path)
        members[name] = identity
    manifest = dict(**descriptor,result=result,files=members)
    seal = transport.pack(args.archive,objects,MANIFEST,encoded(manifest))
    return dict(**descriptor,archive=review.content(args.archive.resolve()),manifestSha256=seal,
                receiptSha256=result['gate']['receiptSha256'])


def verify(archive,descriptor,vendor):
    require(descriptor['schema']==SCHEMA and equal(review.content(archive.resolve()),descriptor['archive']),
            'wrong capsule')
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp).resolve()
        objects = base/'objects'
        transport.unpack(archive,objects,MANIFEST,descriptor['manifestSha256'])
        manifest = load(objects/MANIFEST)
        require(all(equal(descriptor[k],manifest[k]) for k in ('schema','revision','sourceSha256','vendor',
                'contractDigest','executables','dependencies','fastTools')), 'wrong capsule selection')
        members = manifest['files']
        require(archive_files(objects)=={MANIFEST}|{'objects/'+row['sha256'] for row in members.values()},
                'unexpected object inventory')
        for name,identity in members.items():
            require(name.startswith(('source/','checks/','gate/')) and re.fullmatch('[0-9a-f]{64}',identity['sha256']),
                    'invalid logical member')
            path = base/transport.relative(name)
            path.parent.mkdir(parents=True,exist_ok=True)
            require(not path.exists(), 'duplicate logical member')
            shutil.copyfile(objects/'objects'/identity['sha256'],path)
            require(equal(review.content(path),identity),'changed file: '+name)
            review.portable(path)
        root = base/'source'
        require(archive_files(root)==inventory(root,vendor),'wrong source members')
        result = verify_payload(root,base/'gate',base/'checks',descriptor,vendor)
        require(equal(manifest['result'],result) and result['gate']['receiptSha256']==descriptor['receiptSha256'],
                'changed evidence')
        return {'receipt':result['gate']['receiptSha256'],'checks':result['checks'],
                'observations':result['gate']['observations'],'executions':result['gate']['executions'],
                'scope':'Cold evidence readback, not native execution or complete block acceptance.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation',required=True)
    for op,names in [('checks','checks target'),('export','checks target output vendor archive descriptor'),
                     ('verify','vendor archive descriptor')]:
        command = sub.add_parser(op)
        for name in names.split():
            command.add_argument('--'+name,required=True,type=Path)
        if op=='verify':
            command.add_argument('--descriptor-sha256',required=True)
        else:
            command.add_argument('--expected-contract-digest',required=True)
        if op=='export':
            command.add_argument('--revision',required=True)
    args = parser.parse_args()
    if args.operation=='checks':
        result = checks(args.checks.resolve(),args.target.resolve(),args.expected_contract_digest)
    elif args.operation=='export':
        require(not args.descriptor.exists(), 'descriptor already exists')
        result = export(args)
        with args.descriptor.open('xb') as stream:
            stream.write(encoded(result))
        result['descriptorSha256'] = digest(args.descriptor)
    else:
        require(digest(args.descriptor)==args.descriptor_sha256,'wrong descriptor pin')
        result = verify(args.archive,load(args.descriptor),args.vendor.resolve(strict=True))
    print(encoded(result).decode().strip())


if __name__=='__main__':
    main()
