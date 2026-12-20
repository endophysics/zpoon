"""Issue or read a portable NU8 policy capsule. Never execute issued code."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import nu8_policy_qualification as gate
import review_transport as transport
import v7_block_review as review
from observations import canonical_hash
from review_transport import archive_files, require, digest
from v7_digest_json import encoded, equal, load

MANIFEST = 'nu8-policy-delivery.json'
SCHEMA = 'zpoon.nu8-policy.v1'
CHECKS = {
    'config': ['config','check'], 'docs': ['docs','--check'], 'diff': ['contract','diff'],
    'contract': ['check'], 'fast': ['adversarial','--tier','fast','--run-dir','<campaign>']}
BUILD = {
    'policy': ('lean',['lake','build','nu8_policy_probe','+Tests.NU8PolicyDependencies',
                      '+Tests.NU8PolicySelection','+Tests.NU8PolicyLimits','+Tests.NU8PolicySigops']),
    'consumer': ('examples/downstream',['lake','build','NU8Policy']),
    'native': ('crates/bonsai-native',['cargo','+1.98.1','build','--release','--locked','--offline','--target-dir','<target>']),
    'legacy': ('crates/offline-native',['cargo','+1.98.1','build','--release','--locked','--offline','--target-dir','<target>',
              '--no-default-features','--bin','historical-canopy-reference'])}


def commands(contract):
    return {**BUILD, **{k:('.', ['python3','-B','tools/zpoon.py','--expected-contract-digest',contract,*args])
                       for k,args in CHECKS.items()}}


def build_info(root,target):
    return {'probe':review.content(root/gate.PROBE),
            'native':review.content(target/'release/bonsai-native'),
            'legacy':review.content(target/'release/historical-canopy-reference')}


def checks(directory, target, contract):
    root = review.ROOT
    directory.mkdir()
    require(not directory.resolve().is_relative_to(root) and not target.is_relative_to(root),'use external output')
    before = canonical_hash(review.sources(root,root/'vendor/zebra'))
    env = dict(os.environ,CARGO_BUILD_JOBS='4')
    with tempfile.TemporaryDirectory(prefix='nu8-policy-check-') as tmp:
        campaign = Path(tmp).resolve()/'fast'
        def normalize(data):
            for path, label in ((target,'<target>'),(campaign,'<campaign>'),(root,'<source>'),(Path.home(),'<home>')):
                data = data.replace(str(path).encode(),label.encode())
            return data
        for name,(cwd,args) in commands(contract).items():
            print('checking',name,flush=True)
            argv = [arg.replace('<target>',str(target)).replace('<campaign>',str(campaign)) for arg in args]
            result = subprocess.run(argv,cwd=root/cwd,capture_output=True,env=env,timeout=2400)
            (directory/(name+'.stdout')).write_bytes(normalize(result.stdout))
            (directory/(name+'.stderr')).write_bytes(normalize(result.stderr))
            require(result.returncode==0,name+': failed; see retained stdout and stderr')
        (directory/'fast.json').write_bytes(normalize((campaign/'adversarial.json').read_bytes()))
    require(before==canonical_hash(review.sources(root,root/'vendor/zebra')), 'source drift during checks')
    tools = {name:subprocess.check_output([name,'+1.98.1',flag],text=True).strip()
             for name,flag in [('rustc','-Vv'),('cargo','-V')]}
    data = dict(commands=commands(contract),sourceSha256=before,contractDigest=contract,
                tools=tools,executables=build_info(root,target),status='passed')
    (directory/'checks.json').write_bytes(encoded(data))
    return data


def check_records(directory,info):
    record = load(directory/'checks.json')
    contract = info['contractDigest']
    require(archive_files(directory)=={'checks.json','fast.json'} |
            {k+'.'+stream for k in commands(contract) for stream in ('stdout','stderr')}, 'wrong check files')
    require(equal(record['commands'],commands(contract)) and record['status']=='passed' and
            all(equal(record[k],info[k]) for k in ('executables','sourceSha256','contractDigest')) and
            set(record['tools'])=={'rustc','cargo'} and all('1.98.1' in x for x in record['tools'].values()),
            'foreign maintained checks')
    require('integrity contract '+contract+' (external expectation checked)' in (directory/'contract.stdout').read_text()
            and 'proposed '+contract in (directory/'diff.stdout').read_text(), 'missing external contract check')
    fast = load(directory/'fast.json')
    require(fast['contractSha256']==contract and fast['sourceSha256']==info['sourceSha256'] and
            fast['status']=='passed' and fast['tier']=='fast' and
            fast['selection']=='complete' and fast['cases']['executed'] and fast['experiments'], 'incomplete fast tier')
    return {'tools':record['tools'],'fastCases':len(fast['cases']['executed']),'fastExperiments':len(fast['experiments']),
            'commands':list(commands(contract)), 'digest':gate.seal(directory)}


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
    signatures = 'fixtures/v7-pq/signatures.json'
    require(digest(review.ROOT/signatures)==digest(root/signatures), 'foreign anchored signature vectors')
    require(equal(review.external(vendor,root),descriptor['vendor']) and
            digest(root/'vendor/zebra'/review.VECTOR)==digest(vendor/review.VECTOR), 'external Zebra differs')
    result = gate.verify(root,output,descriptor['contractDigest'],vendor)
    info = result['selection']
    require(all(equal(info[k],descriptor[k]) for k in ('sourceSha256','executables','contractDigest')),
            'selection differs from independent descriptor')
    return dict(gate=result,checks=check_records(checks_dir,info))


def export(args):
    root = review.ROOT
    output, vendor, checks_dir = (p.resolve(strict=True) for p in (args.output,args.vendor,args.checks))
    require(not output.is_relative_to(root) and not checks_dir.is_relative_to(root) and
            re.fullmatch('[0-9a-f]{40}',args.revision), 'wrong external output or revision')
    descriptor = dict(schema=SCHEMA,revision=args.revision,contractDigest=args.expected_contract_digest,
                      sourceSha256=canonical_hash(review.sources(root,vendor)),vendor=review.external(vendor,root),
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
                'contractDigest','executables')), 'wrong capsule selection')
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
