"""Use with an independently selected checkout. No archived programs are run.

python3 -B sha_review.py verify TRUSTED_SOURCE DELIVERY INDEX_SHA256 SCOPE NEW_DIRECTORY
python3 -B sha_review.py preflight TRUSTED_SOURCE DELIVERY INDEX_SHA256
SCOPE: source, realization, history. Requires the pinned Zebra tree for source verification.
"""
import argparse
import collections
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve()
LIMIT = 200_000_000
MANIFEST = 'SHA-REVIEW.json'
INDEX = 'delivery-index.json'
SCOPES = ('source', 'realization', 'history')


def encoded(data):
    return (json.dumps(data, sort_keys=True, indent=2)+'\n').encode()


def id_file(path):
    return dict(bytes=path.stat().st_size, sha256=t.digest(path))


def portable(path):
    with path.open('rb') as f:
        magic = f.read(8)
    t.require(magic[:4] not in {bytes.fromhex(x) for x in ('7f454c46','cffaedfe','feedfacf','cefaedfe',
        'feedface','cafebabe','bebafeca','cafebabf','bfbafeca')} and magic[:2]!=b'MZ' and magic!=b'!<arch>\n',
        'native object or executable: '+str(path))
    if path.suffix=='.gz':
        import gzip
        t.require(path.name=='note-tree-traces.json.gz','unexpected compressed member')
        json.loads(gzip.decompress(path.read_bytes()))
    t.require(path.suffix.lower() not in {'.a','.o','.dylib','.so','.dll','.exe','.olean','.ir','.zip','.wasm','.ttf','.otf','.woff','.woff2','.vf','.pfb','.tfm'},
              'unexpected binary or nested package '+str(path))


def check_members(folder, files):
    t.require(t.archive_files(folder)==set(files)|{MANIFEST}, 'missing or extra members')
    for key, identity in files.items():
        path = folder / t.relative(key)
        t.require(id_file(path)==identity, 'changed member '+key)
        portable(path)


def source_binding():
    from source_identity import verify_vendor
    vendor = verify_vendor(ROOT, t.load(ROOT/'requirements/vendor-zebra.json')['revision'])
    return dict(sourceSha256=source_closure(ROOT), contract=t.load(ROOT/'requirements/current-contract.json')['digest'],
                readerSha256=t.digest(HERE),toolchain=(ROOT/'lean/lean-toolchain').read_text().strip(),
                upstream=t.digest(ROOT/'requirements/sha256-upstream.json'), vendor=vendor)


def trusted_revision():
    return subprocess.check_output(
        ['git', '-C', str(ROOT), 'rev-parse', '--verify', 'HEAD'], text=True).strip()


def native_receipt(folder, binding):
    from concrete_sha_native import families
    from concrete_sha_qualification import NATIVE
    record = t.load(folder/'native-receipt.json')
    t.require(record['gate'] == NATIVE and record['status'] == 'passed' and record['failure'] is None,
              'missing provisioned SHA receipt')
    build, script, faults, history = record['cases']
    t.require([row['label'] for row in record['cases']] ==
              ['build', 'paired-script', 'runtime-mutations', 'paired-history'], 'wrong native case inventory')
    t.require(build['exitCode'] == 0 and build['sourceSha256'] == binding['sourceSha256'] and
              build['contract'] == binding['contract'] and build['vendor'] == binding['vendor'],
              'foreign native build')
    roles = t.load(folder/'identities.json')
    for key, name in [('history', 'mixed_block_commitments_probe'), ('script', 'script_vm_probe'),
                      ('native', 'historical-canopy-reference'), ('sha', 'sha256-batch'), ('blake', 'blake2b256-batch')]:
        t.require(build['executables'][key] == roles[name], 'foreign executable: ' + key)
    work = families(script['observations'], history['observations'], faults['observations'])
    t.require(work == record['families'] and sum(work.values()) == record['executions'], 'native work mismatch')
    return script, faults, history


def review_realization(folder, binding):
    import concrete_sha_qualification as gate
    import concrete_sha_native as native
    import concrete_sha_script as script
    import lean_header
    from lean_artifacts import module_files
    script_case, fault_case, _ = native_receipt(folder, binding)
    work = gate.verify_fast(folder/'fast')
    data=folder/'fast/vectors'
    probe=t.load(data/'producer.json')
    t.require(probe['source_sha256']==t.digest(ROOT/'lean/Tests/Sha256Vectors.lean') and
              probe['command']==[probe['binary_path']], 'vector identity')
    pins=t.load(ROOT/'requirements/sha256-upstream.json')
    for entry in pins['lean4-hash']['files']:
        t.require(t.digest(folder/'upstream'/entry['path'])==entry['sha256'], 'upstream source')
    for name,row in pins['extraction'].items():
        local=ROOT/'lean/Zcash/Primitives/Sha256/Fips'/Path(name).name
        t.require(t.digest(local)==row['localSha256'], 'vendored SHA source')
    t.require(t.digest(folder/'fips180-4.pdf')==pins['fips180-4']['sha256'], 'FIPS authority')
    roles=t.load(folder/'identities.json')
    t.require(roles['sha256_vectors']['sha256']==probe['binary_sha256'], 'wrong vector probe')
    t.require(roles['script_vm_probe']['sha256'] == t.load(folder/'fast/direct/producer.json')['probe']['sha256'],
              'wrong direct VM probe')
    rows=t.load(data/'reference.json')['rows']
    controls=collections.Counter()
    modified=[t.load(folder/'SHAVectors'/f'{name}-mutant-run/observation.json') for name in ('iv','k')]
    for name, run in zip(('iv','k'),modified,strict=True):
        record=folder/'SHAVectors'/f'{name}-mutant-run'
        t.require(t.digest(record/'reference.json')==t.digest(data/'reference.json') and
                  t.digest(record/'input.json')==t.digest(data/'input.json'), 'mutated vector authority')
        for source in ('Fast.lean','Spec.lean'):
            raw=(ROOT/'lean/Zcash/Primitives/Sha256/Fips'/source).read_text()
            variant=(folder/'SHAVectors'/f'{name}-source'/source).read_text()
            a,b=('0x6a09e667','0x6a09e666') if name=='iv' else ('0x428a2f98','0x428a2f99')
            t.require(raw.count(a)==1 and variant==raw.replace(a,b),'wrong coupled mutation')
        for row,ref in zip(run['rows'],rows,strict=True):
            t.require(row['input']==ref['input'] and row['model']==row['hash'] and row['hash']!=ref['hash'],
                      'coupled fault not distinguished')
            controls[name]+=1
    observed=(json.loads(line,object_pairs_hook=t.unique) for line in (folder/'faults/boundary.jsonl').read_bytes().splitlines())
    for obs,ref in zip(observed,rows,strict=True):
        t.require(all(obs[k]==ref[k] for k in ('input','hash','double')), 'fault harness positive failed')
        for name in ('boundary','lengthEndian','single','reverse','hex'):
            target='hash' if name in ('boundary','lengthEndian') else 'double'
            controls[name]+=int(obs[name]!=ref[target])
    t.require(controls==dict(iv=80,k=80,boundary=3,lengthEndian=79,single=80,reverse=80,hex=80), 'fault evidence')
    report=script.verify(folder/'script')
    t.require(encoded(report)==encoded(t.load(folder/'script/summary.json')), 'Script derived report')
    manifest=t.load(folder/'script/producer.json')
    t.require(manifest['recorder']['sha256']==t.digest(ROOT/'tools/concrete_sha_script.py') and
              manifest['probe']['sha256']==roles['script_vm_probe']['sha256'] and
              manifest['provider']['sha256']==roles['historical-canopy-reference']['sha256'], 'Script identities')
    cases=(folder/'script/input.jsonl').read_bytes().splitlines()
    faults=folder/'faults'
    t.require((faults/'sample.jsonl').read_bytes().splitlines()==cases[:1], 'wrong live fault input')
    t.require(script_case['producer']['sha256'] == t.digest(folder/'script/producer.json') and
              script_case['observations'] == t.load(folder/'script/summary.json'), 'wrong paired Script report')
    t.require(fault_case['producer']['sha256'] == t.digest(faults/'identities.json') and
              fault_case['observations'] == native.check_faults(ROOT, faults, folder/'script'), 'wrong live controls')
    truth=json.loads((folder/'script/expected.jsonl').read_bytes().splitlines()[0])['sha256d'][0]['output']
    signing=json.loads((folder/'script/local.stdout.jsonl').read_bytes().splitlines()[0])['sha256d']
    carrier, selected = (faults/'replay-input.jsonl').read_bytes().splitlines()
    t.require(json.loads(carrier)['receipts'] and json.loads(selected)['sha256d']==signing,'replay gate source')
    replay=t.load(faults/'replay-output.json')
    t.require(replay['limit']==16*1024*1024 and replay['onePast']=='inputLimit' and
              replay['batch']==['positive','missing','extra','reordered','job','index','stage','input','width'],
              'operational bounds or association')
    expected=replay['retained']
    actual=expected[0]['inputs'][0]['sha256d']
    t.require(actual==signing and actual[0]['output']==truth,'signing source binding')
    actual[0]['output']=bytes([int(truth[:2],16)^1]).hex()+truth[2:]
    t.require(replay['corrupted']==expected,'signing mutation')
    companions=t.load(folder/'companions.json')
    modules={s.removeprefix('import all ') for s in lean_header.private_imports(ROOT/'lean', ['Tests.ConcreteShaDependencies'])}
    t.require(set(companions)==modules,'private module inventory')
    for name,item in companions.items():
        path=ROOT/'lean'/Path(*name.split('.')).with_suffix('.lean')
        t.require(item['source']==t.digest(path) and set(item['artifacts'])==set(module_files(path.with_suffix('.olean'))),
                  'companion inventory: '+name)
        for value in item['artifacts'].values():
            t.require(value['bytes']>0 and len(value['sha256'])==64,'missing companion identity')
    client=(folder/'logs/isolated.log').read_text()
    t.require(client.count('standalone SHA256, SHA256d and bounded V1 identity: ok')==2,'missing dependency runs')
    print(json.dumps(dict(fast=work, controls=controls, signing=report['signing'], modules=len(modules),
          scope='reconsumed vectors, paired Script wire and fault outputs; retained kernel, compiler and provider identities only')))


def issue(out,scope,paths,revision):
    t.require(scope in SCOPES and revision == trusted_revision(), 'wrong trusted revision or scope')
    archive=out/(scope+'.tar.xz')
    if scope=='source':
        from observations import source_inventory
        paths={'source/'+k:ROOT/k for k,_ in source_inventory(ROOT) if k!='vendor/zebra'}
        paths['source/README.md']=ROOT/'README.md'
        paths['sha_review.py']=HERE
    t.require('sha_review.py' in paths and t.digest(paths['sha_review.py']) == t.digest(HERE),
              'reader substitution')
    for path in paths.values(): portable(path)
    manifest=dict(scope=scope, binding=source_binding(), revision=revision,
                  files={k:id_file(p) for k,p in sorted(paths.items())},
                  excluded='Qualification scope only: not a full checkout. All binaries, Lean companions, build trees, caches, atlas, fonts and vendor checkout omitted. No execution implied.')
    manifest_sha=t.pack(archive, paths, MANIFEST, encoded(manifest))
    t.require(archive.stat().st_size<=LIMIT, 'compressed upload limit exceeded')
    return dict(name=archive.name,manifestSha256=manifest_sha,**id_file(archive))


def check_archive(out, scope, record, destination):
    meta = record['archives'][scope]
    archive = out / (scope + '.tar.xz')
    t.regular(archive)
    t.require(set(meta) == {'name', 'bytes', 'sha256', 'manifestSha256'} and
              meta['name'] == archive.name and meta['bytes'] <= LIMIT and
              id_file(archive) == {k: meta[k] for k in ('bytes', 'sha256')},
              'archive identity: ' + scope)
    t.unpack(archive, destination, MANIFEST, meta['manifestSha256'])
    manifest = t.load(destination / MANIFEST)
    t.require(manifest['scope'] == scope and manifest['binding'] == record['binding'] and
              manifest['revision'] == record['revision'], 'wrong scope or dependency binding')
    check_members(destination, manifest['files'])
    t.require('sha_review.py' in manifest['files'] and
              t.digest(destination / 'sha_review.py') == t.digest(HERE), 'reader substitution')


def checked_index(out, expected):
    index = out / INDEX
    t.regular(index)
    t.require(t.digest(index) == expected, 'untrusted distribution index')
    record = t.load(index)
    t.require(record['binding'] == source_binding() and record['revision'] == trusted_revision(),
              'trusted reader/source/contract/revision mismatch')
    t.require(set(record['archives']) == set(SCOPES), 'incomplete distribution')
    reader = out / 'sha_review.py'
    t.regular(reader)
    t.require(t.digest(reader) == t.digest(HERE), 'reader substitution')
    return record


def preflight(out, expected):
    """Authenticate and inspect all distribution members, without semantic replay."""
    record = checked_index(out, expected)
    with tempfile.TemporaryDirectory() as temp:
        for scope in SCOPES:
            check_archive(out, scope, record, Path(temp) / scope)
    return record


def issue_index(out, revision, artifacts):
    """Issue the independently publishable index digest for already-issued archives."""
    t.require(revision == trusted_revision() and set(artifacts) == set(SCOPES),
              'wrong trusted revision or incomplete distribution')
    record = dict(revision=revision, binding=source_binding(), archives=artifacts,
                  scope='SHA adoption, not a release or a replay of omitted binaries',
                  prerequisites='Independently trusted reader and complete checkout at revision; '
                                'source verification requires the pinned vendor/zebra tree. '
                                'Archived programs and workers are not executed.',
                  usage='python3 -B sha_review.py verify TRUSTED_SOURCE DELIVERY INDEX_SHA256 '
                        'SCOPE NEW_DIRECTORY')
    with tempfile.TemporaryDirectory() as temp:
        for scope in SCOPES:
            check_archive(out, scope, record, Path(temp) / scope)
    reader = out / 'sha_review.py'
    if reader.exists() or reader.is_symlink():
        t.regular(reader)
        t.require(t.digest(reader) == t.digest(HERE), 'reader substitution')
    else:
        shutil.copyfile(HERE, reader)
    index = out / INDEX
    with index.open('xb') as stream:
        stream.write(encoded(record))
    return t.digest(index)


def verify(out,expected,scope,destination):
    record = checked_index(out, expected)
    check_archive(out, scope, record, destination)
    if scope=='source':
        from observations import check_source,SOURCE_POLICY
        check_source(destination/'source',record['binding']['sourceSha256'],policy=SOURCE_POLICY,vendor=ROOT/'vendor/zebra')
        t.require(t.digest(destination/'sha_review.py')==t.digest(HERE),'reader substitution')
        print('source: exact relocated qualification inventory; vendor content checked externally')
    elif scope=='realization': review_realization(destination, record['binding'])
    else:
        import concrete_sha_history as history
        _, _, case = native_receipt(destination, record['binding'])
        history.verify(argparse.Namespace(output=destination/'history'))
        path=destination/'history/manifest.json'
        original=t.load(path)
        t.require(case['producer']['sha256'] == t.digest(path) and
                  case['observations'] == original['observations'], 'wrong paired history report')
        roles=t.load(destination/'identities.json')
        for name,role in [('probe','mixed_block_commitments_probe'),('sha_backend','sha256-batch'),
                          ('blake_backend','blake2b256-batch'),('note_tree_backend','historical-canopy-reference'),
                          ('python','python3')]:
            item=original['providers'][name]
            t.require(item['sha256']==roles[role]['sha256'] and item['bytes']==roles[role]['bytes'] and
                      original['architectures'][name]==roles[role]['architecture'], 'worker identity: '+name)
        pure=0
        for row in history.rows(destination/'history/local.stdout.log'):
            if row.get('status')=='ok':
                t.require(row['pureFinish']==dict(status='ok',completionEqual=True,stateEqual=True,headerEqual=True),
                          'local pure completion mismatch')
                pure+=1
        t.require(pure==478,'missing checked pure replay')
        print('history: paired raw and full-state observations checked; workers not executed')


def setup(root):
    global ROOT,t,source_closure
    ROOT=Path(root).resolve(strict=True)
    sys.path.insert(0,str(ROOT/'tools'))
    import review_transport as t
    from observations import source_closure


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='mode', required=True)
    for mode in ('preflight', 'verify'):
        command = commands.add_parser(mode)
        command.add_argument('root')
        command.add_argument('delivery')
        command.add_argument('expected')
        if mode == 'verify':
            command.add_argument('scope', choices=SCOPES)
            command.add_argument('destination')
    args = parser.parse_args()
    setup(args.root)
    if args.mode == 'preflight':
        preflight(Path(args.delivery).resolve(), args.expected)
        print('distribution preflight: all archives and members authenticated; semantic scopes not replayed')
    else:
        verify(Path(args.delivery).resolve(), args.expected, args.scope, Path(args.destination).resolve())
