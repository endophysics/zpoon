#!/usr/bin/env python3
"""Seal local execution or read a relocated distribution. No command executes archive code."""
import argparse
import json
from pathlib import Path
import tempfile

import modern_build
import nu8_acceptance_capsule as capsule
from nu8_acceptance_exact import exact
import nu8_acceptance_identity as identity
import nu8_transition as t
import nu8_transition_reader as reader
import nu8_transition_controls as challenges
import review_transport as transport
from review_transport import digest, load, require
from observations import canonical_hash

MANIFEST = 'manifest.json'
OLD_RECEIPT = '15ad4b72d6a4f7076e2b6ae4715465ffedc2da54e5b96de717cedd7aa760adc4'
ROOT = t.ROOT
TREES = ('vendor/zebra','artifacts/modern-zebra','artifacts/modern-zips','atlas/source')
ATLAS = (246,'04422899ef685adb721b91940aa219fc967cd6ae933cc1e1461477b33155ffb2')


def current():
    # Deliberate superset of imports, source pins, original profiles and
    # fixture inputs. The separate reader distribution is this same tree.
    paths = {name:ROOT/name for name in identity.source_inventory(ROOT)}
    paths.update({p.relative_to(ROOT).as_posix():p for p in (ROOT/'tools').glob('*.json')})
    paths['docs/qualification.md'] = ROOT/'docs/qualification.md'
    return {'adapter/'+name:path for name,path in paths.items()}


def add_tree(files, label, directory):
    for name in transport.archive_files(directory):
        files[label+'/'+name] = directory / name


def inputs(run, old, workspace):
    root = run / 'worker'
    files = current()
    source = run/'maintained'
    for name in identity.source_inventory(source, t.BASE):
        files['source/'+name] = source / name
    add_tree(files,'evidence',root)
    programs = {'fixture-miner':workspace/'miner/release/nu8-suffix-miner',
                'fixture-tree':workspace/'originals/ExpiredBuild/historical-canopy-reference',
                'fixture-shielded':workspace/'originals/LiveBuild/shielded/release/shielded-native',
                'fixture-bonsai':workspace/'originals/LiveBuild/bonsai/release/bonsai-native'}
    for row in omitted(root):
        if row['role'] in programs:
            exact(digest(programs[row['role']]),row['sha256'],'generator executable identity')
    review = old / 'distribution/review'
    for name in TREES:
        add_tree(files,'upstream/'+name,review / 'dependencies' / name)
    files['upstream/links.json'] = review / 'inventory/links.json'
    for name in ('selected-zips-source.lock.json','selected-zips-source-manifest.json'):
        files['upstream/'+name] = review / 'inventory' / name
    files['prior/descriptor.json'] = old / 'review.json'
    files['prior/accepted-join.json'] = old / 'reviewed/accepted-join.json'
    add_tree(files,'prior/component',old / 'reviewed/nu8')
    add_tree(files,'generation/miner',workspace / 'fixture-tools/nu8_suffix_miner')
    files['generation/miner.log'] = workspace / 'miner.log'
    for name in ('commands.sh','funded-parent-commands.sh','funded-parent-control.log','funded-parent-extraction.log',
                 'funded-parent-control/funded-h600-mined.json','frozen-extraction-parent-reserve.json',
                 'provider.sha256','miner.sha256','negative-pin-comparisons.json','pin-comparisons.txt',
                 'alt-tree.log','ironwood.log','spends-tree.log','negatives.log'):
        files['generation/expired/'+name] = workspace / 'originals/ExpiredBuild' / name
    for name in ('LiveBuild/bonsai-build.log','LiveBuild/shielded-build.log','LiveFixtures/v6-command.txt',
                 'LiveFixtures/v6-generation.log','LiveFixtures/suffix/ironwood.log'):
        files['generation/'+name] = workspace / 'originals' / name
    return files


def dependencies(files, root):
    """Reconstruct Git link identities as data, not filesystem links."""
    links = load(files['upstream/links.json'])
    build = load(root / 'Proofs/Reference/closure.json')
    modern = build['selection']
    pins = [load(files['source/requirements/vendor-zebra.json']),modern['zebra'],modern['zips']]
    expected = [(p['fileCount'],p['contentSha256']) for p in pins]+[ATLAS]
    require(set(links) == set(TREES), 'upstream dependency inventory')
    identities = {}
    for tree,pin in zip(TREES,expected,strict=True):
        prefix = 'upstream/'+tree+'/'
        records = {key.removeprefix(prefix):digest(path) for key,path in files.items() if key.startswith(prefix)}
        for name,target in links[tree].items():
            require(name not in records, 'duplicate upstream link identity')
            records[name] = 'link:'+target
        exact(modern_build._vendor_digest(records),pin,'incomplete upstream contents: '+tree)
        if tree == 'artifacts/modern-zebra':
            exact(records,build['zebraInventory'],'compiled Zebra sources')
            exact(records['Cargo.lock'],modern['zebra']['cargoLockSha256'],'upstream lock')
        identities.update({prefix+k:v for k,v in records.items() if not v.startswith('link:')})
    require(load(files['upstream/atlas/source/source.lock.json'])['commit'] == 'fe4349d6a619e05226c261a9b2517c86a5fe18bf',
            'historical source drift')
    require(load(files['upstream/selected-zips-source.lock.json'])['commit'] == modern['zips']['revision'], 'ZIP pin')
    exact([digest(files['prior/descriptor.json']),digest(files['prior/accepted-join.json'])],
          ['e543fee1c6a7fa310b1f23386b664000b033ab485ed11ec10ee9eb7383c9b38f',
           'ecf7959a6fa1d4d33bff04122f6d934fb78e6a6d33db6099f6107393cd3932e6'],'earlier archive identity')
    prior = load(files['prior/component/receipt.json'])
    require(digest(files['prior/component/receipt.json']) == OLD_RECEIPT and prior['binary'] != build['binary'],
            'component execution is not block admission')
    for name,value in prior['files'].items():
        exact(digest(files['prior/component/'+name]),value,'prior component observation')
    joined = load(files['prior/accepted-join.json'])
    require(joined['receipt'] == OLD_RECEIPT and [r['name'] for r in joined['sequence'][:3]] == [t.A,t.B,t.C],
            'previous campaign scope')
    for row in joined['sequence'][:3]:
        exact(row['source'],digest(root / 'MixedFixtures' / (row['name']+'.raw')),'component original block overlap')
    for group in ('expired','funded'):
        selection = load(root / 'Proofs' / (group+'.json'))
        identities.update({'evidence/MixedFixtures/'+name+'.raw':pin for name,pin in selection['blocks'].items()})
    identities['evidence/MixedFixtures/h600-stale-time.raw'] = load(ROOT / 'fixtures/nu8-acceptance/negatives.json')['h600-stale-time']['sha256']
    return identities


def content(files, root):
    approved = dependencies(files,root)
    result = {}
    for key,path in files.items():
        capsule.rel(key)
        transport.regular(path)
        data = path.read_bytes()
        # Wallet-named upstream RPC tests are source, not local wallets. Allow
        # only verified upstream source code paths; never exempt credentials.
        tests = {key} if key in approved and key.startswith('upstream/') and path.suffix in ('.rs','.py') else set()
        capsule.content_check(key,data,tests,binary_inputs=approved)
        result[key] = {'sha256':capsule.digest(data),'bytes':len(data)}
    require(sum(v['bytes'] for v in result.values()) < capsule.MAX_EXPANDED, 'expanded payload too large')
    return result


def omitted(root):
    rows = []
    base = load(root / 'Campaign/identity.json')
    former = load(root / 'Proofs/Regression/baseline-build.json')
    for role,program in base['programs'].items():
        rows.append(dict(role=role,**program))
    for role,program in former['programs'].items():
        rows.append(dict(role='historical-baseline-'+role,**program))
    rows.append(dict(role='historical-reference',sha256=load(root/'Proofs/Regression/old-closure.json')['binary']))
    rows.append(dict(role='staged-rust-tests',**load(root/'Proofs/Tests/receipt.json')['testExecutable']))
    for role,program in load(root/'Proofs/Historical/selector-provenance.json')['programs'].items():
        rows.append(dict(role='selector-'+role,**program))
    verifier = load(root / 'Proofs/Zebra/expired.run.json')['binary']
    rows.append(dict(role='modern-transition',**verifier))
    for line in (root/'Proofs/Historical/reprocessing-dependencies.sha256').read_text().splitlines():
        sha,path = line.split(maxsplit=1)
        if Path(path).name in ('historical_branch_probe','historical-canopy-reference','sha256-batch','blake2b256-batch'):
            rows.append(dict(role='historical-replay-'+Path(path).name,sha256=sha))
    # Generators are not candidate providers, nor verification/commit services.
    for role,sha in [('fixture-bonsai','9cd6bbd96c58c71f211c9e851ef29f52672e3a40c7d859be8fd3cb4bcae66b68'),
                     ('fixture-shielded',load(root/'LiveFixtures/v6/receipts.json')['factorySha256']),
                     ('fixture-tree','19ce53fb9e8aa4de4d407b954d5e3aaca03ec11b8ab43ee164b6f4be9e666be6'),
                     ('fixture-miner','5c310270214ec393b4712350406f283d4f045c1cc599b954e8966eb33e89cc6f')]:
        rows.append(dict(role=role,sha256=sha))
    return rows


def report(root, source):
    transcript = reader.runtime.transcript(root)
    domains = reader.queries.derive(root,transcript)
    matrix = reader.matrix(root,source,transcript,domains)
    return {'matrix':matrix,'challenges':challenges.controls(root,matrix,transcript,domains)}


def reader_tree(files):
    return {name.removeprefix('adapter/'):identity.info(path) for name,path in files.items() if name.startswith('adapter/')}


def release_reader(archive):
    require(archive.name.endswith('.tar.xz'),'use tar/xz')
    trusted = current()
    members = reader_tree(trusted)
    files = {name:trusted['adapter/'+name] for name in members}
    for name,path in files.items():
        transport.regular(path)
        capsule.content_check(name,path.read_bytes(),set())
    scope = dict(base='526eaf014d99cc525524e49fd332eac098ed553f',treeSha256=canonical_hash(members),members=members,
                 format='nu8-transition-reader-2',runtime='Python 3.11+ standard library')
    seal = transport.pack(archive,files,MANIFEST,capsule.json_bytes(scope))
    require(archive.stat().st_size <= capsule.LIMIT, 'reader distribution size')
    info = dict(identity.info(archive),archive=archive.name,manifestSha256=seal,
                treeSha256=scope['treeSha256'],base=scope['base'],members=len(members)+1)
    identity.dump(archive.with_suffix('').with_suffix('.json'),info)
    print(json.dumps(info,sort_keys=True),flush=True)


def issue(workspace,old,generation,archive):
    require(archive.name.endswith('.tar.xz'),'use tar/xz')
    root = workspace / 'worker'
    files = inputs(workspace,old,generation)
    result = report(root,workspace / 'maintained')
    descriptor = archive.with_suffix('').with_suffix('.json')
    require(not descriptor.exists(), 'descriptor already exists')
    with tempfile.TemporaryDirectory() as temp:
        for name,obj in result.items():
            path = Path(temp).resolve() / (name+'.json')
            identity.dump(path,obj)
            files[path.name] = path
        details = {'format':'nu8-full-transition-2','members':content(files,root),'excluded':omitted(root),
                   'readerTree':canonical_hash(reader_tree(files)),
                   'architecture':'Darwin arm64 / aarch64-apple-darwin',
                   'external':{'cargo':'Registry archives, SDK, compilers and build caches omitted. See exact locks, graph, feature and compilation inventories.',
                      'native':'All provider and worker binaries excluded. No new executable may stand in for the producer.',
                      'lean':'Compiler, private module companions and runtime artifacts excluded by design. Hashes in audit inventories.',
                      'prefix':'Reprocessed receipt jobs H108-599; pre-NU5 applicability mapping. Existing historical providers identified, not rebuilt. No independent proof of native truth or public ancestry.',
                      'selector':'External combined-worker session cross only. Other sessions, provider builds and policy qualification remain with the issuer. Compare publication, not reference policy.',
                      'previous':'Historical component source and full supporting run are external under prior/descriptor.json. No reuse as acceptance.'},
                   'required':reader.required()}
        seal = transport.pack(archive,files,MANIFEST,capsule.json_bytes(details))
    require(archive.stat().st_size <= capsule.LIMIT, 'archive exceeds 200,000,000 bytes')
    obj = dict(identity.info(archive),archive=archive.name,manifestSha256=seal,members=len(files)+1,
               status=result['matrix']['status'],claim=result['matrix']['claim'],readerTree=details['readerTree'],
               required=details['required'],challenges=len(result['challenges']))
    identity.dump(descriptor,obj)
    print(json.dumps(obj,sort_keys=True),flush=True)


def verify(archive,descriptor):
    desc = load(descriptor)
    require(archive.name.endswith('.tar.xz') and archive.stat().st_size <= capsule.LIMIT and
            desc['archive'] == archive.name and identity.info(archive) == {k:desc[k] for k in ('bytes','sha256')},
            'wrong distribution or size')
    with tempfile.TemporaryDirectory() as temp:
        base = Path(temp).resolve() / 'relocated'
        transport.unpack(archive,base,MANIFEST,desc['manifestSha256'])
        manifest = load(base / MANIFEST)
        rows = manifest['members']
        exact(transport.archive_files(base),set(rows)|{MANIFEST},'archive membership')
        require(manifest['format'] == 'nu8-full-transition-2' and desc['members'] == 1+len(rows), 'descriptor scope')
        exact(manifest['required'],reader.required(),'scenario inventory')
        exact(desc['required'],manifest['required'],'descriptor scenario inventory')
        root = base / 'evidence'
        files = {k:base / k for k in rows}
        exact(content(files,root),rows,'member bytes or digest')
        exact(manifest['excluded'],omitted(root),'producer exclusions')
        trusted = current()
        exact({k:v for k,v in rows.items() if k.startswith('adapter/')},
              {k:identity.info(path) for k,path in trusted.items()},'reader and adapter identity')
        tree = canonical_hash(reader_tree(trusted))
        exact([desc['readerTree'],manifest['readerTree'],desc['claim']],[tree,tree,reader.CHECKPOINT],
              'wrong external reader or claim')
        regenerated = report(root,base / 'source')
        for name,value in regenerated.items():
            exact(value,load(base / (name+'.json')),name+' replay')
        exact([desc['status'],desc['challenges']],[regenerated['matrix']['status'],len(regenerated['challenges'])],
              'descriptor conclusions')
        result = regenerated['matrix']
        print('Detached integrity and replay verified:',json.dumps(desc,sort_keys=True))
        print('Stronger history obligation:',json.dumps(result['applicability']['strongerOrigin'],sort_keys=True))
        print('Earlier failures not credited:',json.dumps([o['id'] for r in result['observations']
              for o in r['obligations'] if o['status']!='reached']))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    commands = p.add_subparsers(dest='operation',required=True)
    collect = commands.add_parser('query-inputs')
    collect.add_argument('--evidence',required=True,type=Path)
    collect.add_argument('--provider',required=True,type=Path)
    build = commands.add_parser('issue')
    build.add_argument('--workspace',required=True,type=Path)
    build.add_argument('--prior',required=True,type=Path)
    build.add_argument('--generation',required=True,type=Path)
    release = commands.add_parser('reader')
    release.add_argument('archive',type=Path)
    build.add_argument('archive',type=Path)
    check = commands.add_parser('verify')
    check.add_argument('archive',type=Path)
    check.add_argument('descriptor',type=Path)
    args = p.parse_args()
    if args.operation == 'query-inputs':
        root = args.evidence.resolve()
        reader.queries.derive(root,reader.runtime.transcript(root),executable=args.provider.resolve())
    elif args.operation == 'issue':
        issue(args.workspace.resolve(),args.prior.resolve(),args.generation.resolve(),args.archive.absolute())
    elif args.operation == 'reader':
        release_reader(args.archive.absolute())
    else:
        verify(args.archive,args.descriptor)


if __name__ == '__main__':
    main()
