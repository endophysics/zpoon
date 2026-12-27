"""Verify a relocated Sapling GroupHash packet without a checkout or SDK."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import tarfile

import controls
import sdk
import vectors as v
from audit import MODULES, ORDINARY, project
from lean_artifacts import CORE_MODULES, PACKAGE_MODULES, PROJECT_MODULES, expected_git_packages
from lean_header import read_header
from provenance import commit_tree, verify as verify_provenance
from review_transport import archive_files, digest, regular, relative, unique, unpack

INDEX = 'index.json'
SCHEMA = 'sapling-grouphash-qualification.v2'
ORIGINAL_INDEX = 'c84563e8ff5bf32b8445a06565cf3be2fbcf3f569cc65b2706e864082629f47c'
OBSERVED_REV = '4ea2c8109bd22413db57c3378c1541f1bb9ef74a'
PROOF_EXPORT = '1d142d673de80e4e8523f6d466e17831fad2d898a5e1fc93b64d29ab2f98c7f8'
PUBLIC_REPORT = '03c2d32e68566a5f9adc5b276a50e9fe824a30ad24d55cb47c33622f7757183b'
NATIVE_RECEIPTS = {
    # Original independent build/run observations, before the common target
    # path was reused for the second build. Neither binary ships in the packet.
    'sdk': ('017268ddcb88174f0f1281a9182d43dbcce4999e86675143ae28d3b6351f7c48',
            '0d1f5ea28f0e3e29d31e440769bc7c1ad8c80f7c3777140fd08c7590f72a803e',
            '922f6ecc4d121a9bfb2d9eb2c201e77464db4c2b3983744563778605cccbc921',
            '7b16b448b0d46eb3a6f5375301f211da7776c2aae65906729aa1039fcaccc890'),
    'sdk-search': ('caad3843eb914ae6b892ddb61cbecdf6d84bb08c957658ece5f5747a0b26cd68',
                   '62e3785ed0d719f7ad3ed42e467d0f7c91f2ab8c501e95a512930b24ae5479f8',
                   '366f532733d6716007bd7fd997c5b53ec39fb1fed1c9a5fed0492573764913ed',
                   'a8a2507ca7d7627fdc2271aa13ae45f3be9be0cded0be3d4c82378387bdec0eb')
}
PLANNING = '3732963ce39a39398dd32a319c5f6e7d9a0b4cc5ea453c901fa736d77f54d4df'
BASE = '2c5995a75aa2caab05aa4b3def478b6b65f31891'
PUBLIC_REV = 'd535e09cf894b5675d1db4685aa5994c8c73e16c'
LEAN_VERSION = '6be762c4573d467cf3159beda61a8e74cc269a36'
CLIENT_OUTPUT = 'ok: Sapling binary first success at 1; SpendAuth and segment 4 encodings\n'
GROUP = 'Zcash.Primitives.Jubjub.GroupHash'
LANES = ('lean', 'sdk', 'sdk-search')
TOOL = 'tools/sapling_grouphash/'


def require(ok, label):
    v.require(ok, label)


def bad_json(token):
    raise ValueError(f'not a JSON number: {token}')


def parse(data):
    return json.loads(data, object_pairs_hook=unique, parse_constant=bad_json, parse_float=bad_json)


def rows(path):
    data = path.read_bytes()
    require(data.endswith(b'\n'), 'unterminated rows: ' + path.name)
    return list(map(parse, data.splitlines()))


def identity(path):
    return {'sha256': digest(path), 'bytes': path.stat().st_size}


def equal(actual, expected, label):
    require(v.wire(actual) == v.wire(expected), label)


def check_membership(root, expected):
    path = root / INDEX
    regular(path)
    require(digest(path) == expected, 'wrong pinned index')
    idx = parse(path.read_bytes())
    require(idx['schema'] == SCHEMA and idx['source']['base'] == BASE and idx['source']['public'] == PUBLIC_REV and
            idx['original_index'] == ORIGINAL_INDEX, 'wrong packet scope')
    equal(sorted(archive_files(root)), sorted({INDEX, *idx['files']}), 'wrong actual subset membership')
    for name, valid in idx['files'].items():
        member = root / relative(name)
        regular(member)
        require(identity(member) == valid, 'membership: ' + name)
    return idx


def check_run(raw, lane):
    run = parse((raw / (lane + '.json')).read_bytes())
    require(run['exit'] == 0 and run['program']['bytes'] > 0 and re.fullmatch('[a-f0-9]{64}', run['program']['sha256'])
            and 'arm64' in run['program']['format'], lane + ': wrong program identity')
    for kind in ('stdout', 'stderr', 'stdin'):
        require(run['streams'][kind] == identity(raw / f'{lane}.{kind}'), lane + ': substituted ' + kind)
    return run


def check_native(raw, lane, run):
    build = check_run(raw, lane + '-build')
    ordinary = lane == 'sdk'
    actor = '$SOURCE/' + TOOL + 'native' if ordinary else '$QUALIFICATION/build/exposed'
    target = '$QUALIFICATION/build/native'
    features = [] if ordinary else ['sdk-search']
    flags = ['--locked'] if ordinary else ['--features', 'sdk-search']
    manifest = actor + '/Cargo.toml'
    require(build['argv'] == ['cargo','+1.91.0','build','--offline','--message-format=json','--target-dir',target,
                              *flags,'--manifest-path',manifest] and build['cwd'] == actor and build['pathNormalization'],
            lane + ': wrong Cargo build selection')
    events = rows(raw / (lane + '-build.stdout'))
    finished = [r for r in events if r['reason'] == 'build-finished']
    require(finished == [{'reason':'build-finished','success':True}], lane + ': native build not observed')
    artifacts = [x for x in events if x['reason'] == 'compiler-artifact']
    binaries = [x for x in artifacts if x.get('executable')]
    # Dependencies may have build scripts; only this package built a bin.
    products = [x for x in binaries if x['target']['kind'] == ['bin']]
    product, = products
    exe = target + '/debug/sapling-grouphash-observe'
    require(product['target']['name'] == 'sapling-grouphash-observe' and
            product['package_id'] == f'path+file://{actor}#sapling-grouphash-observe@0.1.0' and
            product['manifest_path'] == manifest and product['target']['src_path'] == actor + '/src/main.rs' and
            product['features'] == features and product['executable'] == exe and product['filenames'] == [exe] and
            run['argv'] == [exe] and run['cwd'] == actor and not run['pathNormalization'],
            lane + ': Cargo artifact is not the selected executable')
    sapling, = [x for x in artifacts if x['target']['name'] == 'sapling_crypto']
    if ordinary:
        require(sapling['package_id'] == 'registry+https://github.com/rust-lang/crates.io-index#sapling-crypto@0.9.0' and
                sapling['manifest_path'].startswith('$CARGO_HOME/registry/src/') and
                sapling['manifest_path'].endswith('/sapling-crypto-0.9.0/Cargo.toml'),
                lane + ': wrong registry GroupHash producer')
    else:
        crate = actor + '/sapling-crypto'
        require(sapling['package_id'] == 'path+file://' + crate + '#0.9.0' and
                sapling['manifest_path'] == crate + '/Cargo.toml' and
                sapling['target']['src_path'] == crate + '/src/lib.rs' and not sapling['features'],
                lane + ': wrong exposed helper producer')
    expect_run, expect_build, expect_exe, _ = NATIVE_RECEIPTS[lane]
    require(run['program']['sha256'] == expect_exe, lane + ': wrong original executable identity')
    require(digest(raw / (lane + '.json')) == expect_run and digest(raw / (lane + '-build.json')) == expect_build,
            lane + ': wrong original build/run receipt')


def public_path(module):
    ns = module.partition('.')[0]
    group = PROJECT_MODULES[ns]
    path = Path('lean') / group / Path(*module.split('.')).with_suffix('.lean')
    return path.as_posix()


def hash_hex(value):
    return isinstance(value, str) and re.fullmatch('[0-9a-f]{64}', value) is not None


def check_public(root, trees, public_tree):
    raw = root / 'raw'
    manifest, = parse((raw / 'public.json').read_bytes())
    zk, = (p for p in manifest['manifest']['packages'] if p['name'] == 'zcashLean')
    require(zk['rev'] == zk['inputRev'] == PUBLIC_REV and zk['subDir'] == 'lean' and zk['type'] == 'git' and
            zk['url'] == 'file://$SOURCE', 'public consumer source selection')
    require(manifest['client'] == 'SaplingGroupHashClient' and manifest['target'] == 'sapling_grouphash_client'
            and manifest['executable_bytes'] > 0 and re.fullmatch('[a-f0-9]{64}',manifest['executable_sha256'])
            and LEAN_VERSION in manifest['toolchain_version'], 'public consumer product')
    run = parse((raw / 'public-run.json').read_bytes())
    require(run['exit'] == 0 and run['architecture'] == 'arm64' and
            run['linkedProgram'] == {'bytes': manifest['executable_bytes'],'sha256': manifest['executable_sha256']}
            and run['report'] == identity(raw / 'public.json'), 'public executable receipt')
    require(manifest['linked']['output'] == manifest['interpreted']['output'] == CLIENT_OUTPUT,
            'unexecuted or changed public consumer')
    log = (raw / 'public.log').read_text()
    require(log.count(CLIENT_OUTPUT) == 2 and 'network sandbox: verified; original checkout and sibling reads denied' in log,
            'missing isolated public executions')
    modules = manifest['sources']
    client = 'SaplingGroupHashClient'
    package = root / 'source'
    reached = {client}
    pending = [client]
    project_path = '$CLIENT/.lake/packages/zcashLean/lean'
    expected = []
    packages = manifest['manifest']['packages']
    require({p['name']: p for p in packages if p['name'] != 'zcashLean'} ==
            expected_git_packages(inherited=True) and len(packages) == 1 + len(expected_git_packages()),
            'public dependency lock changed')
    for module in pending:
        require(module in modules, 'public import graph missing node: ' + module)
        node = modules[module]
        if module == client:
            name = 'examples/public/' + client + '.lean'
            installed = '$CLIENT/' + client + '.lean'
        else:
            name = public_path(module)
            installed = project_path + '/' + name.removeprefix('lean/')
        earlier = root / 'public-source' / name
        contents = (earlier if earlier.is_file() else package / name).read_bytes()
        trees.bind(public_tree, name, contents)
        header = read_header(contents.decode())
        require(node['source'] == installed and node['source_sha256'] == digest(earlier if earlier.is_file() else package / name)
                and node['module_header'] == header.is_module and node['prelude'] == header.prelude,
                'public import provenance: ' + module)
        edges = [] if header.prelude else [
            dict(module='Init', phase=p, exported=True, import_all=False, implicit=True)
            for p in ('ordinary','meta')]
        edges.extend(dict(module=e.module, phase='meta' if e.meta else 'ordinary', exported=e.exported,
                          import_all=e.import_all, implicit=False) for e in header.imports)
        equal(node['imports'], edges, 'public import edges changed: ' + module)
        for edge in edges:
            dep = edge['module']
            ns = dep.partition('.')[0]
            require(ns != 'Tests' and not dep.startswith(('Zcash.Runtime.', 'Zcash.Validation.', 'Zcash.Chain.',
                                                           'Zcash.Experimental.', 'Zcash.Meta.')),
                    'public imports crossed primitive boundary')
            if ns in PROJECT_MODULES:
                if dep not in reached:
                    reached.add(dep)
                    pending.append(dep)
                owner, prefix = 'package', project_path + '/.lake/build/lib/lean/'
            elif ns in PACKAGE_MODULES:
                owner = PACKAGE_MODULES[ns]
                prefix = f'$CLIENT/.lake/packages/{owner}/.lake/build/lib/lean/'
            else:
                require(ns in CORE_MODULES, 'unknown public dependency: ' + dep)
                owner, prefix = 'toolchain', '$LEAN_TOOLCHAIN/lib/lean/'
            artifact = prefix + dep.replace('.', '/') + '.olean'
            expected.append((dict(importer=module, **edge), owner, artifact))
    require(reached == modules.keys(), 'extra public import graph nodes')
    bindings = manifest['bindings']
    require(len(bindings) == len(expected), 'public artifact binding inventory')
    by_importer = {module: [] for module in reached}
    for binding in bindings:
        by_importer[binding['importer']].append(binding)
    indexed = {}
    for edge, owner, artifact in expected:
        bound = by_importer[edge['importer']].pop(0)
        require(all(bound[k] == v for k,v in edge.items()) and bound['artifact'] == artifact and
                bound['artifact_root'] == owner and hash_hex(bound['artifact_sha256']),
                'public resolved artifact: ' + edge['module'])
        regions = {r['path']:r['sha256'] for r in bound['available_regions']}
        permitted = {artifact + '.server', artifact + '.private',
                     artifact.removesuffix('.olean') + '.ir', artifact.removesuffix('.olean') + '.ir.sig'}
        require(len(regions) == len(bound['available_regions']) and regions.keys() <= permitted and
                all(map(hash_hex,regions.values())) and
                (owner != 'package' or regions.keys() == permitted), 'public artifact region inventory: ' + artifact)
        resolved = (bound['artifact_sha256'],regions)
        require(indexed.setdefault(artifact,resolved) == resolved, 'contradictory public artifact identity: ' + artifact)
    require(digest(raw / 'public.json') == PUBLIC_REPORT, 'wrong original public resolver observation')


def check_audit(root):
    observed = root / 'raw/proof-audit.json'
    audit = parse(observed.read_bytes())
    required = {GROUP + n for n in ('.groupHash_iff', '.groupHash_refused', '.groupHash_subgroup',
                '.findGroupHashAudited_iff', '.findGroupHash_complete', '.findGroupHash_refused',
                '.valueGenerator', '.randomnessGenerator', '.spendGenerator', '.provingGenerator',
                '.positionGenerator', '.noteRandomnessGenerator', '.segmentBase_derived', '.protocolBases')}
    required |= {GROUP + '.mix_protocol', GROUP + '.domainLaws_of_noteCommit',
                 'Zcash.Primitives.RedJubjub.valueCommit_protocol', 'Zcash.Primitives.RedJubjub.Role.base_derived',
                 'Zcash.Primitives.RedJubjub.bindingKey_protocol',
                 'Zcash.Validation.Historical.RedJubjub.Use.protocolDerived',
                 'Zcash.Validation.Historical.RedJubjub.Use.protocolHiddenBalance'}
    selected, closed = audit['roots_selected'], audit['closure']
    require(audit['roots'] == MODULES and required <= selected.keys(), 'missing elaborated statement')
    for name, row in selected.items():
        require(name == row['name_text'] and row['home_module'] in MODULES and
                row['home_module'] in audit['artifacts'] and name in closed,
                'missing elaborated declaration: ' + name)
        require(set(row['axioms']) <= ORDINARY, 'new selected axiom: ' + name)
        require(name not in required or (row['exported'] and row['visibility'] == 'public' and not row['meta']),
                'required theorem is not publicly exported: ' + name)
        equal(project(row), closed[name], 'selected/closure projection differs: ' + name)
    seen = set(selected)
    pending = list(seen)
    scan = '_private.' + GROUP + '.0.' + GROUP + '.scan'
    ctor = 'Zcash.Primitives.Historical.JobKind.ctorIdx'
    for name in pending:
        row = closed[name]
        require(set(row['axioms']) <= ORDINARY and not row['integrity_violations'], 'new transitive trust: ' + name)
        require(row['kind'] != 'thm' or 'proof_term_hash' in row, 'missing theorem proof identity: ' + name)
        c = row['compiler']
        # Only the existing JobKind compiler-generated constructor-index hook
        # and the structural recursion lowering of the total scan are present.
        require(not c['unsafe'] and not c['extern'] and
                (not c['implemented_by'] or (name == ctor and c['implemented_by'] == ctor + '._impl')) and
                (not c['partial'] or (name == scan + '._unsafe_rec' and c['compiler_lowering_of'] == scan)) and
                (not c['compiler_lowering_of'] or (name == scan + '._unsafe_rec' and c['partial'])),
                'unapproved transitive runtime hook: ' + name)
        for dep in (*row['semantic_dependencies'], *row['proof_dependencies']):
            require(dep in closed, 'missing transitive proof dependency: ' + dep)
            if dep not in seen:
                seen.add(dep)
                pending.append(dep)
    require(seen == closed.keys(), 'nonreachable proof export records')
    for module, paths in audit['artifacts'].items():
        require('.olean' in paths and '.trace' in paths and
                all(re.fullmatch('[a-f0-9]{64}', h) for h in paths.values()), 'artifact group: ' + module)
    require(digest(observed) == PROOF_EXPORT, 'wrong elaborated proof/artifact observation')
    run = parse((root / 'raw/proof-reexport.json').read_bytes())
    require(run['source'] == OBSERVED_REV and run['exit'] == 0 and
            run['stdout'] == identity(observed) and run['stderr'] == identity(root / 'raw/proof-reexport.stderr'),
            'proof reexport receipt')


def check_native_sources(raw, archive, checksums):
    locked = {}
    for c, version in sdk.VERSIONS.items():
        name = f'{c}-{version}'
        with tarfile.open(archive / (name + '.crate'), 'r:gz') as package:
            locked[name] = {Path(m.name).relative_to(name).as_posix(): sha256(package.extractfile(m).read()).hexdigest()
                            for m in package if m.isfile()}
    for lane in ('sdk','sdk-search'):
        providers = parse((raw / (lane + '.sources.json')).read_bytes())
        ledger = {}
        for row in rows(raw / (lane + '-build.stdout')):
            if row['reason'] != 'compiler-artifact':
                continue
            if row['package_id'].startswith('registry+'):
                name = Path(row['manifest_path']).parent.name
                require(name in checksums and providers[name]['crate'] == checksums[name],
                        'wrong built SDK crate: ' + name)
                if name in locked:
                    equal(providers[name]['files'], locked[name], 'wrong built SDK file identities: ' + name)
            elif row['target']['name'] == 'sapling_crypto':
                name = 'sapling-crypto-exposure'
                require(lane == 'sdk-search' and
                        providers[name]['manifest'] == locked['sapling-crypto-0.9.0']['Cargo.toml'],
                        'wrong exposed SDK source manifest')
            else:
                continue
            require(providers[name]['features'] == row['features'], 'wrong built SDK features: ' + name)
            ledger[name] = providers[name]
        equal(ledger,providers,lane + ': built SDK source inventory')
        require(digest(raw / (lane + '.sources.json')) == NATIVE_RECEIPTS[lane][3],
                lane + ': wrong original Cargo source ledger')


def check(root, expected, bootstrap=None):
    idx = check_membership(root, expected)
    if bootstrap is not None:
        record = parse(bootstrap.read_bytes())
        require(record['reader'] == idx['source']['reader'] and digest(bootstrap) == idx['bootstrap']['index_sha256'],
                'wrong independently selected reader')
    trees, public_tree = verify_provenance(root, idx['source'])
    require(idx['source']['observation'] == OBSERVED_REV, 'wrong original observation revision')
    commit_tree((root / 'reader-source-object.txt').read_bytes(), idx['source']['reader'])
    data, raw, source = (root / name for name in ('inputs','raw','source'))
    require(digest(data / 'planning.json') == PLANNING, 'planning expectations changed')
    require(identity(source / 'requirements/current-contract.json') == idx['baseline_contract'],
            'baseline contract changed')
    planning = v.selected_rows(data)
    cases = list(v.cases(data))
    matrix = {}
    require((raw / 'lean-version.stdout').read_text().find(LEAN_VERSION) != -1 and
            'host: aarch64-apple-darwin' in (raw / 'rustc-version.stdout').read_text() and
            'rustc 1.91.0' in (raw / 'rustc-version.stdout').read_text(), 'producer toolchain')
    for lane in LANES:
        run = check_run(raw, lane)
        chosen = [q for q in cases if lane == 'lean' or
                  (lane == 'sdk' and q['op'] != 'search-model') or (lane == 'sdk-search' and q.get('fixed'))]
        expected_rows = [v.expect(q, data, planning, lane) for q in chosen]
        equal(rows(data / (lane + '.expected')), expected_rows, lane + ': wrong frozen independent expectations')
        equal(rows(raw / f'{lane}.stdin'), chosen, lane + ': missing/replaced requests')
        actual = rows(raw / f'{lane}.stdout')
        require(len(actual) == len(expected_rows), lane + ': missing/replaced results')
        for got, want in zip(actual, expected_rows, strict=True):
            equal(got, want, lane + ': semantic mismatch at ' + want['original']['id'])
        require(not (raw / f'{lane}.stderr').read_bytes(), lane + ': unexpected stderr')
        matrix[lane] = len(actual)
        if lane == 'lean':
            require(run['program']['entry'] == identity(source / TOOL / 'Observe.lean'), 'Lean entry-point identity')
        else:
            check_native(raw, lane, run)
    archive = data / 'sdk'
    production = source / 'crates/offline-native/Cargo.lock'
    expected_crates = sdk.archives(production, source / TOOL / 'native/Cargo.lock', archive)
    require((archive / 'expose-find.patch').read_bytes() == sdk.exposure(archive), 'SDK helper source changed')
    check_native_sources(raw, archive, expected_crates)
    compare = list(controls.observations(data))
    equal(rows(data / 'controls.jsonl'), compare, 'changed semantic controls')
    check_public(root, trees, public_tree)
    require(archive_files(root / 'git-trees') == set(trees.seen), 'Git tree evidence inventory mismatch')
    check_audit(root)
    return {'rows': matrix, 'controls': len(compare), 'reader': 'relocated semantic readback',
            'status': 'verified'}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('archive', type=Path)
    cli.add_argument('destination', type=Path)
    cli.add_argument('expected_index_sha256')
    args = cli.parse_args()
    unpack(args.archive, args.destination, INDEX, args.expected_index_sha256)
    bootstrap = Path(__file__).resolve().parents[1] / 'bootstrap.json'
    print(v.wire(check(args.destination.resolve(), args.expected_index_sha256, bootstrap)).decode(), end='')
