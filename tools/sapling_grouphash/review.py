"""Verify a relocated Sapling GroupHash packet without a checkout or SDK."""
import argparse
import json
from pathlib import Path
import re

import controls
import sdk
import vectors as v
from review_transport import archive_files, digest, regular, relative, unique, unpack

INDEX = 'index.json'
SCHEMA = 'sapling-grouphash-qualification.v1'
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
    require(idx['schema'] == SCHEMA and idx['source']['base'] == BASE and idx['source']['public'] == PUBLIC_REV
            and re.fullmatch('[0-9a-f]{40}', idx['source']['observation']), 'wrong packet scope')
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


def check_public(root):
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
    sources = manifest['sources']
    package = root / 'source'
    make = lambda name: package / 'lean' / Path(name.replace('.', '/')).with_suffix('.lean')
    for module, row in sources.items():
        if module.startswith('Zcash.'):
            path = make(module)
            earlier = root / 'public-source' / path.relative_to(package)
            if earlier.is_file():
                path = earlier
            require(digest(path) == row['source_sha256'], 'public import provenance: ' + module)
    require(not any(m.startswith(('Zcash.Validation.', 'Zcash.Chain.', 'Zcash.Experimental.', 'Zcash.Meta.')) for m in sources),
            'public imports crossed primitive boundary')
    require(digest(package / 'examples/public/SaplingGroupHashClient.lean') ==
            sources['SaplingGroupHashClient']['source_sha256'], 'wrong public client source')


def check_audit(root):
    audit = parse((root / 'raw/proof-audit.json').read_bytes())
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
    require(required <= selected.keys(), 'missing elaborated statement')
    for name, row in selected.items():
        require(name == row['name_text'] and row['home_module'] in audit['roots'] and
                row['home_module'] in audit['artifacts'] and name in closed and
                set(row['dependencies']['owned']) <= closed.keys() and not row['integrity_violations'],
                'missing proof/body dependencies: ' + name)
        require(row['compiler']['implemented_by'] is None and not row['compiler']['unsafe']
                and not row['compiler']['extern'], 'new unsafe/substituted root: ' + name)
    for name, row in closed.items():
        require(set(row['axioms']) <= {'Classical.choice','Quot.sound','propext'}, 'new axiom: ' + name)
    for module, paths in audit['artifacts'].items():
        require('.olean' in paths and '.trace' in paths and
                all(re.fullmatch('[a-f0-9]{64}', h) for h in paths.values()), 'artifact group: ' + module)


def check(root, expected):
    idx = check_membership(root, expected)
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
            check_run(raw, lane + '-build')
            finished = [r for r in rows(raw / (lane + '-build.stdout')) if r['reason'] == 'build-finished']
            require(finished == [{'reason':'build-finished','success':True}], lane + ': native build not observed')
    archive = data / 'sdk'
    production = source / 'crates/offline-native/Cargo.lock'
    expected_crates = sdk.archives(production, source / TOOL / 'native/Cargo.lock', archive)
    require((archive / 'expose-find.patch').read_bytes() == sdk.exposure(archive), 'SDK helper source changed')
    for name in ('sdk','sdk-search'):
        providers = parse((raw / (name + '.sources.json')).read_bytes())
        for c, version in sdk.VERSIONS.items():
            crate = f'{c}-{version}'
            if name == 'sdk-search' and c == 'sapling-crypto':
                require('sapling-crypto-exposure' in providers and crate not in providers, 'missing exposed SDK lane')
            else:
                require(providers[crate]['crate'] == expected_crates[crate], 'wrong built SDK crate: ' + crate)
    compare = list(controls.observations(data))
    equal(rows(data / 'controls.jsonl'), compare, 'changed semantic controls')
    check_public(root)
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
    print(v.wire(check(args.destination.resolve(), args.expected_index_sha256)).decode(), end='')
