"""Export or reconsume an N2 qualification; verification is read-only, not a build."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'zip219-review.json'


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='operation', required=True)
    make = commands.add_parser('export')
    make.add_argument('run', type=Path)
    make.add_argument('archive', type=Path)
    make.add_argument('--contracts', action='append', type=Path, required=True)
    check = commands.add_parser('verify')
    check.add_argument('--manifest-sha256', required=True)
    check.add_argument('--issued-root', type=Path, default=ROOT, help='unchanged extracted campaign')
    return parser.parse_args()


if __name__ == '__main__':
    args = arguments()
    if args.operation == 'verify':
        # A detached reader uses the issued oracle, source assemblers and pins,
        # never a different checkout's definitions or its build products.
        ROOT = args.issued_root.resolve(strict=True)
        if hashlib.sha256((ROOT / MANIFEST).read_bytes()).hexdigest() != args.manifest_sha256:
            raise ValueError(f'bad dependency: {MANIFEST}')
        sys.path.insert(0, str(ROOT / 'tools'))

import integrity
from observations import canonical_hash, identity, sha256, source_inventory
from qualification import MANDATORY_CASES, parse_unittest_count
from v5_cases import VECTOR_MAIN_687113
from v7_mutation_audit import Context, require
from v7_reference import compare
import zip219_qualification as gate
import zip219_preservation as guards

EMBEDDED = 'examples/downstream/lake-manifest.json'
VENDOR = 'vendor/zebra'
EVIDENCE = 'zip219-evidence.json'


def load(path):
    return json.loads(path.read_bytes())


def content(item):
    return {k: item[k] for k in ('bytes', 'sha256')}


def disposition(receipt, report, root, output):
    """Classify by exact identities, never by scanning a development output tree."""
    binding, preservation = report['context'], report['preservation']
    corpus = Path(preservation['corpus'])
    external = {'vendor': load(ROOT / 'requirements/vendor-zebra.json'),
                'toolchain': binding['toolchain'], 'python': preservation['python'],
                'fullCorpus': preservation['corpusInputs']}
    rebuild = [*report['buildOutputs'].values(), preservation['mutantOlean']]
    retained = {}
    for item in [*receipt['artifacts'], *binding['normative']]:
        if item in rebuild or item in (preservation['lake'], preservation['python']):
            continue
        path = Path(item['path'])
        if path.is_relative_to(output):
            name = Path('evidence') / path.relative_to(output)
        elif item in preservation['corpusInputs']:
            name = Path('corpus') / path.relative_to(corpus)
        else:
            name = path.relative_to(root)
        require(retained.setdefault(str(name), content(item)) == content(item), f'conflicting dependency: {name}')
    return {'retained': retained, 'external': external, 'rebuildOnly': rebuild,
            'state': 'rebuild only: replay the full pinned NU7 corpus for native candidate files and state'}


def export(output, archive, contracts):
    output = output.resolve(strict=True)
    receipt, report = load(output / 'receipt.json'), load(output / EVIDENCE)
    require(receipt['status'] == 'passed' and receipt['gate'] == gate.GATE, 'not a passed ZIP 219 receipt')
    inventory = source_inventory(ROOT)
    require(canonical_hash(inventory) == report['context']['sourceSha256'], 'source changed since qualification')
    sources = dict(inventory)
    require(len(sources) == len(inventory), 'ambiguous source names')
    plan = disposition(receipt, report, ROOT, output)
    corpus = Path(report['preservation']['corpus'])
    embedded = ROOT / EMBEDDED
    manifest = {'schema': 'zpoon.zip219.review.v2', 'sourceSha256': canonical_hash(inventory),
                'sources': sources, 'contractDigest': report['contractDigest'], 'dependencies': plan,
                'embedded': {EMBEDDED: {**content(identity(embedded)), 'utf8': embedded.read_bytes().decode()}},
                'supplement': {}}
    files = {name: ROOT / name for name in sources if name not in (VENDOR, EMBEDDED)}
    for name in plan['retained']:
        prefix, _, suffix = name.partition('/')
        files[name] = {'evidence': output, 'corpus': corpus}[prefix] / suffix if prefix in ('evidence', 'corpus') else ROOT / name
    supplements = {'evidence/receipt.json': output / 'receipt.json', str(VECTOR_MAIN_687113): ROOT / VECTOR_MAIN_687113,
                   'corpus/blocks/0000000108.raw': corpus / 'blocks/0000000108.raw'}
    for i, directory in enumerate(contracts):
        for name in ('contract.diff', 'contract-update.log'):
            supplements[f'contracts/{i}/{name}'] = directory / name
    for name, path in supplements.items():
        manifest['supplement'][name] = content(identity(path))
        files[name] = path
    data = (json.dumps(manifest, sort_keys=True, indent=2) + '\n').encode()
    with tarfile.open(archive, 'x:gz') as package:
        for name, path in sorted(files.items()):
            require(path.is_file() and not path.is_symlink(), f'missing or indirect dependency: {name}')
            require(not Path(name).is_absolute() and '..' not in Path(name).parts, f'bad archive path: {name}')
            package.add(path, arcname=name, recursive=False)
        header = tarfile.TarInfo(MANIFEST)
        header.size = len(data)
        package.addfile(header, io.BytesIO(data))
    return hashlib.sha256(data).hexdigest()


def check_file(name, expected):
    require(not Path(name).is_absolute() and '..' not in Path(name).parts, f'bad dependency path: {name}')
    path = ROOT / name
    require(path.is_file() and path.resolve() == path, f'missing or indirect dependency: {name}')
    require(sha256(path) == expected['sha256'] and path.stat().st_size == expected.get('bytes', path.stat().st_size),
            f'bad dependency: {name}')


def control_summary(output, label):
    transcript = ''.join((output / f'{label}.{stream}.log').read_text() for stream in ('stdout', 'stderr'))
    total, skipped = parse_unittest_count(transcript, label)
    passed = re.findall(r'^(test_\w+) \(__main__\.\w+\.\1\) \.\.\. ok$', transcript, re.MULTILINE)
    require(skipped == 0 and transcript.rstrip().endswith('\nOK') and
            len(re.findall(r'^Ran ', transcript, re.MULTILINE)) == 1 and
            len(set(passed)) == len(passed) == total and MANDATORY_CASES[label + '.py'] <= set(passed),
            f'{label}: inconsistent control transcript')
    return dict(passedCases=sorted(passed), testsRun=total, executions=total, skipped=skipped)


def preservation_commands(root, origin, corpus, lake, python):
    # Reconstruct the v1 acquisition plan. These paths are arguments, not
    # files to resolve on the reviewing machine.
    mutant = origin / guards.MUTANT
    overlay = f"LEAN_PATH={origin / 'mutant'}:{root / 'lean/.lake/build/lib/lean'}"
    return {
        'historical-deposit': [str(root / gate.PROBE)],
        'preservation-domain': [lake, 'env', 'lean', 'Tests/HistoricalSourceDomain.lean'],
        'preservation-shielded': [lake, 'env', 'lean', 'Tests/WireV7Shielded.lean'],
        'preservation-raw': [str(root / guards.RAW)],
        'preservation-mutant-build': [lake, 'env', '/usr/bin/env', overlay, 'lean', f'--root={origin / "mutant"}',
                                      '-o', str(mutant.with_suffix('.olean')), str(mutant)],
        'preservation-bypass': [lake, 'env', '/usr/bin/env', overlay, 'lean', str(origin / guards.DRIVER)],
        'preservation-native': [python, '-B', str(root / 'tools/nu8_native_controls.py'),
                                '--binary', str(root / guards.NATIVE), '--profile', str(origin / 'profile-scheduled.json'),
                                '--corpus', str(corpus), '--output', str(origin / 'native')],
    }


def check_launches(receipt, report, manifest, ctx):
    """Build the original launch sequence independently of either recorded copy."""
    output, origin, root = ctx.directory, ctx.original_directory, ctx.original_root
    saved = report['preservation']
    corpus = Path(saved['corpus'])
    lake, python = ctx.lake, saved['pythonCommand']
    artifacts = receipt['artifacts']
    retained = manifest['dependencies']['retained']
    require(all(p.is_absolute() for p in (root, origin, corpus, Path(lake), Path(python))) and
            saved['lakeCommand'] == lake and saved['lake'] == report['context']['toolchain']['launcher'] and
            saved['python'] in artifacts and saved['lake'] in artifacts, 'foreign launch context')

    def evidence(name):
        return {'path': str(origin / name), **retained['evidence/' + name]}

    built = report['buildOutputs']
    require(set(built) == {gate.PROBE, guards.RAW, guards.NATIVE, gate.EXAMPLE, str(gate.handoff.PROOF)}
            and all(item['path'] == str(root / name) and item in artifacts for name, item in built.items())
            and compare(saved['nativeBinary'], built[guards.NATIVE]) and compare(saved['rawProbe'], built[guards.RAW]),
            'foreign probe or native build identity')
    require(compare(saved['corpusInputs'], [{'path': str(corpus / name), **retained['corpus/' + name]}
                                            for name in ('manifest.json', 'prefix.index.jsonl')]) and
            compare(saved['profiles'], {key: evidence(f'profile-{key}.json') for key in ('scheduled', 'omitted', 'null')}),
            'foreign corpus or preservation profile')
    require(compare(saved['mutantSource'], evidence(guards.MUTANT)) and compare(saved['driver'], evidence(guards.DRIVER))
            and saved['mutantOlean']['path'] == str((origin / guards.MUTANT).with_suffix('.olean'))
            and saved['mutantOlean'] in artifacts and (output / guards.MUTANT).read_text() == guards._mutant(ROOT)
            and (output / guards.DRIVER).read_text() == guards.DRIVER_TEXT, 'foreign guard bypass inputs')

    def launch(label, command, *, cwd=None, timeout=None, stdin=None):
        stage = dict(label=label, command=command, exitCode=0,
                     stdout=evidence(f'{label}.stdout.log'), stderr=evidence(f'{label}.stderr.log'))
        if cwd is not None:
            stage['cwd'] = str(cwd)
        if timeout is not None:
            stage.update(timeoutSeconds=timeout, timedOut=False)
        if stdin is not None:
            stage['stdin'] = evidence(stdin)
        return stage

    def group(actual, expected, name):
        require(len(actual) == len(expected), f'{name}: wrong launch count')
        for record, stage in zip(actual, expected, strict=True):
            require(compare(record, stage), f"{stage['label']}: failed or foreign invocation")

    digest = manifest['contractDigest']
    builds = []
    for label, (cwd, command) in gate.commands(lake, digest).items():
        if label == 'zip219-contract':
            command = [python, *command[1:]]
        builds.append(launch(label, command, cwd=root / cwd.relative_to(ROOT), timeout=1200))
    group(report['stages'], builds, 'build')
    require(f'integrity contract {digest} (external expectation checked)' in
            (output / 'zip219-contract.stdout.log').read_text().splitlines(), 'missing contract success')
    dispatch = launch('zip219-reference', [str(root / gate.PROBE)], cwd=root / 'lean',
                      timeout=60, stdin='zip219-requests.jsonl')
    group([report['dispatch']], [dispatch], 'reference')
    preservation = [launch(label, command, timeout=600 if label == 'preservation-native' else 120,
                           stdin='historical-deposit.jsonl' if label == 'historical-deposit' else None)
                    for label, command in preservation_commands(root, origin, corpus, lake, python).items()]
    group(saved['commands'], preservation, 'preservation')

    # Generic unittest records were untimed and did not record cwd in v1.
    def control(label, *args):
        path = f'tests/{label}.py'
        script = dict(path=str(root / path), sha256=manifest['sources'][path], bytes=(ROOT / path).stat().st_size)
        stage = launch(label, [python, '-B', script['path'], *args, '-v'])
        stage.update(script=script, **control_summary(output, label))
        group([c for c in receipt['cases'] if c['label'] == label], [stage], label)
        return stage

    literals = control('zip219_reference_controls')
    runner = control('zip219_runner_controls', str(origin / EVIDENCE))
    by_name = {r['fault']: r for r in report['challenges']}
    coupled = by_name['coupled-zero-output']
    launches = [coupled['baselineElaboration']]
    for fault in gate.faults.FAULTS:
        row = by_name[fault.name]
        launches.append(row['execution'])
        if row is coupled:
            launches.append(row['omission'])
    launches.append(coupled['sourceCountermodel'])
    expected = [*builds, dispatch, literals, *(e['invocation'] for e in launches), *preservation, runner]
    require(compare(receipt['cases'], expected), 'missing, duplicate or substituted receipt invocation')
    for case in expected:
        for key in ('stdin', 'stdout', 'stderr'):
            if key in case:
                require(case[key] in artifacts, f"{case['label']}: unbound {key}")
    for record in launches:
        for key in ('unit', 'audit'):
            if key in record:
                require(record[key] in artifacts, f"unbound dependency: {record[key]['path']}")
    return literals['testsRun'], runner['testsRun']


def check_accounting(receipt, report, literals, runner):
    rows = report['referenceCases']
    hashes = gate.corpus.validate_inventory(rows)
    accounting = receipt['executionAccounting']
    require(accounting.get('unit') == 'experimental component and preservation observations', 'wrong accounting unit')
    require(compare(accounting.get('requestSha256ById'), hashes), 'request hash accounting mismatch')
    families = {'zip219-reference': len(rows), 'zip219-controls': len(report['controls']),
                'zip219-literals': literals, 'zip219-runner-controls': runner,
                'zip219-mutations': len(report['challenges']),
                'zip219-guards': sum(len(report['preservation'][k]) for k in
                                     ('shieldedGuards', 'rawCases', 'nativeCases', 'bypass', 'deposit'))}
    require(sorted(families) == sorted(gate.scenario()['required_families']) and all(n > 0 for n in families.values())
            and compare(receipt.get('families'), families), 'family accounting mismatch')
    require(compare(receipt.get('executions'), sum(families.values())), 'execution total mismatch')
    return families


def verify(expected_manifest):
    require(sha256(ROOT / MANIFEST) == expected_manifest, f'bad dependency: {MANIFEST}')
    manifest = load(ROOT / MANIFEST)
    require(manifest['schema'] == 'zpoon.zip219.review.v2', 'unknown ZIP 219 manifest')
    sources, plan = manifest['sources'], manifest['dependencies']
    for name, digest in sources.items():
        if name not in (EMBEDDED, VENDOR):
            check_file(name, {'sha256': digest})
    entry = manifest['embedded'][EMBEDDED]
    raw = entry['utf8'].encode()
    require(len(raw) == entry['bytes'] and hashlib.sha256(raw).hexdigest() == entry['sha256'] == sources[EMBEDDED],
            f'bad embedded dependency: {EMBEDDED}')
    require(sources[VENDOR] == plan['external']['vendor']['contentSha256'], 'bad external vendor identity')
    for group in (plan['retained'], manifest['supplement']):
        for name, item in group.items():
            check_file(name, item)
    output = ROOT / 'evidence'
    receipt, report = load(output / 'receipt.json'), load(output / EVIDENCE)
    accounting, binding = receipt['executionAccounting'], report['context']
    origin = Path(accounting['evidence']['path']).parent
    root = Path(binding['contract']['path']).parents[1]
    require(compare(receipt.get('schemaVersion'), 1), 'unsupported qualification receipt schema')
    require(receipt['status'] == 'passed' and receipt['gate'] == gate.GATE and receipt['failure'] is None,
            'invalid qualification result')
    require(compare(plan, disposition(receipt, report, root, origin)), 'receipt dependency coverage changed')
    require(canonical_hash(sorted(sources.items())) == binding['sourceSha256'] == accounting['sourceSha256']
            == manifest['sourceSha256'], 'source inventory mismatch')
    digest = integrity.read_contract(ROOT / 'requirements/current-contract.json')['digest']
    require(digest == manifest['contractDigest'] == report['contractDigest'] == accounting['contractDigest'],
            'foreign contract')
    for name, item in [(EVIDENCE, accounting['evidence']), (gate.AUDIT, accounting['audit'])]:
        require(item['path'] == str(origin / name) and item in receipt['artifacts'], f'unbound {name}')
    require(report['audit'] == accounting['audit'] and report['mutationInventory'] == accounting['mutations']
            and report['buildOutputs'][gate.PROBE] == accounting['probe'], 'foreign evidence or probe')
    audit = load(output / gate.AUDIT)
    gate.audit.validate(audit, binding)
    ctx = Context(output, binding['toolchain']['command'], audit, origin, root)
    gate.verify_observations(output, report)
    gate.verify_mutations(output, report, ctx)
    literals, runner = check_launches(receipt, report, manifest, ctx)
    corpus = ROOT / 'corpus'
    rows, _ = guards.native.checked_inputs(corpus, output / 'profile-scheduled.json')
    guards.verify_observations(output, report['preservation'], corpus, rows, report['buildOutputs'][guards.NATIVE]['sha256'])
    families = check_accounting(receipt, report, literals, runner)
    return {'sourceSha256': manifest['sourceSha256'], 'contractDigest': digest, 'manifestSha256': expected_manifest,
            'readerSha256': sha256(Path(__file__)), 'families': families, 'executions': sum(families.values()),
            'referenceRows': families['zip219-reference'], 'boundMutations': families['zip219-mutations'],
            'scope': 'retained observations only; no compilation, native state replay or full vendor rehash'}


if __name__ == '__main__':
    if args.operation == 'export':
        print(export(args.run, args.archive, args.contracts))
    else:
        print(json.dumps(verify(args.manifest_sha256), sort_keys=True))
