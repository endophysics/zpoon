"""Export or verify ZIP 219 and selected V7 and fee observations without rebuilding."""
import argparse
import json
from pathlib import Path
import sys

TRUSTED = Path(__file__).resolve().parent
ROOT = TRUSTED.parent
MANIFEST = 'zip219-review.json'
SCHEMA = 'zpoon.zip219.review.v6'
SCOPE = 'retained observations only; no compilation, binary execution, native state replay or NU8 validation'
sys.path.insert(0, str(TRUSTED))
import review_transport as transport


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='operation', required=True)
    make = commands.add_parser('export')
    make.add_argument('run', type=Path)
    make.add_argument('archive', type=Path)
    make.add_argument('--contracts', action='append', type=Path, required=True)
    make.add_argument('--corpus', type=Path, required=True, help='original pinned NU7 corpus')
    make.add_argument('--shielded', type=Path, help='combined envelope and shielded gate output')
    make.add_argument('--transparent', type=Path, help='transparent gate using this exact shielded build')
    make.add_argument('--fees', type=Path, help='fees gate using this exact ZIP 219 output and shared V7 build')
    extract = commands.add_parser('unpack')
    extract.add_argument('archive', type=Path)
    extract.add_argument('destination', type=Path)
    extract.add_argument('--manifest-sha256', required=True)
    check = commands.add_parser('verify')
    check.add_argument('--manifest-sha256', required=True)
    check.add_argument('--issued-root', type=Path, required=True, help='unchanged extracted campaign')
    check.add_argument('--vendor', type=Path, required=True, help='independently provisioned Zebra tree')
    check.add_argument('--require-all', action='store_true', help='reject a component-only selection')
    return parser.parse_args()


if __name__ == '__main__':
    args = arguments()
    if args.operation == 'unpack':
        transport.unpack(args.archive, args.destination, MANIFEST, args.manifest_sha256)
        raise SystemExit(0)
    if args.operation == 'verify':
        ROOT = args.issued_root.resolve(strict=True)
        transport.regular(ROOT / MANIFEST)
        if transport.digest(ROOT / MANIFEST) != args.manifest_sha256:
            raise ValueError(f'bad dependency: {MANIFEST}')
        # Only the independently selected checker may run. Bind every module
        # before importing it with its original, now relocated data roots.
        transport.select_checker(ROOT, TRUSTED)
        sys.path[0] = str(ROOT / 'tools')

import integrity
from observations import identity, sha256, source_digest, source_inventory
from review_roles import Run, PREFIX, content, continuation, control_summary
from review_transport import load
from source_identity import vendor_content
from v5_cases import VECTOR_MAIN_687113
from v7_mutation_audit import Context, require
from v7_reference import compare
import zip219_qualification as gate
import zip219_preservation as guards

EMBEDDED = 'examples/downstream/lake-manifest.json'
VENDOR = 'vendor/zebra'
EVIDENCE = 'zip219-evidence.json'


def _sources(vendor):
    require(not vendor.is_symlink() and vendor.is_dir(), 'unavailable external Zebra tree')
    pin = load(ROOT / 'requirements/vendor-zebra.json')
    count, fingerprint = vendor_content(vendor)
    require(count == pin['fileCount'] and fingerprint == pin['contentSha256']
            and pin['revision'] == guards.native.SOURCE_PIN, 'unverified external Zebra contents')
    inventory = source_inventory(ROOT, vendor=vendor)
    sources = dict(inventory)
    require(len(sources) == len(inventory) and sources[VENDOR] == fingerprint,
            'ambiguous source names or changed vendor')
    require(sha256(ROOT / VECTOR_MAIN_687113) == sha256(vendor / VECTOR_MAIN_687113.relative_to(VENDOR)),
            'unverified Zebra vector')
    return sources, source_digest(inventory), pin


def _selection(outputs, corpus, source, digest):
    prior = None
    for name in PREFIX:
        if name in outputs:
            run = Run(name, ROOT, outputs[name], source, digest, corpus, prior=prior)
            if prior is None:
                prior = run
            yield run


def export(output, archive, contracts, corpus, shielded=None, fees=None, transparent=None):
    require(transparent is None or shielded is not None, 'transparent requires the shared V7 build')
    require(fees is None or shielded is not None, 'fees require the shared V7 build')
    outputs = {key: value.resolve(strict=True) for key, value in
               [('zip219', output), ('v7-shielded', shielded), ('v7-transparent', transparent),
                ('fees-nsm', fees)] if value is not None}
    corpus = corpus.resolve(strict=True)
    sources, source, pin = _sources(ROOT / VENDOR)
    digest = integrity.read_contract(ROOT / 'requirements/current-contract.json')['digest']
    files = {name: ROOT / name for name in sources if name != VENDOR}
    manifest = {'schema': SCHEMA, 'scope': SCOPE, 'selection': list(outputs), 'sourceSha256': source,
                'sources': sources, 'sourceBytes': {name: path.stat().st_size for name, path in files.items()},
                'contractDigest': digest, 'externalVendor': pin, 'components': {}, 'supplement': {},
                'embedded': {EMBEDDED: {**content(identity(ROOT / EMBEDDED)), 'utf8': (ROOT / EMBEDDED).read_text()}}}
    supplements = {str(VECTOR_MAIN_687113): ROOT / VECTOR_MAIN_687113, EMBEDDED: ROOT / EMBEDDED}
    for run in _selection(outputs, corpus, source, digest):
        plan, paths = run.roles(sources, exporting=True)
        if run.gate == 'fees-nsm':
            require(plan['transparentBoundary']['shieldedReceipt'] == identity(outputs['v7-shielded'] / 'receipt.json'),
                    'foreign transparent fee build')
        for name, path in paths.items():
            require(files.setdefault(name, path) == path and content(identity(path)) == plan['retained'][name],
                    f'changed or conflicting dependency: {name}')
        supplements[plan['receipt']] = run.output / 'receipt.json'
        if run.gate == gate.GATE:
            manifest['dependencies'] = plan
            _, blocks = continuation(run, exporting=True)
            supplements.update(blocks)
        else:
            manifest['components'][run.gate] = plan
    for i, directory in enumerate(contracts):
        for name in ('contract.diff', 'contract-update.log'):
            supplements[f'contracts/{i}/{name}'] = directory.resolve(strict=True) / name
    for name, path in supplements.items():
        require(name not in files, f'conflicting supplement: {name}')
        manifest['supplement'][name] = content(identity(path))
        files[name] = path
    data = (json.dumps(manifest, sort_keys=True, indent=2) + '\n').encode()
    return transport.pack(archive, files, MANIFEST, data)


def check_file(name, expected):
    path = ROOT / transport.relative(name)
    require(path.is_file() and path.resolve() == path, f'missing or indirect dependency: {name}')
    require(compare(content(identity(path)), expected), f'bad dependency: {name}')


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
        guards.OLD_FORMAT: [str(root / guards.RAW), 'old-format'],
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
    mutant_files = guards.module_files(Path(guards.MUTANT).with_suffix('.olean'))
    require(compare(saved['mutantSource'], evidence(guards.MUTANT)) and compare(saved['driver'], evidence(guards.DRIVER))
            and compare(saved['mutantArtifacts'], {role: evidence(str(path)) for role, path in mutant_files.items()})
            and all(item in artifacts for item in saved['mutantArtifacts'].values())
            and (output / guards.MUTANT).read_text() == guards._mutant(ROOT)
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
    inputs = {'historical-deposit': 'historical-deposit.jsonl', guards.OLD_FORMAT: guards.OLD_INPUT}
    preservation = [launch(label, command, timeout=600 if label == 'preservation-native' else 120,
                           stdin=inputs.get(label))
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


def _verify_zip(run, manifest, rows):
    output, receipt = run.output, run.receipt
    report = load(output / EVIDENCE)
    accounting, binding = receipt['executionAccounting'], report['context']
    origin, root = run.original, run.origin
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
    guards.verify_observations(output, report['preservation'], run.corpus, rows,
                               report['buildOutputs'][guards.NATIVE]['sha256'])
    return check_accounting(receipt, report, literals, runner)


def verify(expected_manifest, vendor, require_all):
    import fees_review
    import v7_review
    manifest = load(ROOT / MANIFEST)
    require(manifest['schema'] == SCHEMA and manifest['scope'] == SCOPE, 'unknown review schema or scope')
    selected = manifest['selection']
    require(selected == [k for k in PREFIX if k in selected] and gate.GATE in selected and
            set(selected[1:]) == manifest['components'].keys(), 'ambiguous gate selection')
    require(not require_all or selected == list(PREFIX), 'partial gate selection')
    require('v7-transparent' not in selected or 'v7-shielded' in selected, 'transparent requires the shared V7 build')
    require('fees-nsm' not in selected or 'v7-shielded' in selected, 'fees require the shared V7 build')
    plans = {gate.GATE: manifest['dependencies'], **manifest['components']}
    members = transport.archive_files(ROOT)
    needed = {MANIFEST, *manifest['sourceBytes']}
    for group in [*(plan['retained'] for plan in plans.values()), manifest['supplement']]:
        for name, item in group.items():
            check_file(name, item)
            needed.add(name)
    require(members == needed, 'missing or unexpected archive members')
    sources, source, pin = _sources(vendor)
    require(compare(sources, manifest['sources']) and source == manifest['sourceSha256']
            and compare(pin, manifest['externalVendor']) and compare(manifest['sourceBytes'],
                {n: (ROOT / n).stat().st_size for n in sources if n != VENDOR}), 'source inventory mismatch')
    entry = manifest['embedded'][EMBEDDED]
    require(manifest['embedded'].keys() == {EMBEDDED} and
            compare(entry, {**content(identity(ROOT / EMBEDDED)), 'utf8': (ROOT / EMBEDDED).read_text()}),
            f'bad embedded dependency: {EMBEDDED}')
    digest = integrity.read_contract(ROOT / 'requirements/current-contract.json')['digest']
    require(digest == manifest['contractDigest'], 'foreign contract')
    outputs = {k: ROOT / PREFIX[k] for k in selected}
    supplements = {str(VECTOR_MAIN_687113), EMBEDDED}
    results = {}
    for run in _selection(outputs, ROOT / 'corpus', source, digest):
        if run.gate == gate.GATE:
            rows, blocks = continuation(run, exporting=False)
            supplements.update(blocks)
            counts = _verify_zip(run, manifest, rows)
        elif run.gate == 'v7-shielded':
            counts = v7_review.verify(run)
            shared_build = run
        elif run.gate == 'v7-transparent':
            counts = v7_review.verify_transparent(run, shared_build)
        else:
            counts = fees_review.verify(run, rows, shared_build)
        plan, _ = run.roles(sources, exporting=False)
        require(compare(plan, plans[run.gate]), f'{run.gate}: receipt dependency coverage changed')
        require(compare(counts, run.receipt['families']) and compare(sum(counts.values()), run.receipt['executions'])
                and all(type(n) is int and n > 0 for n in counts.values()), 'not a complete nonempty gate')
        results[run.gate] = {'families': counts, 'executions': sum(counts.values()),
                             'receiptSha256': sha256(run.output / 'receipt.json')}
        supplements.add(plan['receipt'])
    decisions = len({name.split('/')[1] for name in manifest['supplement'] if name.startswith('contracts/')})
    require(decisions > 0 and manifest['supplement'].keys() == supplements | {
        f'contracts/{i}/{name}' for i in range(decisions) for name in ('contract.diff', 'contract-update.log')},
        'missing or unexpected supplementary roles')
    for name in ('contract.diff', 'contract-update.log'):
        decision = ROOT / f'contracts/{decisions - 1}/{name}'
        require(decision.read_text().splitlines()[-1] == f'proposed {digest}', 'foreign contract decision')
    return {'sourceSha256': source, 'contractDigest': digest, 'manifestSha256': expected_manifest,
            'readerSha256': sha256(Path(__file__)), 'gates': results, 'selection': selected,
            'partial': selected != list(PREFIX), 'scope': SCOPE, 'verifiedVendor': pin}


if __name__ == '__main__':
    if args.operation == 'export':
        print(export(args.run, args.archive, args.contracts, args.corpus, args.shielded, args.fees, args.transparent))
    else:
        print(json.dumps(verify(args.manifest_sha256, args.vendor, args.require_all), sort_keys=True))
