"""Reconsume the sealed five-lane reconciliation supplement, never its executables."""
import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import execution
from historical_capture import records
import historical_difficulty_qualification as difficulty
import historical_nu7_evidence as nu7
import historical_policy as policy
from historical_v5_bytes import _strict_equal
from integrity import read_contract
import ironwood_recovery_qualification as recovery
import nu8_capability_qualification as cutoff
import nu8_projected_review
from observations import LEGACY_SOURCE_POLICY, canonical_hash, source_inventory
from review_transport import archive_files, digest, load, regular, relative, require, unpack
import sapling_capsule
from sapling_replay import successful

HISTORIES = (recovery.INTRO.lane, recovery.LATER.lane)
CONTROLS = (recovery.GATE, sapling_capsule.GATE, cutoff.GATE)


def _content(path):
    return {'bytes': path.stat().st_size, 'sha256': digest(path)}


def _sealed(path, expected):
    regular(path)
    require(digest(path) == expected, 'wrong sealed input: ' + path.name)


def _originals(args):
    handoff = args.delivery / 'handoff.json'
    supplement = args.delivery / 'linux-results.json'
    _sealed(handoff, args.handoff_sha256)
    _sealed(supplement, args.supplement_sha256)
    report = load(supplement)
    for name in ('archive.json', 'sapling-capsule/manifest.json', 'run/observations.json'):
        path = 'observations.json' if name == 'run/observations.json' else name
        _sealed(args.delivery / path, report['sha256'][name])
    return load(handoff), report


def _unpack(args, handoff, supplement):
    args.destination.mkdir()
    linux = args.delivery / 'linux-evidence.tar.zst'
    original = args.delivery / 'review.tar.gz'
    previous = handoff['currentPortable']
    _sealed(original, previous['archiveSha256'])
    _sealed(linux, supplement['sha256'][linux.name])
    unpack(original, args.destination / 'source', 'zip219-review.json', previous['manifestSha256'])
    unpack(linux, args.destination / 'linux', 'archive.json', supplement['sha256']['archive.json'])
    # The original ZIP selection did not need this constructor. The Linux
    # stage did: restore its exact role from the second archive, never a link.
    loader = sapling_capsule.components.ZEBRA
    target = args.destination / 'source' / loader
    target.parent.mkdir(parents=True, exist_ok=True)
    with (args.destination / 'linux/source' / loader).open('rb') as src, target.open('xb') as dst:
        shutil.copyfileobj(src, dst)


def _selection(root, original, vendor, handoff, supplement):
    _sealed(original / 'zip219-review.json', handoff['currentPortable']['manifestSha256'])
    archive_files(original)  # Reject indirect reads before walking the source inventory.
    selection = load(root / 'run/selection.json')
    candidate = handoff['candidate']
    require(selection == supplement['selection'] and selection['revision'] == candidate['revision']
            and selection['gates'] == list(CONTROLS) and set(selection['profiles']) == set(HISTORIES)
            and supplement['selectedOnly'] is True and supplement['fullBounded'] is False,
            'foreign Linux selection')
    profiles = load(original / 'profiles/execution.json')['profiles']
    require(selection['profiles'] == {name: profiles[name] for name in HISTORIES}, 'foreign historical deployment')
    pin = load(original / 'requirements/vendor-zebra.json')
    require(vendor.is_dir() and not vendor.is_symlink() and pin == selection['vendor'] == candidate['vendor'],
            'unavailable or foreign external Zebra tree')
    inventory = source_inventory(original, vendor=vendor, policy=LEGACY_SOURCE_POLICY)
    require(dict(inventory)['vendor/zebra'] == pin['contentSha256'], 'unverified external Zebra contents')
    loader = sapling_capsule.components.ZEBRA
    require(digest(original / loader) == digest(root / 'source' / loader)
            == digest(vendor / loader.removeprefix('vendor/zebra/')), 'foreign Sapling loader')
    require(load(original / 'atlas/source/source.lock.json')['commit'] == candidate['sourcePin'],
            'foreign normative source')
    source = canonical_hash(inventory)
    contract = read_contract(original / 'requirements/current-contract.json')['digest']
    require(source == selection['sourceSha256'] == candidate['sourceSha256']
            and contract == selection['contractSha256'] == candidate['contractDigest']
            and [list(item) for item in inventory] == load(root / 'run/source-inventory.json') == load(root / 'expected.json'),
            'Linux source or contract differs')
    return selection, dict(inventory)


def _bindings(root, parameters, supplement):
    seals = supplement['sha256']
    _sealed(root / 'archive.json', seals['archive.json'])
    archive = load(root / 'archive.json')
    base, files = Path(archive['base']), archive['files']
    require(base.is_absolute() and '..' not in base.parts and archive_files(root) == {*files, 'archive.json'},
            'missing or unexpected Linux archive members')
    for name, info in files.items():
        require(_content(root / relative(name)) == info, 'Linux archive content differs: ' + name)
    require(len(files) == supplement['files'] and archive['directBindings'] == supplement['uniquePaths'],
            'Linux file or role inventory differs')
    for name in ('run/observations.json', 'sapling-capsule/manifest.json'):
        require(files[name]['sha256'] == seals[name], 'foreign Linux ' + name)
    external = archive['localParameters']
    require(set(external) == {str(base / 'inputs/parameters' / relative(n)) for n in supplement['localParameters']},
            'foreign external parameter inventory')
    for name, item in supplement['localParameters'].items():
        path = parameters / relative(name)
        regular(path)
        expected = _content(path)
        issued = str(base / 'inputs/parameters' / name)
        require(expected == {k: item[k] for k in expected} and external[issued] == dict(expected, path=issued),
                'unverified external parameter: ' + name)

    def bound(item, expected=None):
        path = Path(item['path'])
        require(path.is_absolute() and str(path) == item['path'] and '..' not in path.parts
                and (expected is None or path == expected), 'wrong Linux role: ' + str(path))
        if str(path) in external:
            require(external[str(path)] == item, 'foreign parameter binding')
            return parameters / path.name
        # The producer mirrored its out-of-tree interpreter under system/.
        role = path.relative_to(base) if path.is_relative_to(base) else Path('system') / path.relative_to('/')
        require(str(role) in files and item == dict(files[str(role)], path=str(path)),
                'missing or substituted Linux binding: ' + str(role))
        return root / role
    return base, files, bound


def _stages(root, base, selection, supplement, bound):
    report = load(root / 'run/observations.json')
    lanes = (*HISTORIES, *CONTROLS)
    require(report['status'] == 'passed' and report['requiredLanes'] == sorted(lanes)
            and [row['scenario'] for row in report['observations']] == list(lanes)
            and set(supplement['gates']) == set(lanes), 'missing, repeated or reordered Linux stage')
    stages, receipts, paths = {}, {}, set()
    for row in report['observations']:
        name = row['scenario']
        stage = root / 'run' / name
        origin = base / 'run' / name
        historical = name in HISTORIES
        successful(row, name, 'bounded-verification' if historical else 'bounded-control',
                   selection['sourceSha256'], selection['contractSha256'], selection['toolchains'])
        _strict_equal(load(stage / 'stage-observation.json'), row, name + ' stage')
        issued = supplement['gates'][name]
        require(all(issued[k] == row[k] for k in ('status', 'workload', 'executions', 'receipt', 'elapsedSeconds')),
                name + ': supplement disagrees with observation')
        for item in [*row['inputs'], *row['executables'], *row['evidence'], row['receipt']]:
            bound(item)
            paths.add(item['path'])
        invocation = load(stage / 'invocation.json')
        require(all(invocation[k] == selection[k] for k in ('toolchains', 'sourceSha256', 'contractSha256'))
                and invocation['argv'] == row['command'] and invocation['executables'] and invocation['inputs']
                and all(invocation[k] == row[k][:len(invocation[k])] for k in ('executables', 'inputs')),
                name + ': invocation differs')
        receipt = load(bound(row['receipt'], origin / 'runtime' / ('qualification.json' if historical else 'receipt.json')))
        if historical:
            spec = selection['profiles'][name]
            role = {Path(p['path']).name: p['path'] for p in invocation['executables']}
            inputs = base / 'inputs'
            require(row['command'] == [
                role['xtask'], 'history-verify', '--root', str(base / 'source'),
                '--profile', str(base / 'source' / relative(spec['document'])),
                '--corpus', str(inputs / 'corpora' / relative(spec['corpus'])),
                '--adapter', role['historical-era-modern'], '--legacy-adapter', role['historical-era-legacy'],
                '--worker', role['historical_worker'], '--params', str(inputs / 'parameters'),
                '--source-archives', str(inputs / 'sources'), '--output', str(origin / 'runtime'),
                '--deadline-secs', '3600', '--fuzz-seconds', '0', '--stop-height', str(issued['lastHeight']),
                '--canopy-adapter', role['historical-canopy-reference']],
                name + ': historical invocation differs')
        else:
            args = row['command'][8:]
            require(len(args) % 2 == 0 and len(set(args[::2])) == len(args) // 2, 'duplicate control option')
            options = dict(zip(args[::2], args[1::2]))
            require(json.loads(options.pop('--toolchains')) == selection['toolchains']
                    and options.pop('--inputs') == str(base / 'inputs'), 'foreign control inputs')
            if name == cutoff.GATE:
                require(options.pop('--source-archives') == str(base / 'inputs/sources'), 'foreign cutoff archives')
                flags = {'--runner': 'xtask', '--worker': 'historical_worker',
                         '--raw-probe': 'historical_nu8_raw_probe', '--history-blake2b': 'blake2b256-batch',
                         '--canopy-adapter': 'historical-canopy-reference'}
            else:
                for lane in HISTORIES if name == recovery.GATE else HISTORIES[:1]:
                    role = selection['profiles'][lane]['corpus']
                    require(options.pop(f'--{role}-observation') == str(base / 'run' / lane / 'stage-observation.json'),
                            name + ': wrong prerequisite')
                flags = {'--sha-backend': 'sha256-batch', '--blake-backend': 'blake2b256-batch',
                         '--mixed-probe': 'mixed_block_commitments_probe',
                         '--action-context-generator': 'historical-nu5-fixture',
                         '--note-tree-backend': 'historical-canopy-reference'}
                if name == sapling_capsule.GATE:
                    flags['--sapling-boundary'] = 'sapling_boundary'
            programs = {Path(p['path']).name: p['path'] for p in invocation['executables']}
            require(options == {flag: programs[program] for flag, program in flags.items()},
                    name + ': foreign control executable')
            require(row['command'][:8] == ['/usr/bin/python3', '-B', str(base / 'source/tools/qualification.py'), '--root',
                    str(base / 'source'), '--output', str(origin / 'runtime'), name]
                    and receipt['gate'] == name and receipt['status'] == 'passed' and receipt['failure'] is None
                    and receipt['executions'] == row['executions'] == sum(receipt['families'].values())
                    and receipt['families'] == row['detail']['families'] == issued['familyHits']
                    and row['scenarios'] == {'scenario:' + name: receipt['families']}
                    and len(receipt['cases']) == issued['caseRows'] and row['evidence'][3:] == receipt['artifacts'],
                    name + ': inconsistent control receipt')
        stages[name], receipts[name] = row, receipt
    require(len(paths) == supplement['uniquePaths']
            and sum(len(r['inputs']) + len(r['executables']) + len(r['evidence']) + 1
                    for r in stages.values()) == supplement['roles'], 'Linux binding coverage differs')
    return stages, receipts


def _nu63_policy(stage, bound):
    work = stage / 'policy'
    rows = {}
    lean, zebra = [load(work / f'configured-nu63-{actor}.json')['observations'] for actor in ('lean', 'zebra')]
    for candidate, reference in zip(lean, zebra, strict=True):
        policy.compare_policy_row(candidate, reference, 'configured-nu63')
        rows[candidate['height']] = candidate
    require(list(rows) == list(policy.NU63_CONFIGURED_HEIGHTS) and len(rows) == len(lean), 'NU6.3 policy heights differ')
    policy._require_nu63_policy(rows, 'configured-nu63', {'restriction': 408, 'nu6_2': 412, 'nu6_3': 420, 'nu7': 480})
    funding = load(stage / 'mainnet-profile-controls/mainnet-funding-initialization.json')
    bound(funding['executable'])
    bound(funding['wire'])
    for name, case in funding['cases'].items():
        bound(case['input'])
        replies = records(bound(case['stdout']).read_bytes())
        initial = 'ok' if name == 'selected-mainnet' or name.startswith('future-') else 'operational'
        require(case['exitCode'] == 0 and replies == case['responses'] and
                [r['outcome'] for r in replies] == [initial, 'operational', 'closed'], 'funding initialization differs')
    return rows, {'nu63-deployment-boundaries': len(rows), 'nu63-mainnet-funding-initialization': len(funding['cases'])}


def _nu7_public(stage, details, scenarios):
    directory = stage / 'nu7-difficulty-vectors'
    report = load(directory / 'difficulty-comparison.json')
    expected, = [s['difficulty_vectors_sha256'] for s in scenarios if difficulty.FAMILY in s['required_families']]
    require(report == details['nu7DifficultyVectors'] and report['inventorySha256'] == expected
            and canonical_hash(report['fixtureInventory']) == expected
            and report['fixtureInventory'] == difficulty.fixture_inventory_payload(
                digest(directory / 'lean-vectors.json'), digest(directory / 'native-vectors.json')),
            'foreign difficulty result')
    lean, native = load(directory / 'lean.json'), load(directory / 'zebra.json')
    rows = difficulty._validate_lean(lean, tuple(difficulty.lean_vectors()))
    difficulty.validate_observations(native)
    difficulty._validate_disagreement(rows)
    require(report['lean'] == {'report': lean, 'rows': rows} and report['zebra']['report'] == native,
            'difficulty observations differ')
    ledger = details['nu7PublicParameterLedger']
    def paired(name, heights, active=True):
        lean, zebra = [load(stage / 'nu7-public-policy' / f'{name}-{role}.json') for role in ('lean', 'zebra')]
        require(lean['schemaVersion'] == 4 and zebra['schemaVersion'] == 3 and lean['outcome'] == zebra['outcome'] == 'ok'
                and zebra['networkSemantics'] == ('mainnet' if name.startswith('mainnet-') else 'testnet'),
                'invalid policy observer report')
        return nu7._compare_policy_rows(lean, zebra, name, heights, active)

    count = 0
    for network, label in [('mainnet', 'mainnet'), ('testnet', 'testnet'), ('configuredTestnet', 'configured')]:
        info = ledger[network]
        activation, reissue = info['activation'], info['reissuance']
        observed = paired(label + '-nu7-activation', [activation])
        stored = [h for h in sorted(map(int, info['rows'])) if h != activation]
        observed.update(paired(label + '-nu7-stored', stored))
        _strict_equal({str(h): row for h, row in observed.items()}, info['rows'], label + ' public parameters')
        nu7._require_public_reserve(observed, activation, reissue, info['halving'],
                                    observed[activation]['nextNsmValueBalanceWithoutFees'], label)
        if network != 'configuredTestnet':
            policy_rows = paired(label + '-nu7-activation-policy', range(activation - 1, activation + 2), False)
            nu7._require_public_activation_policy(policy_rows, activation, label)
            _strict_equal({str(h): row for h, row in policy_rows.items()}, info['activationPolicy']['rows'],
                          label + ' activation policy')
        name = 'configured-testnet' if label == 'configured' else label
        vectors = nu7._validate_r3_vectors(info['r3Vectors'], name, activation, reissue,
                                           observed[activation]['nextNsmValueBalanceWithoutFees'],
                                           ledger['r3']['coefficients'][network])
        for reserve in nu7.NSM_R3_PARENT_RESERVES:
            cases = paired(f'{name}-nu7-r3-r{reserve}', nu7._r3_heights(reserve, reissue))
            for height, case in cases.items():
                vector = vectors[nu7._r3_case_id(name, reserve, height)]
                _strict_equal([case['subsidy'], case['deferredNetChange'], case['nsmAccounting']],
                              [vector['scheduledSubsidy'], vector['deferredNetChange'], vector['nsmAccounting']],
                              name + ' accounting')
                count += len(case['nsmAccounting']['vectors'])
    return {nu7.NU7_PUBLIC_PARAMETER_FAMILY: 1, difficulty.FAMILY: len(rows), nu7.NU7_ACCOUNTING_VECTOR_FAMILY: count}


def _history(root, original, selection, row, receipt, scenarios, bound):
    name = row['scenario']
    stage = root / 'run' / name
    spec = selection['profiles'][name]
    profile_path = original / relative(spec['document'])
    profile = load(profile_path)
    corpus = root / 'inputs/corpora' / relative(spec['corpus'])
    manifest = load(corpus / 'manifest.json')
    identities = receipt['identities']
    require(profile['profileId'] == manifest['profileId'] == name and profile['sources'] == identities['sources']
            and identities['parameters'] == {item['name']: {k: item[k] for k in ('role', 'bytes', 'sha256')}
                                              for item in profile['parameters']}
            and digest(profile_path) == manifest['profileSha256'] == identities['profileSha256']
            and identities == load(stage / 'runtime/identities.json') == load(stage / 'runtime/identities-after.json'),
            name + ': historical profile or runtime identities differ')
    for index, key in [('prefix.index.jsonl', 'indexSha256'), ('controls.index.jsonl', 'controlsSha256')]:
        path = corpus / index
        require(digest(path) == manifest[key] == digest(stage / 'runtime/inputs/corpus' / index), 'substituted ' + index)
        for entry in records(path.read_bytes()):
            require(digest(corpus / relative(entry['path'])) == entry['rawSha256'], 'wrong corpus block or control')
    invocation = load(stage / 'invocation.json')
    backend = row['detail']['historyStage']['backend']
    argv = invocation['argv']
    roles = {'runner': argv[0], 'historyBlake2b': backend['path'],
             **{k: argv[argv.index(flag) + 1] for k, flag in (
                 ('worker', '--worker'), ('era', '--adapter'), ('legacy', '--legacy-adapter'),
                 ('canopy', '--canopy-adapter'))}}
    require(invocation['environment'] == {'ZPOON_HISTORY_BLAKE2B': backend['path']}
            and roles.keys() == identities['binaries'].keys()
            and all(dict(identities['binaries'][role], path=path) in invocation['executables']
                    for role, path in roles.items()), 'foreign history executable')
    for group, flag in [('parameters', '--params'), ('sourceArchives', '--source-archives')]:
        for role, info in identities[group].items():
            filename = role if group == 'parameters' else (
                ('zebra-' if role == 'canopy' else 'zcash-') + info['revision'] + '.tar.gz')
            bound({k: info[k] for k in ('bytes', 'sha256')} |
                  {'path': str(Path(argv[argv.index(flag) + 1]) / relative(filename))})
    extra, kwargs = {}, {}
    if name == recovery.INTRO.lane:
        kwargs['nu63_policy'], extra = _nu63_policy(stage, bound)
    else:
        kwargs.update(nu7_profile=profile_path, nu7_public=_nu7_public(stage, row['detail'], scenarios))
    executions, details = execution.historical_counts(
        stage / 'runtime', corpus, {**spec, 'canopyHeight': profile['consensus']['activations']['canopy']},
        full=True, end=manifest['lastHeight'], history_document=profile, history_backend=backend,
        retained_backend=bound(backend), **kwargs)
    require(executions == row['executions'], name + ': executed historical work differs')
    for key in ('exactReport', 'historySourceEvidence', spec['corpus'] + 'BoundEvidence'):
        details.pop(key)
    for key, value in {**details, **extra}.items():
        _strict_equal(json.loads(json.dumps(value)), row['detail'][key], name + ' ' + key)
    issued = Path(argv[argv.index('--output') + 1]).parent
    tests = [item for item in row['evidence'] if item['path'].endswith('.tested.json')]
    selections = execution.unit_selections(Path(argv[argv.index('--root') + 1]), spec['mode'], name)
    for item, (args, target, required) in zip(tests, selections, strict=True):
        unit = load(bound(item, issued / (target + '.tested.json')))
        require(unit['executable'] in row['executables']
                and unit['buildCommand'] == ['cargo', 'test', '--offline', '--locked', '--release', *args,
                                             '--no-run', '--message-format=json']
                and unit['executedTests'] == list(required) == [result['test'] for result in unit['results']]
                and unit['executionsByFamily'] == dict(Counter(required.values())), 'historical test selection differs')
        for result in unit['results']:
            command = [unit['executable']['path'], '--exact', result['test'], '--test-threads=1', '--show-output']
            if result['test'] == sapling_capsule.components.KEY_TEST:
                command.append('--ignored')
                require(result['parametersDirectory'] == argv[argv.index('--params') + 1], 'foreign test parameters')
            require(result['exitCode'] == 0 and result['command'] == command
                    and f"test {result['test']} ... ok" in result['stdout'].splitlines()
                    and '1 passed; 0 failed; 0 ignored' in result['stdout'], 'historical test did not pass')
        extra.update(unit['executionsByFamily'])
    _strict_equal(execution.scenario_receipts(scenarios, {**details, **extra}), row['scenarios'], name + ' families')
    return {k: details[k] for k in ('lastHeight', 'lastBlockHash')}


def _sapling(original, capsule, digest, vendor):
    # The five-lane producer predates both v2 membership and test discovery.
    return sapling_capsule.verify(original, capsule, digest, vendor=vendor, policy=LEGACY_SOURCE_POLICY)


def verify(root, original, vendor, parameters, handoff, supplement):
    base, files, bound = _bindings(root, parameters, supplement)
    selection, sources = _selection(root, original, vendor, handoff, supplement)
    source, contract, tools = (selection[k] for k in ('sourceSha256', 'contractSha256', 'toolchains'))
    bound(selection['driver'], base / 'selection.py')
    for item in [tools['pin'], *selection['pins']]:
        bound(item)
    for name, info in files.items():
        if name.startswith('source/') and not name.startswith('source/lean/.lake/'):
            key = name.removeprefix('source/')
            if key.startswith('vendor/zebra/'):
                expected = digest(vendor / relative(key.removeprefix('vendor/zebra/')))
            elif key == 'atlas/source/source.lock.json':
                expected = digest(original / key)
            else:
                expected = sources[key]
            require(info['sha256'] == expected, 'Linux source differs: ' + key)
    stages, receipts = _stages(root, base, selection, supplement, bound)
    run = root / 'run'
    scenarios = load(original / 'requirements/model.json')['scenarios']
    checks = {}
    for name in HISTORIES:
        selected = [s for s in scenarios if s.get('selector') == name]
        checks[name] = _history(root, original, selection, stages[name], receipts[name], selected, bound)
        require(all(supplement['gates'][name][key] == value for key, value in checks[name].items()),
                name + ': supplement endpoint differs')
    for fork in (recovery.INTRO, recovery.LATER):
        seal = load(run / recovery.GATE / 'runtime' / fork.corpus / recovery.SEAL)
        bound(seal['authority'], base / 'run' / fork.lane / 'stage-observation.json')
        bound(seal['reference'], base / 'source/tools/ironwood_recovery_reference.py')
    replayed = recovery.verify_retained(original, run, stages, source, contract, tools, bound)
    controls = stages[recovery.GATE]['detail']['consumerControls']
    require(controls[:-1] == replayed and controls[-1]['id'] == 'nu7-resealed-both-tips', 'Ironwood control results differ')
    checks[recovery.GATE] = {'replayedControls': len(replayed), 'producerOnlyControl': controls[-1]['id']}
    capsule = root / 'sapling-capsule'
    for name in (sapling_capsule.GATE, sapling_capsule.LANE):
        _strict_equal(load(capsule / name / 'stage-observation.json'), stages[name], name + ' capsule observation')
    checks[sapling_capsule.GATE] = _sapling(
        original, capsule, supplement['sha256']['sapling-capsule/manifest.json'], vendor)
    checks[cutoff.GATE] = nu8_projected_review.verify(
        run / cutoff.GATE / 'runtime', root / 'inputs/corpora/nu7', original / cutoff.PROFILE,
        receipts[recovery.LATER.lane]['identities'], receipts[cutoff.GATE], source, tools,
        base / 'run' / cutoff.GATE / 'runtime', bound)
    return {'mode': 'retained-observation-reconsumption', 'sourceSha256': source, 'contractSha256': contract,
            'readerSha256': digest(Path(__file__)), 'archiveManifestSha256': supplement['sha256']['archive.json'],
            'gates': {name: dict(result, executions=stages[name]['executions'], receiptSha256=stages[name]['receipt']['sha256'])
                      for name, result in checks.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--delivery', required=True, type=Path)
    parser.add_argument('--handoff-sha256', required=True)
    parser.add_argument('--supplement-sha256', required=True)
    commands = parser.add_subparsers(dest='operation', required=True)
    commands.add_parser('unpack').add_argument('destination', type=Path)
    check = commands.add_parser('verify')
    check.add_argument('issued', type=Path)
    check.add_argument('--vendor', required=True, type=Path)
    check.add_argument('--parameters', required=True, type=Path)
    args = parser.parse_args()
    handoff, supplement = _originals(args)
    if args.operation == 'unpack':
        _unpack(args, handoff, supplement)
    else:
        issued = args.issued.resolve(strict=True)
        print(json.dumps(verify(issued / 'linux', issued / 'source', args.vendor, args.parameters,
                                handoff, supplement), sort_keys=True))


if __name__ == '__main__':
    main()
