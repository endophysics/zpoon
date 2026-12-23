"""One current NU6.3 authority, two independently checked Spend histories."""
from copy import deepcopy
import json
from pathlib import Path

from historical_v5_bytes import _strict_equal
from integrity import read_contract
from observations import identity, source_closure
from qualification import QualificationError, require
import sapling_context as context
import sapling_evidence as retained
import sapling_boundary as boundary
import sapling_components as components
import sapling_balance_reference as balance
import sapling_omissions as omissions
import sapling_replay as replay
from mixed_block_context import _load, _stage_row

GATE = 'sapling-statement-inputs'
FAMILIES = context.FAMILIES | retained.FAMILIES | boundary.FAMILIES | set(components.NATIVE_TESTS.values())
CASE_IDS = context.CASE_IDS | retained.CASE_IDS | boundary.CASE_IDS | set(components.NATIVE_TESTS)
LANE = replay.LANE


def challenge_balance_association(reports, expected, families, additional, counts):
    """Same-count substitutions reach the independent original-source replay."""
    results = []
    for fault in ('replace-v5', 'replace-v6', 'replace-output-only', 'replace-later-output',
                  'replace-occurrence'):
        changed = deepcopy(reports)
        history, forks = changed
        by_id = {row['id']: row for report in changed for row in report['cases']}
        v5 = by_id['sapling-context-fork-positive']
        v6 = by_id['sapling-context-original-v6-positive']
        output = by_id['sapling-output-only-h425']
        if fault == 'replace-v5':
            v5['independentInput'] = deepcopy(v6['independentInput'])
        elif fault == 'replace-v6':
            v6['independentInput'] = deepcopy(v5['independentInput'])
        elif fault == 'replace-output-only':
            # Preserve the case and bundle counts while substituting a foreign bundle.
            output['bundles'][0]['independentInput'] = deepcopy(v5['independentInput'])
        elif fault == 'replace-later-output':
            rows = v5['independentInput']['outputs']
            rows[1] = deepcopy(rows[0])
        else:
            # Equal-valued receipt data cannot confer ownership of a foreign span.
            v5['sourceSpans']['transaction'][0] += 1
        outer = history['cases'] + forks['cases'] + additional
        try:
            omissions.compare(changed, expected, outer, families, additional, counts)
        except ValueError as exc:
            require('Sapling primary replay' in str(exc) or 'Sapling checked replay' in str(exc),
                    fault + ': unrelated refusal: ' + str(exc))
            results.append({'id': 'balance-' + fault, 'class': 'evidence-consumer-refusal',
                            'reason': str(exc)})
        else:
            raise QualificationError(fault + ': accepted foreign balance association')
    return results


def require_inventory(cases, families, artifacts, source, contract, observation, *, programs=None, command=None,
                      runtime=None, root=None, toolchains=None):
    """Live handoff: require current on-disk authority, including original executables and parameters."""
    if runtime is None:
        seals = [Path(a['path']) for a in artifacts if Path(a['path']).name == replay.SEAL]
        require(len(seals) == 1, 'Sapling selection missing or repeated')
        runtime = seals[0].parent
        replay.roles(artifacts, runtime)
        invocation = _load(runtime.parent / 'invocation.json', 'Sapling invocation')
        programs, command, toolchains = (invocation[k] for k in ('executables', 'argv', 'toolchains'))
        root = Path(__file__).resolve().parents[1]
    require(replay.option(command, '--output') == runtime and replay.option(command, '--root') == root and
            replay.option(command, '--nu63-observation') == observation, 'Sapling invocation differs')
    row = _stage_row(observation, LANE, contract=contract, source=source, toolchains=toolchains)
    require(replay.option(row['command'], '--output') == observation.parent / 'runtime', 'Sapling wrong stage directory')
    for program in programs:
        _strict_equal(identity(Path(program['path']), executable=True), program, 'Sapling program changed')
    return consume(cases, families, artifacts, source, contract, observation, row, programs, command,
                   runtime, root, toolchains)


def consume(cases, families, artifacts, source, contract, observation, row, programs, command,
            runtime, root, toolchains, *, legacy_linux=False):
    """Shared entry for live and manifest-authenticated relocated evidence."""
    replay.successful(row, LANE, 'bounded-verification', source, contract, toolchains)
    by_id = {row['id']: row for row in cases}
    require(len(by_id) == len(cases) and set(by_id) == CASE_IDS and
            all(type(row['executions']) is int and row['executions'] > 0 for row in cases),
            'missing, repeated, or empty Sapling evidence')
    require(set(families) == FAMILIES and all(type(n) is int and n > 0 for n in families.values()),
            'incomplete Sapling families')
    reports, expected, stage, native, executable, native_counts, native_cases, checks = replay.recover(
        root, runtime, observation.parent, observation, row, command, programs, artifacts, source, contract,
        legacy_linux=legacy_linux)
    original = replay.option(command, '--output')
    concrete_counts, concrete = boundary.verify(runtime, executable, original)
    checks.extend(omissions.challenge(reports, expected, cases, families, native_cases + concrete,
                                     native_counts | concrete_counts, artifacts, original, stage, native, runtime,
                                     legacy_linux=legacy_linux))
    checks.extend(challenge_balance_association(reports, expected, families, native_cases + concrete,
                                                native_counts | concrete_counts))
    retained._inventory(reports[0]['cases'])
    context._inventory(reports[1]['cases'])
    for key, version in (('sapling-context-fork-positive', 5), ('sapling-context-original-v6-positive', 6)):
        row = by_id[key]
        batch = row['independentInput']
        require(row['checkedObservationSha256'] and row['sourceSpans'] and batch['format'] == version
                and batch['queued'] is True and batch['validated'] is True and batch['bindingSignature']
                and batch['anchor'] and batch['sighash'] and batch['bindingKey']
                and len(batch['spends']) == 1 and len(batch['spends'][0]['inputs']) == 7
                and len(batch['outputs']) == 2 and all(len(o['inputs']) == 5 for o in batch['outputs'])
                and batch['outputs'][0]['proof'] != batch['outputs'][1]['proof'],
                f'{key}: expected executed Spend, Outputs, binding and checked-route observations')
    v5 = by_id['sapling-context-fork-positive']
    v6 = by_id['sapling-spend-h429']
    require(all(v5['frames'].get(k) for k in ('prepare', 'native', 'retry', 'finalize', 'installed'))
            and v6['frames'] and by_id['sapling-known-anchor-h429']['frames']
            and by_id['sapling-context-known-anchor-batch']['nativeFrames'],
            'Sapling native consumption frames missing')
    _strict_equal(by_id['sapling-context-original-v6-positive']['independentInput'],
                  v6['bundles'][0]['independentInput'], 'Sapling V6 checked/native association')
    output = by_id['sapling-output-only-h425']['bundles'][0]['independentInput']
    # Replay reconstructed each complete monetary inventory from original
    # block bytes, matching receipt jobs and test-factory trapdoors.
    installed = {case['id'] for case in cases if 'installation' in case}
    require(installed == {context._ACCEPT, context._V6, *context._INSTALL_IDS.values()}
            and families[context._INSTALL] == len(installed), 'Sapling installed case inventory differs')
    captured = components.fixture_openings(native_cases)
    # Keep both the occurrence and the public commitment bytes fixed. A
    # substituted dummy trapdoor must fail even at the same value and count.
    changed = deepcopy(captured['v5'])
    changed['outputs'][1][1] = changed['outputs'][0][1]
    try:
        balance.check_fixture(v5['independentInput'], changed)
    except QualificationError as exc:
        require(str(exc) == 'Sapling fixture opening differs', 'incidental fixture refusal: ' + str(exc))
        checks.append({'id': 'replace-dummy-randomness', 'class': 'evidence-consumer-refusal', 'reason': str(exc)})
    else:
        raise QualificationError('accepted foreign Sapling Output randomness')
    require(by_id['sapling-context-known-anchor-batch']['failureStage'] == 'batch' and
            by_id['sapling-known-anchor-h429']['failureStage'] == 'batch' and
            output['spends'] == [] and len(output['outputs']) == 2 and output['bindingSignature']
            and output['queued'] is True and output['validated'] is True,
            'Sapling: wrong failure boundary or output-only control')
    return checks


def run(root, output, arguments):
    from mixed_block_context import _open_stage
    from zpoon import toolchain_identities
    source = source_closure(root)
    contract = read_contract(root / 'requirements/current-contract.json')['digest']
    tools = toolchain_identities(native=True)
    require(tools == json.loads(arguments.toolchains), 'Sapling: toolchain identity changed')
    stage = _open_stage(root, arguments, lane=LANE, corpus_name='nu63', observation=arguments.nu63_observation,
                        contract=contract, source=source, toolchains=tools)
    seal = output / 'sapling-selection.json'
    with seal.open('x') as out:
        json.dump({'source': source, 'contract': contract, 'authority': identity(arguments.nu63_observation)}, out)
    counts, cases, files = retained.run(stage, output / 'retained', root / 'profiles' / f'{LANE}.json')
    test_report = _load(stage.runtime.parent / components.TEST_REPORT, 'NU6.3 candidate results')
    native_counts, native = components.native_cases(stage, test_report)
    more, checked, artifacts = context.run(root, output / 'checked', arguments, stage,
                                          components.fixture_openings(native))
    counts.update(more)
    cases.extend(checked)
    files.extend(artifacts)
    concrete_counts, concrete, logs = boundary.run(root, output, arguments.sapling_boundary)
    cases.extend(native)
    cases.extend(concrete)
    counts.update(native_counts | concrete_counts)
    files.extend(logs)
    files.extend(components.constructors(root, output))
    files.append(identity(seal))
    # Both nested unittest runs own a discovery process as well as an execution.
    for case in cases:
        if case['id'] in (retained._TEST, context._CONTROLS):
            files.extend(case['discovery'][side] for side in ('stdout', 'stderr'))
    replay.roles(files, output)
    return counts, cases, files
