"""One current NU6.3 authority, two independently checked Spend histories."""
import json
from pathlib import Path

from historical_v5_bytes import _strict_equal
from integrity import read_contract
from observations import identity, source_closure
from qualification import require
import sapling_context as context
import sapling_evidence as retained
import sapling_boundary as boundary
import sapling_components as components
import sapling_omissions as omissions
import sapling_replay as replay
from mixed_block_context import _load, _stage_row

GATE = 'sapling-statement-inputs'
FAMILIES = context.FAMILIES | retained.FAMILIES | boundary.FAMILIES | set(components.NATIVE_TESTS.values())
CASE_IDS = context.CASE_IDS | retained.CASE_IDS | boundary.CASE_IDS | set(components.NATIVE_TESTS)
LANE = replay.LANE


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
            runtime, root, toolchains):
    """Shared entry for live and manifest-authenticated relocated evidence."""
    replay.successful(row, LANE, 'bounded-verification', source, contract, toolchains)
    by_id = {row['id']: row for row in cases}
    require(len(by_id) == len(cases) and set(by_id) == CASE_IDS and
            all(type(row['executions']) is int and row['executions'] > 0 for row in cases),
            'missing, repeated, or empty Sapling evidence')
    require(set(families) == FAMILIES and all(type(n) is int and n > 0 for n in families.values()),
            'incomplete Sapling families')
    reports, expected, stage, native, executable = replay.recover(
        root, runtime, observation.parent, observation, row, command, programs, artifacts, source, contract)
    native_counts, native_cases = components.native_cases(stage, native)
    original = replay.option(command, '--output')
    concrete_counts, concrete = boundary.verify(runtime, executable, original)
    checks = omissions.challenge(reports, expected, cases, families, native_cases + concrete,
                                 native_counts | concrete_counts, artifacts, original, stage, native, runtime)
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
    more, checked, artifacts = context.run(root, output / 'checked', arguments, stage)
    counts.update(more)
    cases.extend(checked)
    files.extend(artifacts)
    test_report = _load(stage.runtime.parent / components.TEST_REPORT, 'NU6.3 candidate results')
    native_counts, native = components.native_cases(stage, test_report)
    concrete_counts, concrete, logs = boundary.run(root, output, arguments.sapling_boundary)
    cases.extend(native)
    cases.extend(concrete)
    counts.update(native_counts | concrete_counts)
    files.extend(logs)
    files.extend(components.constructors(root, output))
    files.append(identity(seal))
    replay.roles(files, output)
    return counts, cases, files
