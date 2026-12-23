"""Export or reconsume a Sapling selection using relative, content-addressed roles."""
import argparse
import json
from pathlib import Path
import shutil

from historical_v5_bytes import _strict_equal
from integrity import read_contract
from mixed_block_context import _load
from observations import LEGACY_SOURCE_POLICY, SOURCE_POLICY, check_source, identity, sha256
from orchard_action_evidence import _one
from qualification import require
import sapling_qualification as sapling
from sapling_qualification import components, replay, retained

GATE, LANE = sapling.GATE, sapling.LANE
MANIFEST = 'manifest.json'
OBSERVATION = 'stage-observation.json'


def _files(*, legacy_linux=False):
    yield from (f'{GATE}/{name}' for name in ('invocation.json', 'stdout.log', 'stderr.log', 'runtime/receipt.json'))
    yield from (f'{GATE}/runtime/{name}' for name in sorted(replay.LEGACY_ROLES if legacy_linux else replay.ROLES))
    yield f'{LANE}/{OBSERVATION}'
    yield f'{LANE}/{components.TEST_REPORT}'
    prefix = f'{LANE}/runtime/'
    yield prefix + 'qualification.json'
    yield from (prefix + part for part in replay.CAPTURES)
    yield from (prefix + f'inputs/corpus/blocks/{h:010d}.raw' for h in range(480))
    yield prefix + f'inputs/corpus/controls/{retained._CONTROL}.raw'


def _inventory(directory):
    items = {}
    for path in directory.rglob('*'):
        require(not path.is_symlink(), 'Sapling capsule cannot contain redirected files')
        if path.is_file() and path != directory / MANIFEST:
            role = path.relative_to(directory).as_posix()
            item = identity(path)
            items[role] = {k: item[k] for k in ('bytes', 'sha256')}
    return items


def _snapshot_roles(receipt):
    negative = _one((case for case in receipt['cases'] if case['id'] == retained._NEGATIVE), 'known-anchor parent')
    components = negative['unchangedParent']['componentSha256']
    names = {c['component'] for c in components}
    require(len(names) == len(components) and names and all(name.isalnum() for name in names), 'invalid snapshot roles')
    prefix = f'{LANE}/runtime/{replay.SNAPSHOT}/'
    return {prefix + name for name in ('state.json', 'completion.json', *(n + '.jsonl' for n in names))}


def export(run, output):
    observation = _load(run / 'observations.json', 'current selection')
    gate = _one((r for r in observation['observations'] if r['scenario'] == GATE), GATE)
    require(gate['status'] == 'passed', 'only a successful Sapling observation can be exported')
    receipt = _load(run / GATE / 'runtime/receipt.json', GATE)
    output.mkdir(parents=True)
    for role in (*_files(), *_snapshot_roles(receipt)):
        path = run / role
        require(path.resolve(strict=True) == path, 'redirected Sapling export input: ' + role)
        target = output / role
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
    with (output / GATE / OBSERVATION).open('x') as out:
        json.dump(gate, out, sort_keys=True)
    manifest = {'schemaVersion': 1, 'gate': GATE, 'sourceSha256': gate['sourceSha256'],
                'contractSha256': gate['contractSha256'], 'toolchains': gate['toolchains'],
                'requiredCases': sorted(sapling.CASE_IDS), 'requiredFamilies': sorted(sapling.FAMILIES),
                'files': _inventory(output)}
    with (output / MANIFEST).open('x') as out:
        json.dump(manifest, out, sort_keys=True, indent=2)
        out.write('\n')
    return sha256(output / MANIFEST)


def verify(root, directory, digest, *, vendor=None, policy=SOURCE_POLICY):
    require(sha256(directory / MANIFEST) == digest, 'Sapling manifest digest mismatch')
    manifest = _load(directory / MANIFEST, 'Sapling inventory')
    # Policy comes only from the trusted caller, never the manifest or a refusal.
    source = manifest.get('sourceSha256')
    try:
        check_source(root, source, policy=policy, vendor=vendor)
    except ValueError as exc:
        raise ValueError(f'Sapling manifest.sourceSha256: {exc}') from exc
    legacy_linux = policy == LEGACY_SOURCE_POLICY
    contract = read_contract(root / 'requirements/current-contract.json')['digest']
    inventory = _inventory(directory)
    _strict_equal(manifest, {'schemaVersion': 1, 'gate': GATE, 'sourceSha256': source, 'contractSha256': contract,
                            'toolchains': manifest['toolchains'], 'requiredCases': sorted(sapling.CASE_IDS),
                            'requiredFamilies': sorted(sapling.FAMILIES), 'files': inventory}, 'Sapling manifest')
    gate_dir = directory / GATE
    stage_path = directory / LANE / OBSERVATION
    stage = _load(stage_path, LANE)
    gate = _load(gate_dir / OBSERVATION, GATE)
    replay.successful(gate, GATE, 'bounded-control', source, contract, manifest['toolchains'])
    command, programs = gate['command'], gate['executables']
    original = replay.option(command, '--output')
    require(replay.identified(stage_path, replay.option(command, '--nu63-observation')) in gate['inputs'],
            'unbound stage observation')
    runtime = gate_dir / 'runtime'
    _strict_equal(gate['receipt'], replay.identified(runtime / 'receipt.json', original / 'receipt.json'), 'Sapling receipt')
    receipt = _load(runtime / 'receipt.json', GATE)
    require(set(inventory) == set(_files(legacy_linux=legacy_linux)) | _snapshot_roles(receipt) | {f'{GATE}/{OBSERVATION}'},
            'Sapling capsule role set differs')
    evidence = [replay.identified(gate_dir / name, original.parent / name)
                for name in ('stdout.log', 'stderr.log', 'invocation.json')]
    _strict_equal(gate['evidence'], evidence + receipt['artifacts'], 'Sapling stage evidence')
    invocation = _load(gate_dir / 'invocation.json', 'Sapling invocation')
    _strict_equal(invocation, {'argv': command, 'executables': programs, 'inputs': gate['inputs'], 'sourceSha256': source,
                               'contractSha256': contract, 'toolchains': manifest['toolchains']}, 'Sapling invocation')
    families = receipt['families']
    _strict_equal([receipt[k] for k in ('gate', 'schemaVersion', 'status', 'failure', 'executions')],
                  [GATE, 1, 'passed', None, sum(families.values())], 'Sapling receipt status')
    _strict_equal(gate['executions'], receipt['executions'], 'Sapling family total')
    _strict_equal(gate['scenarios'], {'scenario:' + GATE: families}, 'Sapling scenario counts')
    checks = sapling.consume(receipt['cases'], families, receipt['artifacts'], source, contract, stage_path, stage,
                             programs, command, runtime, root, manifest['toolchains'], legacy_linux=legacy_linux)
    _strict_equal(gate['detail'], {'receiptStatus': 'passed', 'families': families, 'consumerControls': checks},
                  'Sapling consumer controls')
    return {'status': 'passed', 'mode': 'retained-evidence-reconsumption', 'sourceSha256': source,
            'contractSha256': contract, 'manifestSha256': digest, 'files': len(inventory),
            'cases': len(receipt['cases']), 'familyHits': receipt['executions'], 'consumerControls': len(checks)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='operation', required=True)
    create = commands.add_parser('export')
    create.add_argument('--run', type=Path, required=True)
    create.add_argument('--output', type=Path, required=True)
    check = commands.add_parser('verify')
    check.add_argument('--capsule', type=Path, required=True)
    check.add_argument('--expected-manifest-sha256', required=True)
    args = parser.parse_args()
    if args.operation == 'export':
        print(export(args.run.resolve(strict=True), args.output.resolve()))
    else:
        print(json.dumps(verify(Path(__file__).resolve().parents[1], args.capsule.resolve(strict=True),
                                args.expected_manifest_sha256), sort_keys=True))


if __name__ == '__main__':
    main()
