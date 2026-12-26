#!/usr/bin/env python3
"""Pack RedPallas observations or reconsume them beside a relocated source export.

Use a trusted copy of this reader. The detached inventories and revision must
be selected independently; an editable archive does not authenticate execution.
No Lean, native or fixture binaries are run by the reader.
"""

import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import integrity
import public_consumer
import review_transport as transport
import source_inventory
from lean_artifacts import checked_lean_toolchain
from offline_config import keys
from pallas import inventory

import client_artifacts
import client_controls
import controls
import history
import history_reader
import history_source
import primitive
from history_source import identity, require, same, wire

MANIFEST = 'redpallas-evidence.json'
CLIENT_FIELDS = ('schema', 'client', 'target', 'toolchain', 'toolchain_version', 'package_inputs', 'inputs',
                 'build_ms', 'linked', 'executable_sha256', 'sources', 'bindings')
CONFIG_FILES = {'lakefile.toml', 'lake-manifest.json', 'lean-toolchain'}
ARTIFACT_FIELDS = {'artifact', 'artifact_root', 'artifact_sha256', 'available_regions'}
LIMIT = 200_000_000
CLAIMS = {
    'bytes': 'Zcash.Primitives.RedPallas.verify_iff',
    'pure': 'Zcash.Validation.Historical.RedPallas.validateExact_installed',
    'staged': 'Zcash.Validation.Historical.RedPallas.validateExactM_installed',
    'authorization': 'Zcash.Validation.Historical.RedPallas.Installed.localAuthorization',
    'signatures': 'Zcash.Validation.Historical.RedPallas.Authorized.signatures',
}


def expected_files():
    names = {'selection.md', 'claims.log', 'architecture.log', 'client-portable.json',
             'primitive-controls.json', 'history-controls.json', 'audit/inventory.json'}
    names.update(f'audit/{key}.log' for key in inventory.REDPALLAS)
    names.update(f'history/{name}' for name in (*history_source.SOURCE_FILES, *history_reader.ARTIFACTS,
                                                history_reader.REPORT))
    names.update(f'primitive/{name}' for name in (*primitive.ARTIFACTS, primitive.REPORT))
    names.update(f'primitive/issued/{name}' for name in primitive.SOURCE_FILES)
    names.update(f'controls/{name}.{suffix}' for name in (*controls.PRIMITIVE, *controls.GATES, *controls.SPEC_CASES)
                 for suffix in ('json', 'input', 'output'))
    return names


def client_projection(path):
    """Keep the fresh client and all bindings, not temporary host paths."""
    record, = transport.load(path)
    data = {key: record[key] for key in CLIENT_FIELDS}
    for row in data['sources'].values():
        del row['source']
    for edge in data['bindings']:
        edge['artifact'] = Path(edge['artifact']).name
        for region in edge['available_regions']:
            region['path'] = Path(region['path']).name
    return {'original': identity(path), 'observation': data}


def _client_metadata(report, version, package_inputs, consumer_toolchain, target):
    keys(report, {'original', 'observation'}, 'portable client')
    original = keys(report['original'], {'bytes', 'sha256'}, 'original client report')
    require(type(original['bytes']) is int and original['bytes'] > 0 and
            client_artifacts.valid_digest(original['sha256']), 'original client identity')
    client = keys(report['observation'], CLIENT_FIELDS, 'client observation')
    same([client['schema'], client['target'], client['client'], client['toolchain'], client['toolchain_version']],
         ['zpoon.public-consumer.closure.v3', target, public_consumer._PUBLIC_TARGETS[target][0], public_consumer.TOOLCHAIN,
          version], 'client selection')
    same(client['package_inputs'], package_inputs, 'client package inputs')
    # Only the consumer's toolchain file was copied verbatim. Its Lake config
    # and manifest contained temporary paths; their digests are observations.
    inputs = client['inputs']
    require(isinstance(inputs, dict) and inputs.keys() == CONFIG_FILES and
            inputs['lean-toolchain'] == consumer_toolchain and
            all(client_artifacts.valid_digest(value) for value in inputs.values()), 'client consumer inputs')
    require(client_artifacts.valid_digest(client['executable_sha256']), 'client executable digest')
    linked = keys(client['linked'], {'elapsed_ms', 'timeout_seconds'}, 'linked client')
    require(type(client['build_ms']) is int and client['build_ms'] >= 0 and
            type(linked['elapsed_ms']) is int and type(linked['timeout_seconds']) is int and
            linked['timeout_seconds'] == public_consumer._LINKED_STARTUP_TIMEOUT and
            0 <= linked['elapsed_ms'] <= 1000 * linked['timeout_seconds'], 'public client startup')
    return client


def client_checker(compiler, target, required, forbidden):
    """Derive one expectation from selected files, never from reported imports."""
    package = ROOT / 'lean'
    example = ROOT / 'examples/public'
    version = compiler['version']
    toolchain = checked_lean_toolchain(ROOT, version)['toolchain']
    require(toolchain == public_consumer.TOOLCHAIN == (package / 'lean-toolchain').read_text().strip()
            == (example / 'lean-toolchain').read_text().strip(), 'selected client toolchain')
    package_inputs = {name: transport.digest(package / name) for name in CONFIG_FILES}
    consumer_toolchain = transport.digest(example / 'lean-toolchain')
    module = public_consumer._PUBLIC_TARGETS[target][0]
    sources = public_consumer._scan(example / f'{module}.lean', package, client_module=module)
    require(required <= sources.keys(), f'missing public refinement for {module}')
    for name, node in sources.items():
        require(not (name + '.').startswith(forbidden), f'forbidden {module} dependency: {name}')
        del node['source']
    # The producer queries importers in sorted order and preserves --deps order
    # within each header, including the two implicit Init phases.
    expected = [{'importer': name, **edge} for name in sorted(sources) for edge in sources[name]['imports']]

    def check(report):
        client = _client_metadata(report, version, package_inputs, consumer_toolchain, target)
        observed = client['sources']
        require(isinstance(observed, dict) and observed.keys() == sources.keys(), 'client source closure')
        same(observed, sources, 'client source header')
        bindings = client['bindings']
        require(isinstance(bindings, list) and len(bindings) == len(expected), 'client import bindings')
        for row, edge in zip(bindings, expected, strict=True):
            require(isinstance(row, dict) and row.keys() == edge.keys() | ARTIFACT_FIELDS and
                    all(type(row[k]) is type(v) and row[k] == v for k, v in edge.items()), 'client import bindings')
        groups = client_artifacts.check(bindings)
        return {'modules': len(sources), 'bindings': len(bindings), 'artifactGroups': groups,
                'executable': client['executable_sha256']}

    return check


def check_client(data, compiler, *, challenge=False):
    check = client_checker(compiler, 'redpallas_client',
                           {'Zcash.Primitives.RedPallas', 'Zcash.Primitives.RedPallas.Proofs'},
                           ('Zcash.Validation.', 'Zcash.Chain.', 'Zcash.Experimental.'))
    report = transport.load(data / 'client-portable.json')
    result = check(report)
    if challenge:
        result['controls'] = client_controls.run(report, check)
    return result


def contract_selection():
    contract = integrity.read_contract(ROOT / 'requirements/current-contract.json')
    require(not contract['integrity']['violations'], 'selected contract has integrity violations')
    prefix = 'claim:orchard:redpallas-'
    selected = {row['id'][len(prefix):]: row['declaration'] for row in contract['claims'] if row['id'].startswith(prefix)}
    same(selected, CLAIMS, 'selected local RedPallas claims')
    return contract['digest']


def seal(data, trusted, revision):
    require(re.fullmatch('[a-f0-9]{40}', revision) is not None, 'expected full source revision')
    return {'schema': 1, 'source': revision, 'inventory': identity(trusted), 'contract': contract_selection(),
            'files': {name: identity(data / name) for name in sorted(expected_files())}}


def issue(data, args):
    client = data / 'client-portable.json'
    with client.open('xb') as stream:
        stream.write(wire(client_projection(args.client)))
    same(sorted(transport.archive_files(data)), sorted(expected_files()), 'exact review inventory')
    manifest = seal(data, args.source_inventory, args.revision)
    files = {name: data / name for name in manifest['files']}
    require(args.archive.name.endswith('.tar.xz'), 'expected .tar.xz')
    digest = transport.pack(args.archive, files, MANIFEST, wire(manifest))
    require(args.archive.stat().st_size <= LIMIT, 'oversize evidence')
    return {'archive': identity(args.archive), 'manifestSha256': digest, 'contract': manifest['contract']}


def verify(data, args):
    require(ROOT.name == 'main', 'relocate the supplied source into main/')
    source = source_inventory.verify(ROOT, args.source_inventory)
    same(source['external'], {'vendor/zebra': history_source.ZEBRA}, 'native source selection')
    require(args.archive.stat().st_size <= LIMIT, 'oversize evidence')
    transport.unpack(args.archive, data, MANIFEST, args.manifest_sha256)
    same(sorted(transport.archive_files(data)), sorted(expected_files() | {MANIFEST}), 'exact review inventory')
    same(transport.load(data / MANIFEST), seal(data, args.source_inventory, args.revision), 'evidence selection')
    compiler = transport.load(data / 'audit/inventory.json')['compiler']
    audit = inventory.verify_audit('redpallas', data / 'audit', ROOT.parent, compiler)
    client = check_client(data, compiler, challenge=True)
    mutations = controls.campaign(data)
    vectors = primitive.controls(data / 'primitive')
    same(vectors, transport.load(data / 'primitive-controls.json'), 'primitive reader attack outcomes')
    attacks = history.attack(data / 'history')
    same(attacks, transport.load(data / 'history-controls.json'), 'history reader attack outcomes')
    outcomes = transport.load(data / 'history' / history_reader.REPORT)['outcomes']
    return {'client': client, 'audit': audit, 'primitive': vectors['pristine'], 'controls': mutations,
            'readerRefusals': len(client['controls']) + len(vectors['controls']) + len(attacks['resealedAttacksRejected']),
            'history': {actor: {k: outcomes[actor][k] for k in ('acceptedOriginals', 'attempts', 'tip')}
                        for actor in ('default', 'local')}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    pack = modes.add_parser('pack')
    pack.add_argument('--client', type=Path, required=True)
    check = modes.add_parser('verify')
    check.add_argument('--manifest-sha256', required=True)
    for mode in (pack, check):
        mode.add_argument('--revision', required=True)
        mode.add_argument('--source-inventory', type=Path, required=True)
        mode.add_argument('--archive', type=Path, required=True)
        mode.add_argument('--data', type=Path, required=True)
    options = parser.parse_args()
    run = issue if options.mode == 'pack' else verify
    print(json.dumps(run(options.data.resolve(), options), sort_keys=True))
