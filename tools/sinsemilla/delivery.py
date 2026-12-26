#!/usr/bin/env python3
"""Issue or reconsume a source-selected Sinsemilla qualification slice.

Select the reader, source inventory, revision and evidence manifest digest
independently. Reconsumption runs no captured executable or Lean elaborator.
"""

import argparse
import json
from pathlib import Path
import re
import sys

import acceptance
import frontier
import representatives
import vectors
import history_source
from history_source import identity, same, wire
import integrity
import review_transport as transport
import source_inventory
from pallas import inventory
from redpallas import review as red
from review_transport import require

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = 'sinsemilla-evidence.json'
LIMIT = 200_000_000
P = 'Zcash.Primitives.Sinsemilla.'
H = 'Zcash.Chain.Historical.Sinsemilla.'
F = 'Zcash.Validation.Historical.MixedBlockValidation.'
CLAIMS = {
    'generator-realization': P + 'ofLedger', 'protocol': P + 'protocol',
    'fixed-compression': P + 'tree_readback', 'canonical-action': P + 'canonical',
    'action-note': P + 'note_eq', 'action-ivk': P + 'ivk_eq',
    'concrete-empty': P + 'initialRoot', 'protocol-exchange': H + 'protocolExchange',
    'concrete-exchange': 'Zcash.Validation.Historical.ConcreteSinsemilla.truthful',
    'local-pure': F + 'finishConcreteSinsemilla_source', 'local-staged': F + 'finishMConcreteSinsemilla_success',
    'local-history': H + 'History.acceptedCut', 'protocol-history': H + 'History.protocolCut',
    'local-indexed-consumer': H + 'indexedLeafAtInstalledAnchor',
}


def expected_files():
    names = {'selection.md', 'claims.log', 'architecture.log', 'client-portable.json', 'audit/inventory.json',
             'check.log', 'contract.log', 'client.log'}
    names.update(f'audit/{name}.log' for name in inventory.SINSEMILLA)
    names.update(('representatives/lean.stdout', 'representatives/lean.stderr'))
    names.update(f'history/{name}' for name in (*history_source.SOURCE_FILES, *acceptance.baseline.ARTIFACTS,
                 acceptance.baseline.REPORT, *acceptance.CHANNELS, acceptance.REPORT))
    names.update(f'frontier/{name}' for name in ('lean.stdout', 'lean.stderr', 'custody.stdout', 'custody.stderr',
                                                  'native.stdin', 'native.stdout', 'native.stderr'))
    names.update(f'primitive/literals/{name}' for name in vectors.ref.SOURCES)
    names.update(f'primitive/literals/{crate}-LICENSE-MIT' for crate in ('sinsemilla-0.2.0', 'orchard-0.16.0'))
    names.update(f'primitive/{name}.{field}' for name in vectors.COMMAND_INPUTS for field in ('stdout', 'stderr'))
    names.update(f'primitive/{name}' for name in ('requests.json', 'commands.json', 'identity.json', 'inventory.json',
                 'SinsemillaReversedDriver.lean', 'expected-lean.json', 'expected-native.json',
                 'coupled-lean-input.json', 'coupled-native-input.json', 'controls.json'))
    return names


def selection(data, args):
    require(re.fullmatch('[a-f0-9]{40}', args.revision), 'full revision required')
    contract = integrity.read_contract(ROOT / 'requirements/current-contract.json')
    require(not contract['integrity']['violations'], 'selected contract has violations')
    claims = {r['id']: r for r in contract['claims']}
    for key, name in CLAIMS.items():
        claim = claims['claim:note-tree:' + key]
        require(claim['declaration'] == name and not set(claim['axioms']) - {'propext', 'Quot.sound', 'Classical.choice'},
                f'unexpected principal claim: {key}')
    return {'schema': 1, 'source': args.revision, 'inventory': identity(args.source_inventory),
            'contract': contract['digest'], 'files': {k: identity(data / k) for k in sorted(expected_files())}}


def check_binary(row, target):
    role = row['role']
    require(row['sha256'] == target['sha256'] and type(row['bytes']) is int and row['bytes'] > 0 and
            ('bytes' not in target or row['bytes'] == target['bytes']), f'binary identity: {role}')
    if role == 'vectors':
        require(row['filename'] == Path(target['path']).name and
                vectors.architecture(row['architecture']) == target['architecture'], 'vector architecture record')
    else:
        require(row['architecture'] == 'Mach-O 64-bit executable arm64', f'binary architecture: {role}')


def check(data):
    compiler = transport.load(data / 'audit/inventory.json')['compiler']
    audit = inventory.verify_audit('sinsemilla', data / 'audit', ROOT.parent, compiler)
    checker = red.client_checker(compiler, 'sinsemilla_client',
        {'Zcash.Chain.Historical.SinsemillaConsumer', 'Zcash.Primitives.Sinsemilla.Concrete'},
        ('Zcash.Experimental.', 'Zcash.Primitives.Ironwood.', 'Ironwood.'))
    client = checker(transport.load(data / 'client-portable.json'))
    primitive = vectors.verify(data / 'primitive')
    producer = transport.load(data / 'primitive/identity.json')
    same(producer['lean_interpreter']['sha256'], compiler['sha256'], 'different Lean compiler')
    programs = transport.load(data / 'history' / acceptance.baseline.REPORT)['programs']
    binaries = transport.load(data / 'architecture.log')
    same(sorted(row['role'] for row in binaries), sorted([*programs, 'vectors', 'lean']), 'binary inventory')
    targets = {**programs, 'vectors': producer['native_binary'], 'lean': compiler}
    for row in binaries:
        check_binary(row, targets[row['role']])
    modules = transport.load(data / 'audit/inventory.json')['modules']
    artifacts = {'lean/.lake/build/lib/lean/' + module.replace('.', '/') + suffix: obj['sha256']
                 for module, record in modules.items() for suffix, obj in record['compiled'].items()}
    for part, digest in producer['lean_companions'].items():
        same(artifacts.get(part), digest, 'missing or different primitive artifact: ' + part)
    prefixes = frontier.verify(data / 'frontier')
    require((data / 'frontier/custody.stdout').read_text().strip() == 'constructed: true, substituted: false'
            and not (data / 'frontier/custody.stderr').read_bytes(), 'wrong installation custody observation')
    observed = acceptance.verify(data / 'history')
    return {'claims': CLAIMS, 'audit': audit, 'client': client, 'primitive': primitive, 'prefixes': prefixes,
            'representatives': representatives.verify(data / 'representatives', data / 'primitive'),
            'history': {key: observed[key] for key in ('accepted', 'attempts', 'tip', 'observed', 'children')},
            'readerRefusals': len(observed['readerRefusals']),
            'limits': 'Reconsumed issued observations and source. No executable, private artifact or proof rerun.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    issue = commands.add_parser('issue')
    issue.add_argument('--client', required=True, type=Path)
    verify = commands.add_parser('verify')
    verify.add_argument('--manifest-sha256', required=True)
    for cmd in (issue, verify):
        cmd.add_argument('--source-inventory', required=True, type=Path)
        cmd.add_argument('--revision', required=True)
        cmd.add_argument('--archive', required=True, type=Path)
        cmd.add_argument('--data', required=True, type=Path)
    args = parser.parse_args()
    data = args.data.resolve()
    require(args.archive.name.endswith('.tar.xz'), 'expected .tar.xz')
    if args.command == 'issue':
        with (data / 'client-portable.json').open('xb') as stream:
            stream.write(wire(red.client_projection(args.client)))
        same(sorted(transport.archive_files(data)), sorted(expected_files()), 'exact qualification inventory')
        manifest = selection(data, args)
        digest = transport.pack(args.archive, {k: data / k for k in manifest['files']}, MANIFEST, wire(manifest))
        require(args.archive.stat().st_size <= LIMIT, 'oversize evidence')
        print(json.dumps({'archive': identity(args.archive), 'manifestSha256': digest, 'contract': manifest['contract']}))
    else:
        require(ROOT.name == 'main', 'relocate the selected source into main/')
        source = source_inventory.verify(ROOT, args.source_inventory)
        same(source['external'], {'vendor/zebra': history_source.ZEBRA}, 'native source selection')
        require(args.archive.stat().st_size <= LIMIT, 'oversize evidence')
        transport.unpack(args.archive, data, MANIFEST, args.manifest_sha256)
        same(sorted(transport.archive_files(data)), sorted(expected_files() | {MANIFEST}), 'exact membership')
        same(transport.load(data / MANIFEST), selection(data, args), 'selected evidence manifest')
        print(json.dumps(check(data), sort_keys=True))


if __name__ == '__main__':
    main()
