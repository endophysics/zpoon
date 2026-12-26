#!/usr/bin/env python3
"""Issue or compare the GroupHash review slice against an independently selected source."""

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
from grouphash import qualify
from grouphash.compare import wire
from pallas import inventory
from redpallas import client_artifacts
from review_transport import require

MANIFEST = 'grouphash-review.json'
LIMIT = 200_000_000
FILES = {
    'audit/inventory.json', 'client.json', 'claims.log', 'execution.json',
    *(f'audit/{name}.log' for name in inventory.GROUPHASH_ROUTES),
    'native/evidence.json', *(f'native/{name}' for name in qualify.EVIDENCE_FILES),
}


def selection(data, args):
    require(re.fullmatch(r'[0-9a-f]{40}', args.revision), 'expected full source revision')
    contract = integrity.read_contract(ROOT / qualify.CONTRACT)
    require(not contract['integrity']['violations'], 'invalid selected contract')
    by_id = {row['id']: row['declaration'] for row in contract['claims']}
    for key, name in {
        'frames': inventory.GROUPHASH + '.frames',
        'fits': inventory.GROUPHASH + '.fits_iff',
        'registry': inventory.GROUPHASH + '.registered_iff',
        'protocol': inventory.GROUPHASH + '.protocolBases',
        'xmd': inventory.GROUPHASH + '.expands_iff',
        'map': inventory.GROUPHASH + '.maps_iff',
        'rejection': inventory.GROUPHASH + '.hash_eq_none_iff',
        'binding': inventory.GROUPHASH + '.bindingKey_spec',
        'statement': inventory.GROUPHASH + '.exists_unique',
        'refinement': inventory.GROUPHASH + '.hash_eq_some_iff',
        'fixed': inventory.GROUPHASH + '.fixed',
        'bases': inventory.GROUPHASH + '.fixedBaseAgreement',
        'signatures': inventory.GROUPHASH + '.verify_iff',
        'accepted': inventory.ADOPTION + '.Installed.protocolSignatures',
        'deltas': inventory.ADOPTION + '.Installed.actionInstalledDeltasGroupHash',
        'provider': inventory.HISTORICAL + '.actionInstalledDeltasGroupHash',
    }.items():
        require(by_id.get('claim:orchard:grouphash-' + key) == name, f'missing claim: {key}')
    return {'schema': 'zpoon.grouphash.review.v1', 'revision': args.revision,
            'sourceInventory': qualify.identity(args.source_inventory), 'contract': contract['digest'],
            'files': {name: qualify.identity(data / name) for name in sorted(FILES)}}


def client(path, compiler):
    """Reconstruct the external import graph; never follow retained temporary paths."""
    record, = transport.load(path)
    require((record['client'], record['target'], record['toolchain'], record['toolchain_version']) ==
            ('GroupHashClient', 'grouphash_client', public_consumer.TOOLCHAIN, compiler['version']), 'wrong client')
    package = ROOT / 'lean'
    expected = public_consumer._scan(ROOT / 'examples/public/GroupHashClient.lean', package,
                                     client_module='GroupHashClient')
    require(not any(m.startswith(('Zcash.Validation.', 'Zcash.Chain.', 'Ironwood.', 'Clean.')) for m in expected),
            'unexpected client orchestration dependency')
    require(record['package_inputs'] == {name: transport.digest(package / name)
                                        for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')},
            'client package inputs differ')
    for node in (*expected.values(), *record['sources'].values()):
        del node['source']
    require(record['sources'] == expected, 'public source/import mismatch')
    edges = [{'importer': name, **edge} for name in sorted(expected) for edge in expected[name]['imports']]
    actual = record['bindings']
    require(len(edges) == len(actual), 'public import inventory')
    for row, edge in zip(actual, edges, strict=True):
        require(row.keys() == edge.keys() | {'artifact', 'artifact_root', 'artifact_sha256', 'available_regions'} and
                all(type(row[k]) is type(v) and row[k] == v for k, v in edge.items()), 'public import binding')
        row['artifact'] = Path(row['artifact']).name
        for part in row['available_regions']:
            part['path'] = Path(part['path']).name
    require(client_artifacts.valid_digest(record['executable_sha256']), 'external client binary identity')
    return {'modules': len(expected), 'artifactGroups': client_artifacts.check(actual),
            'executable': record['executable_sha256']}


def proof_control(data):
    """A different, valid theorem cannot replace the reordering obligation."""
    tag = 'grouphash-stages'
    log = (data / 'audit' / (tag + '.log')).read_text()
    record = transport.load(data / 'audit/inventory.json')['audits'][tag]
    roots = inventory._audit_roots(ROOT)
    args = inventory.GROUPHASH_ROUTES[tag]
    key = inventory.GROUPHASH + '.combine_eq_map_add'
    prefix = 'ROOT\t' + key + '\t'
    positive = 'ROOT\t' + inventory.GROUPHASH + '.combine_eq_zero_iff\t'
    rows = log.splitlines(keepends=True)
    replacement, = (r for r in rows if r.startswith(positive))
    changed = ''.join(replacement if r.startswith(prefix) else r for r in rows)
    inventory._check_audit_log(tag, log, record, args, roots)
    try:
        inventory._check_audit_log(tag, changed, record, args, roots)
    except ValueError as error:
        require(key in str(error), f'wrong proof-control failure: {error}')
        return {'unproved-isogeny-reordering': 'required homomorphism result substitution rejected'}
    raise ValueError('replaced proof root accepted')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('issue', 'verify'))
    parser.add_argument('--revision', required=True)
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--data', type=Path, required=True)
    parser.add_argument('--source-inventory', type=Path, required=True)
    parser.add_argument('--manifest-sha256')
    args = parser.parse_args()
    data = args.data.resolve()
    require(args.archive.name.endswith('.tar.xz'), 'expected .tar.xz')
    if args.action == 'issue':
        require(transport.archive_files(data) == FILES, 'review inventory differs')
        manifest = selection(data, args)
        pin = transport.pack(args.archive, {k: data / k for k in FILES}, MANIFEST, wire(manifest))
        require(args.archive.stat().st_size <= LIMIT, 'oversize evidence')
        print(json.dumps({'manifestSha256': pin, 'archive': qualify.identity(args.archive),
                          'contract': manifest['contract']}, sort_keys=True))
        return
    require(ROOT.name == 'main', 'relocate the selected source into main/')
    source_inventory.verify(ROOT, args.source_inventory)
    require(args.manifest_sha256 and args.archive.stat().st_size <= LIMIT, 'manifest pin and bounded archive required')
    transport.unpack(args.archive, data, MANIFEST, args.manifest_sha256)
    require(transport.archive_files(data) == FILES | {MANIFEST}, 'review inventory mismatch')
    require(transport.load(data / MANIFEST) == selection(data, args), 'manifest or source selection mismatch')
    compiler = transport.load(data / 'audit/inventory.json')['compiler']
    audit = inventory.verify_audit('grouphash', data / 'audit', ROOT.parent, compiler)
    external = client(data / 'client.json', compiler)
    qualify.read(argparse.Namespace(evidence=data / 'native', manifest_sha256=None), ROOT)
    print(json.dumps({'audit': audit, 'client': external, 'controls': proof_control(data),
                      'scope': 'retained bytes; no compiler, worker or external client re-executed'}, sort_keys=True))


if __name__ == '__main__':
    main()
