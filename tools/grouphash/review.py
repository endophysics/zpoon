#!/usr/bin/env python3
"""Issue or compare the GroupHash review slice against an independently selected source."""

import argparse
import json
from pathlib import Path
import re
import shlex
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))

import integrity
import public_consumer
import review_transport as transport
import source_inventory
from grouphash import client as public_client, qualify
from grouphash.compare import decode, wire
from offline_config import keys
from pallas import inventory
from redpallas import client_artifacts
from review_transport import require

MANIFEST = 'grouphash-review.json'
LIMIT = 200_000_000
GATES = {'Ironwood', 'allowances', 'check', 'diff', 'focused', 'kernel', 'native', 'update', 'worker'}
FILES = {
    'audit/inventory.json', 'client.json', 'claims.log', 'execution.json',
    *(f'audit/{name}.log' for name in inventory.GROUPHASH_ROUTES),
    'native/evidence.json', *(f'native/{name}' for name in qualify.EVIDENCE_FILES),
}


def selection(data, args):
    require(re.fullmatch(r'[0-9a-f]{40}', args.revision), 'expected full source revision')
    contract = integrity.read_contract(ROOT / qualify.CONTRACT)
    require(not contract['integrity']['violations'], 'invalid selected contract')
    require(public_consumer.TOOLCHAIN == 'leanprover/lean4:v' + contract['toolchain']['lean'],
            'selected contract compiler differs')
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
    rows = decode(path.read_bytes())
    require(isinstance(rows, list) and len(rows) == 1, 'expected one public client report')
    record = rows[0]
    result = public_client.validate(record, root=ROOT, compiler_version=compiler['version'])
    return {**result, 'path': record['executable']}


def _success(row, role):
    require(type(row) is dict and type(row.get('exitCode')) is int and row['exitCode'] == 0,
            f'execution {role} exitCode')
    if role != 'native':
        require(isinstance(row.get('command'), str) and row['command'].strip(), f'execution {role} command')


def execution(record, selected, compiler, external, native):
    """Check the structured success claims, not the contents of diagnostic logs."""
    require(isinstance(record, dict) and record.get('schema') == 'zpoon.grouphash.execution.v1',
            'execution schema')
    require(record.get('revision') == selected['revision'], 'execution revision')
    contract = {'digest': selected['contract'], **qualify.identity(ROOT / qualify.CONTRACT)}
    require(wire(record.get('contract')) == wire(contract), 'execution contract')
    require(wire(record.get('compiler')) == wire(compiler), 'execution compiler')
    inputs = record.get('inputs')
    require(isinstance(inputs, dict) and wire(inputs.get('inventory')) == wire(selected['sourceInventory']),
            'execution source inventory')

    client_run = record.get('client')
    _success(client_run, 'client')
    binary = client_run.get('executable')
    require(isinstance(binary, dict) and binary.get('sha256') == external['executable'] and
            type(binary.get('bytes')) is int and binary['bytes'] > 0 and
            isinstance(binary.get('format'), str) and binary['format'].strip(), 'execution client executable')
    require(client_run.get('entrypoints') == ['lake env lean --run GroupHashClient.lean', external['path']],
            'execution client entrypoints')
    profile = record.get('profileGate')
    _success(profile, 'profileGate')
    require(profile.get('types') == 'claims.log' and profile.get('bindings') == 'audit/inventory.json',
            'execution profile outputs')
    gates = keys(record.get('gates'), GATES, 'execution gates')
    for role, gate in gates.items():
        _success(gate, role)
    require(gates['update'].get('sameReviewedDelta') is True, 'execution reviewed contract delta')
    require(shlex.split(gates['check']['command'])[-3:] ==
            ['--expected-contract-digest', selected['contract'], 'check'], 'execution check contract')

    require(record.get('standaloneReviewPin') == native['manifestSha256'], 'execution native manifest')
    commands = gates['native'].get('commands')
    require(isinstance(commands, list) and len(commands) == 2 and commands[0] == native['launcher'] and
            isinstance(commands[1], list) and len(commands[1]) == 1 and isinstance(commands[1][0], str) and
            shlex.split(commands[1][0])[-2:] == ['--manifest-sha256', native['manifestSha256']],
            'execution native commands')
    require(wire(record.get('nativeSDK')) == wire(native['sdkArchives']), 'execution SDK selection')
    host = record.get('host')
    require(isinstance(host, dict) and (host.get('os'), host.get('machine')) ==
            (native['host']['platform'], native['host']['machine']), 'execution native host')
    lean = native['lean']
    if lean['workerSelection'] == 'selected':
        worker = {k: lean['executable'][k] for k in ('bytes', 'format', 'sha256')}
        require(wire(gates['worker'].get('executable')) == wire(worker), 'execution worker executable')

    # The optional recorded route is a dependency reconstruction, not another successful run.
    locks = record.get('historyLocks')
    recorded = locks.get('Recorded') if isinstance(locks, dict) else None
    require(isinstance(recorded, dict) and 'exitCode' not in recorded and
            recorded.get('fixtureSelectedNotExecuted') == transport.load(ROOT / 'tools/ironwood/locks/Recorded.json')['fixture'],
            'execution H424 fixture disclosure')
    result = {'successfulGates': sorted(GATES | {'client', 'profileGate'}), 'H424': 'not executed'}
    if 'reuse' in record:
        reuse = keys(record['reuse'], ('revision', 'manifestSha256', 'items'), 'execution reuse')
        items = reuse['items']
        require(isinstance(reuse['revision'], str) and re.fullmatch(r'[0-9a-f]{40}', reuse['revision']) and
                client_artifacts.valid_digest(reuse['manifestSha256']) and isinstance(items, list) and items and
                all(isinstance(item, str) for item in items) and len(set(items)) == len(items) and
                set(items) <= GATES | {'client', 'profileGate', 'audit', 'claims.log'}, 'execution reuse selection')
        result['reuse'] = reuse
    return result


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


def validate(data, selected):
    """Use one qualification policy both before sealing and after authenticating the inventory."""
    compiler = transport.load(data / 'audit/inventory.json')['compiler']
    audit = inventory.verify_checkout_audit('grouphash', data / 'audit', ROOT, compiler)
    external = client(data / 'client.json', compiler)
    controls = proof_control(data)
    native = qualify.read(argparse.Namespace(evidence=data / 'native', manifest_sha256=None), ROOT, compiler=compiler)
    account = execution(decode((data / 'execution.json').read_bytes()), selected, compiler, external, native)
    require(selected['files']['claims.log']['bytes'] > 0, 'empty ancillary claims.log')
    return {'audit': audit, 'client': external, 'controls': controls, 'execution': account, 'native': native,
            'claims.log': 'ancillary presentation only; nonempty file, expanded statements not checked',
            'scope': 'retained records; no compiler, worker or external client re-executed'}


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
        if (ROOT / source_inventory.INVENTORY).exists():
            source_inventory.verify(ROOT, args.source_inventory)
        else:
            require(source_inventory.inventory(ROOT) == transport.load(args.source_inventory),
                    'issue source inventory mismatch')
        manifest = selection(data, args)
        report = validate(data, manifest)
        pin = transport.pack(args.archive, {k: data / k for k in FILES}, MANIFEST, wire(manifest))
        require(args.archive.stat().st_size <= LIMIT, 'oversize evidence')
        print(json.dumps({'manifestSha256': pin, 'archive': qualify.identity(args.archive),
                          'contract': manifest['contract'], 'report': report}, sort_keys=True))
        return
    require(ROOT.name == 'main', 'relocate the selected source into main/')
    source_inventory.verify(ROOT, args.source_inventory)
    require(args.manifest_sha256 and args.archive.stat().st_size <= LIMIT, 'manifest pin and bounded archive required')
    transport.unpack(args.archive, data, MANIFEST, args.manifest_sha256)
    require(transport.archive_files(data) == FILES | {MANIFEST}, 'review inventory mismatch')
    manifest = selection(data, args)
    require(transport.load(data / MANIFEST) == manifest, 'manifest or source selection mismatch')
    print(json.dumps(validate(data, manifest), sort_keys=True))


if __name__ == '__main__':
    main()
