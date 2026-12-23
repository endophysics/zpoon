"""Seal or reconsume the two current, independently checked observation capsules."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

READER = Path(__file__).resolve().parent
sys.path.insert(0, str(READER))
import review_transport as transport
from review_transport import load, require
from transparent_delivery import content, GATES

MANIFEST = 'delivery.json'
SCRIPT = 'script-vm.tar.gz'
COMPONENTS = 'components.tar.gz'
CAPSULES = {SCRIPT: ('script_vm_capsule.py', 'script-vm-capsule.json'),
            COMPONENTS: ('zip219_review.py', 'zip219-review.json')}
GENERATED = 'examples/downstream/lake-manifest.json'


def encoded(data):
    return (json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()


def consume(name, archive, pin, vendor, selection):
    """The issuer cannot supply the interpreter, checker path, options or module search path."""
    reader, manifest_name = CAPSULES[name]
    with tempfile.TemporaryDirectory() as temp:
        issued = Path(temp).resolve() / 'issued'
        transport.unpack(archive, issued, manifest_name, pin)
        manifest = load(issued / manifest_name)
        for field in ('sourceSha256', 'contractDigest'):
            require(manifest[field] == selection[field], f'{name}: foreign {field}')
        command = [sys.executable, '-I', '-B', str(READER / reader), 'verify', '--issued-root', str(issued),
                   '--manifest-sha256', pin, '--vendor', str(vendor)]
        if name == COMPONENTS:
            command.append('--require-all')
        result = subprocess.run(command, cwd=temp, env={'PATH': ''}, text=True, capture_output=True)
        require(result.returncode == 0, f'{name}: detached verification failed: {result.stderr}')
        checked = json.loads(result.stdout, object_pairs_hook=transport.unique)
        require(checked['manifestSha256'] == pin and all(checked[key] == selection[key]
                for key in ('sourceSha256', 'contractDigest')), f'{name}: foreign verification')
        if name == COMPONENTS:
            require(checked['partial'] is False and checked['selection'] == GATES and
                    checked['gates'].keys() == set(GATES), 'incomplete experimental selection')
            gates = checked['gates']
            generated = content(issued / GENERATED)
            vendor_pin = checked['verifiedVendor']
        else:
            require(checked['gate'] == 'script-vm', 'wrong Script gate')
            gates = {'script-vm': {k: checked[k] for k in ('executions', 'families', 'receiptSha256')}}
            generated = content(issued / 'generated' / GENERATED)
            vendor_pin = manifest['externalVendor']
        return {'role': manifest_name, 'manifestSha256': pin, 'reader': content(READER / reader),
                'selection': selection, 'gates': gates, 'scope': checked['scope']}, vendor_pin, generated


def describe(files, pins, selection, vendor):
    require(files.keys() == pins.keys() == CAPSULES.keys(), 'wrong delivery selection')
    payload = {}
    external = generated = None
    for name in CAPSULES:
        observation, pin, lake = consume(name, files[name], pins[name], vendor, selection)
        require(external is None or pin == external, 'different external Zebra selections')
        require(generated is None or lake == generated, 'different downstream manifests')
        external, generated = pin, lake
        payload[name] = {**content(files[name]), **observation}
    return {'schema': 'zpoon.script-delivery.v1', 'included': payload,
            'generatedSource': {GENERATED: generated}, 'external': {'vendor/zebra': external},
            'notSelected': ['predecessor distributions', 'separate Linux campaign', 'full bounded suite'],
            'scope': 'Retained observations; no rebuild, archived binary execution or NU8 admission.'}


def export(archive, directory, pins, selection, vendor):
    files = {name: directory / name for name in CAPSULES}
    manifest = describe(files, pins, selection, vendor)
    pin = transport.pack(archive, files, MANIFEST, encoded(manifest))
    # The outer archive does not contain its own identity or the descriptor.
    return {'schema': 'zpoon.script-distribution.v1', 'archive': content(archive),
            'manifestSha256': pin, 'delivery': manifest}


def verify(archive, descriptor, expected, selection, vendor):
    require(content(descriptor)['sha256'] == expected, 'wrong detached descriptor')
    record = load(descriptor)
    require(record.keys() == {'schema', 'archive', 'manifestSha256', 'delivery'} and
            record['schema'] == 'zpoon.script-distribution.v1', 'invalid distribution descriptor')
    require(encoded(record['archive']) == encoded(content(archive)), 'wrong transported archive size or hash')
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp).resolve() / 'delivery'
        transport.unpack(archive, root, MANIFEST, record['manifestSha256'])
        manifest = load(root / MANIFEST)
        require(encoded(record['delivery']) == encoded(manifest), 'descriptor names a different delivery')
        payload = manifest['included']
        require(transport.archive_files(root) == {*CAPSULES, MANIFEST} and payload.keys() == CAPSULES.keys(),
                'missing or unexpected delivery role')
        files = {name: root / name for name in CAPSULES}
        for name, path in files.items():
            require(all(payload[name][k] == v for k, v in content(path).items()), f'{name}: wrong capsule bytes')
        pins = {name: row['manifestSha256'] for name, row in payload.items()}
        actual = describe(files, pins, selection, vendor)
        require(encoded(actual) == encoded(manifest), 'stale delivery inventory or result')
    return {'descriptorSha256': expected, 'archive': record['archive'], 'manifestSha256': record['manifestSha256'],
            'verified': actual}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--vendor', required=True, type=Path)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--source-sha256', required=True)
    parser.add_argument('--contract-digest', required=True)
    commands = parser.add_subparsers(dest='operation', required=True)
    make = commands.add_parser('export')
    make.add_argument('directory', type=Path, help='directory containing script-vm.tar.gz and components.tar.gz')
    make.add_argument('--script-manifest-sha256', required=True)
    make.add_argument('--components-manifest-sha256', required=True)
    check = commands.add_parser('verify')
    check.add_argument('descriptor', type=Path)
    check.add_argument('--descriptor-sha256', required=True)
    args = parser.parse_args()
    require(re.fullmatch('[0-9a-f]{40}', args.revision) and all(re.fullmatch('[0-9a-f]{64}', h)
            for h in (args.source_sha256, args.contract_digest)), 'invalid source selection')
    selection = {'branch': 'experimental/nu8', 'revision': args.revision,
                 'sourceSha256': args.source_sha256, 'contractDigest': args.contract_digest}
    archive = args.archive.parent.resolve(strict=True) / args.archive.name
    vendor = args.vendor.absolute()
    if args.operation == 'export':
        pins = {SCRIPT: args.script_manifest_sha256, COMPONENTS: args.components_manifest_sha256}
        result = export(archive, args.directory.resolve(strict=True), pins, selection, vendor)
    else:
        result = verify(archive, args.descriptor, args.descriptor_sha256, selection, vendor)
    sys.stdout.buffer.write(encoded(result))


if __name__ == '__main__':
    main()
