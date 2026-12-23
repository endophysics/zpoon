#!/usr/bin/env python3
"""Transfer an intact Script distribution, its original checkout and new caller controls."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import review_transport as transport
import script_delivery as delivery
import script_vm_capsule as capsule
import script_vm_mutations as mutations
from observations import LEGACY_SOURCE_POLICY, canonical_hash, source_inventory
from review_transport import archive_files, digest, load, require
from script_delivery import encoded
from script_vm_capsule import content

MANIFEST = 'transfer.json'
ARCHIVE = 'review/reconciled.tar.gz'
DESCRIPTOR = 'review/distribution.json'
INVENTORY = 'source-inventory.json'
# Only the assurance delta, never a second version of the validator or a
# replacement for the independently installed original Python readers.
CHANGES = ('docs/qualification.md', 'docs/script-execution.md', 'lean/Tests/ScriptCallerWitness.lean',
           'tests/script_delivery_controls.py', 'tests/script_transfer_controls.py', 'tools/script_caller_witness.py',
           'tools/script_transfer.py', 'tools/script_vm_mutations.py', 'tools/script_vm_qualification.py')


@contextmanager
def script_payload(archive, record):
    require(content(archive) == record['archive'], 'wrong transferred distribution')
    with tempfile.TemporaryDirectory() as temp:
        outer = Path(temp).resolve() / 'outer'
        transport.unpack(archive, outer, delivery.MANIFEST, record['manifestSha256'])
        payload = record['delivery']['included']
        require(payload.keys() == delivery.CAPSULES.keys() and
                archive_files(outer) == {*delivery.CAPSULES, delivery.MANIFEST}, 'incomplete capsule selection')
        for name, role in payload.items():
            require(content(outer / name) == {k: role[k] for k in ('bytes', 'sha256')}, 'wrong capsule: ' + name)
        issued = outer.parent / 'script'
        transport.unpack(outer / delivery.SCRIPT, issued, capsule.MANIFEST, payload[delivery.SCRIPT]['manifestSha256'])
        yield issued


def check_source(root, rows, selection, vendor):
    source = root / 'source'
    require(load(root / INVENTORY) == rows and canonical_hash(rows) == selection['sourceSha256'],
            'wrong original source inventory')
    inventory = dict(rows)
    for name in ('lean/lake-manifest.json', delivery.GENERATED):
        require(name in inventory and content(source / name)['sha256'] == inventory[name],
                'wrong generated source: ' + name)
    actual = source_inventory(source, vendor=vendor, policy=LEGACY_SOURCE_POLICY)
    require([list(row) for row in actual] == rows, 'extracted source differs from selected inventory')
    # This supplement may change only the named assurance inputs. Compute its
    # closure over the measured original, without overlaying the old checkout.
    current = dict(actual)
    for name in CHANGES:
        path = root / 'changes' / name
        require(content(path) == content(ROOT / name), 'foreign follow-up source: ' + name)
        current[name] = digest(path)
    return canonical_hash(sorted(current.items()))


def check_layout(root, manifest):
    required = {ARCHIVE, DESCRIPTOR, INVENTORY, 'callers/report.json', 'source/' + delivery.GENERATED,
                'source/lean/lake-manifest.json', *('changes/' + name for name in CHANGES)}
    files = archive_files(root)
    require(required <= files, 'incomplete review transfer: ' + str(sorted(required - files)))
    require(files == {*manifest['files'], MANIFEST} and MANIFEST not in manifest['files'], 'wrong transfer members')
    for name, role in manifest['files'].items():
        require(name in required or name.startswith(('source/', 'callers/')), 'unexpected role: ' + name)
        require(content(root / name) == role, 'wrong transfer member: ' + name)


def check_received(root, original, vendor, descriptor_pin):
    manifest = load(root / MANIFEST)
    require(manifest['schema'] == 'zpoon.script-transfer.v1' and re.fullmatch('[0-9a-f]{40}', manifest['revision']),
            'wrong transfer schema or revision')
    check_layout(root, manifest)
    descriptor = root / DESCRIPTOR
    require(digest(descriptor) == descriptor_pin, 'wrong original descriptor')
    record = load(descriptor)
    selection = record['delivery']['included'][delivery.SCRIPT]['selection']
    # The reader is chosen by the recipient, not by a member of the archive.
    tools = original / 'tools'
    require(not tools.resolve().is_relative_to(root), 'select independent original tools')
    transport.select_checker(root / 'source', tools)
    originals = archive_files(original)
    require(archive_files(root / 'source') == originals | {delivery.GENERATED} and all(
        manifest['files']['source/' + name] == content(original / name) for name in originals),
        'source export differs from independent original')
    with script_payload(root / ARCHIVE, record) as issued:
        rows = load(issued / capsule.MANIFEST)['sourceInventory']
        current = check_source(root, rows, selection, vendor)
        require(manifest['sourceSha256'] == current, 'wrong follow-up closure')
        callers = mutations.check_callers(root / 'callers', root / 'source', issued / 'output', current,
                                          changes=root / 'changes')
    command = [sys.executable, '-I', '-B', str(tools / 'script_delivery.py'), ARCHIVE, '--vendor', str(vendor),
               '--revision', selection['revision'], '--source-sha256', selection['sourceSha256'],
               '--contract-digest', selection['contractDigest'], 'verify', DESCRIPTOR, '--descriptor-sha256', descriptor_pin]
    result = subprocess.run(command, cwd=root, env={'PATH': ''}, text=True, capture_output=True, check=False)
    require(result.returncode == 0, 'original distribution refused: ' + result.stderr)
    checked = json.loads(result.stdout, object_pairs_hook=transport.unique)
    require(checked['descriptorSha256'] == descriptor_pin and checked['verified'] == record['delivery'],
            'wrong original readback')
    return {'original': checked, 'followup': {'revision': manifest['revision'], 'sourceSha256': current,
            'callers': callers, 'scope': 'Local supplied-state finisher observations, not network acceptance.'}}


def export(archive, original, review, callers, revision, pin):
    descriptor = review / 'distribution.json'
    require(digest(descriptor) == pin, 'wrong original descriptor')
    record = load(descriptor)
    files = {ARCHIVE: review / 'reconciled.tar.gz', DESCRIPTOR: descriptor}
    # The input is a clean git archive, not the live checkout or an artifacts
    # filter. Install the generated input from the campaign before packing.
    files.update({'source/' + name: original / name for name in archive_files(original)})
    files.update({'changes/' + name: ROOT / name for name in CHANGES})
    files.update({'callers/' + name: callers / name for name in archive_files(callers)})
    with script_payload(files[ARCHIVE], record) as issued:
        files['source/' + delivery.GENERATED] = issued / 'source' / delivery.GENERATED
        files[INVENTORY] = issued.parent / INVENTORY
        files[INVENTORY].write_bytes(encoded(load(issued / capsule.MANIFEST)['sourceInventory']))
        manifest = {'schema': 'zpoon.script-transfer.v1', 'revision': revision,
                    'sourceSha256': load(callers / 'report.json')['sourceSha256'],
                    'files': {name: content(path) for name, path in files.items()}}
        inner = transport.pack(archive, files, MANIFEST, encoded(manifest))
    return {'schema': 'zpoon.script-transfer-descriptor.v1', 'archive': content(archive),
            'manifestSha256': inner, 'originalDescriptorSha256': pin}


def verify(archive, descriptor, original, vendor, destination):
    require(descriptor['schema'] == 'zpoon.script-transfer-descriptor.v1' and
            descriptor['archive'] == content(archive), 'wrong final transfer size or hash')
    transport.unpack(archive, destination, MANIFEST, descriptor['manifestSha256'])
    return check_received(destination, original, vendor, descriptor['originalDescriptorSha256'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--original', type=Path, required=True, help='independently selected clean git export')
    parser.add_argument('--vendor', type=Path, required=True)
    commands = parser.add_subparsers(dest='operation', required=True)
    make = commands.add_parser('export')
    make.add_argument('--review', type=Path, required=True)
    make.add_argument('--callers', type=Path, required=True)
    make.add_argument('--revision', required=True)
    make.add_argument('--original-descriptor-sha256', required=True)
    check = commands.add_parser('verify')
    check.add_argument('descriptor', type=Path)
    check.add_argument('destination', type=Path)
    check.add_argument('--descriptor-sha256', required=True)
    args = parser.parse_args()
    original = args.original.resolve(strict=True)
    vendor = args.vendor.absolute()
    # Resolve system aliases such as macOS /tmp, never the selected member itself.
    def local(path):
        return path.parent.resolve(strict=True) / path.name
    archive = local(args.archive)
    if args.operation == 'export':
        result = export(archive, original, args.review.resolve(strict=True), args.callers.resolve(strict=True),
                        args.revision, args.original_descriptor_sha256)
        # Never issue the detached descriptor on the strength of the staging tree.
        with tempfile.TemporaryDirectory() as temp:
            verify(archive, result, original, vendor, Path(temp).resolve() / 'received')
    else:
        descriptor = local(args.descriptor)
        require(content(descriptor)['sha256'] == args.descriptor_sha256, 'wrong transfer descriptor')
        result = verify(archive, load(descriptor), original, vendor, local(args.destination))
    sys.stdout.buffer.write(encoded(result))


if __name__ == '__main__':
    main()
