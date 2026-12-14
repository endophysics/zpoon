"""Seal or inspect the final private V7 review transport, never executing its contents."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import review_transport as transport
from review_transport import digest, load, require

HANDOFF = 'handoff.json'
ORIGINAL = 'previous/handoff.json'
PROBES = {'v7_transparent_probe': 'v7-transparent', 'fees_nsm_probe': 'fees-nsm'}
CURRENT = ('review.tar.gz', 'manifest.sha256', 'verified.json', 'controls.log', *PROBES)
GATES = ['zip219', 'v7-shielded', 'v7-transparent', 'fees-nsm']


def content(path):
    transport.regular(path)
    return {'bytes': path.stat().st_size, 'sha256': digest(path)}


def previous(directory, expected):
    # This separate, pre-existing pin selects the complete historical inventory,
    # not whatever survived the latest filtering or the new handoff writer.
    require(digest(directory / HANDOFF) == expected, 'wrong original handoff')
    original = load(directory / HANDOFF)
    names = original['delivery']
    require({'components/v7_transparent_probe.zst', 'linux/linux-evidence.tar.zst',
             'linux/verified.json', 'components/fee-boundary/receipt.json'} <= names.keys()
            and HANDOFF not in names, 'incomplete original scope')
    for name in names:
        transport.relative(name)
    return original


def roles(original):
    return {ORIGINAL, *('previous/' + name for name in original['delivery']),
            *('components/' + name for name in CURRENT)}


def describe(root, original, revision):
    from compression import zstd
    require(re.fullmatch('[0-9a-f]{40}', revision), 'invalid revision')
    inventory = {name: content(root / name) for name in sorted(roles(original))}
    for name, item in original['delivery'].items():
        require(inventory['previous/' + name] == item, f'changed original: {name}')
    old_probe = original['executed']['probes']['v7_transparent_probe']
    with zstd.open(root / 'previous/components/v7_transparent_probe.zst', 'rb') as stream:
        raw = hashlib.file_digest(stream, 'sha256').hexdigest()
        require({'bytes': stream.tell(), 'sha256': raw} == old_probe, 'wrong original executable')
    components = root / 'components'
    result = load(components / 'verified.json')
    pin = (components / 'manifest.sha256').read_text().strip()
    require(result['manifestSha256'] == pin and result['selection'] == GATES and result['partial'] is False,
            'different or partial component export')
    with tempfile.TemporaryDirectory() as temp:
        issued = Path(temp) / 'issued'
        transport.unpack(components / 'review.tar.gz', issued, 'zip219-review.json', pin)
        manifest = load(issued / 'zip219-review.json')
        require(all(manifest[key] == result[key] for key in ('sourceSha256', 'contractDigest', 'selection', 'scope'))
                and manifest['externalVendor'] == result['verifiedVendor'], 'stale component report')
        plans = {'zip219': manifest['dependencies'], **manifest['components']}
        require(plans.keys() == result['gates'].keys() == set(GATES), 'missing gate')
        for gate, plan in plans.items():
            receipt = issued / transport.relative(plan['receipt'])
            require(digest(receipt) == result['gates'][gate]['receiptSha256'], f'stale {gate} receipt')
    prefix = 'lean/.lake/build/bin/'
    for name, gate in PROBES.items():
        item = plans[gate]['rebuildOnly'][prefix + name]
        require(inventory['components/' + name] == {key: item[key] for key in ('bytes', 'sha256')},
                f'wrong current executable: {name}')
    rebuild = {gate: {name: row for name, row in plan['rebuildOnly'].items()
                      if name not in {prefix + probe for probe in PROBES}} for gate, plan in plans.items()}
    return {'schema': 'zpoon.transparent.delivery.v1', 'revision': revision,
            'sourceSha256': result['sourceSha256'], 'contractDigest': result['contractDigest'],
            'included': inventory, 'externalPrerequisite': {'vendor/zebra': manifest['externalVendor']},
            'rebuildOnly': rebuild, 'notSupplied': ['current Linux campaign', 'proving parameters'],
            'current': {'observations': result, 'platform': plans['fees-nsm']['toolchain']['leanVersion']},
            'previous': {**{k: original[k] for k in ('revision', 'sourceSha256', 'contractDigest')},
                         'transparentExecutable': old_probe, 'scope': 'original delivery, including Linux; not rerun'}}


def export(archive, directory, previous_pin, revision):
    directory = directory.resolve(strict=True)
    original = previous(directory / 'previous', previous_pin)
    handoff = describe(directory, original, revision)
    files = {name: directory / name for name in roles(original)}
    data = (json.dumps(handoff, sort_keys=True, indent=2) + '\n').encode()
    pin = transport.pack(archive, files, HANDOFF, data)
    return {'archive': content(archive), 'handoffSha256': pin, 'previousSha256': previous_pin}


def verify(archive, archive_pin, handoff_pin, previous_pin):
    sealed = content(archive)
    require(sealed['sha256'] == archive_pin, 'wrong transported archive')
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp).resolve() / 'delivery'
        transport.unpack(archive, root, HANDOFF, handoff_pin)
        original = previous(root / 'previous', previous_pin)
        required = roles(original)
        handoff = load(root / HANDOFF)
        require(transport.archive_files(root) == required | {HANDOFF} and handoff['included'].keys() == required,
                'missing or unexpected delivery role')
        require(handoff == describe(root, original, handoff['revision']), 'stale delivery inventory or export')
    return {'archive': sealed, 'handoffSha256': handoff_pin, 'previousSha256': previous_pin,
            'revision': handoff['revision'], 'sourceSha256': handoff['sourceSha256'],
            'contractDigest': handoff['contractDigest'], 'verifiedMembers': sorted(required | {HANDOFF}),
            'scope': 'archive membership and identities only; external inputs unchecked; no execution or replay'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--previous-sha256', required=True)
    subs = parser.add_subparsers(dest='operation', required=True)
    make = subs.add_parser('export')
    make.add_argument('directory', type=Path, help='previous/ and components/ trees')
    make.add_argument('--revision', required=True)
    check = subs.add_parser('verify')
    check.add_argument('--archive-sha256', required=True)
    check.add_argument('--handoff-sha256', required=True)
    args = parser.parse_args()
    path = args.archive.parent.resolve(strict=True) / args.archive.name
    if args.operation == 'export':
        result = export(path, args.directory, args.previous_sha256, args.revision)
    else:
        result = verify(path, args.archive_sha256, args.handoff_sha256, args.previous_sha256)
    print(json.dumps(result, indent=2, sort_keys=True))
