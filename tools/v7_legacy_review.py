#!/usr/bin/env python3
"""Export and reconsume legacy authorization evidence without executing archived programs."""
import argparse
import os
from pathlib import Path
import re
import sys
import tempfile

import review_transport as transport
import typed_coin_review as base
from v7_legacy_mutations import OUTCOME_BIN
from observations import canonical_hash
from v7_digest_json import equal, load

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'v7-legacy-delivery.json'
PROBE = 'lean/.lake/build/bin/v7_legacy_probe'
NATIVE = 'native/historical-canopy-reference'
EXTRA = base.EXTRA
PROTOCOL = base.PROTOCOL
PREFIX = base.PREFIX
require = transport.require
encoded = base.encoded
content = base.content
external = base.external
sources = base.sources
trusted = base.trusted


def qualify(root, output, probe, vendor, native):
    import v7_legacy_qualification
    return v7_legacy_qualification.verify(root, output, probe, vendor, native)


def preserved(root, directory, probe, vendor, native, result, index):
    import v7_legacy_preservation
    receipt = v7_legacy_preservation.verify(root, directory, probe, vendor, native, result['contractDigest'], index)
    require(equal(receipt['tools'], result['tools']), 'inconsistent preservation toolchain')
    return receipt


def export(root, output, probe, vendor, native, archive, revision, preservation):
    root = root.resolve(strict=True)
    require(not output.is_symlink() and not probe.is_symlink() and not native.is_symlink(), 'indirect input')
    output, probe, native = (p.resolve(strict=True) for p in (output, probe, native))
    require(probe == root / PROBE and os.access(probe, os.X_OK) and os.access(native, os.X_OK), 'wrong executable')
    require(re.fullmatch(r'[0-9a-f]{40}', revision) is not None, 'invalid revision')
    require(not output.is_relative_to(root) and not root.is_relative_to(output), 'gate must be outside source')
    pin = external(vendor, root)
    vendor = vendor.resolve(strict=True)
    rows = sources(root, vendor)
    trusted(root)
    result = qualify(root, output, probe, vendor, native)
    preservation = preservation.resolve(strict=True)
    require(not preservation.is_relative_to(root) and not archive.is_relative_to(preservation),
            'preservation must be external and separate from delivery')
    index = transport.digest(preservation / 'index.json')
    companion = preserved(root, preservation, probe, vendor, native, result, index)
    names = {name for name, _ in rows if name != 'vendor/zebra'} | set(EXTRA) | {OUTCOME_BIN}
    files = {'source/' + name: root / name for name in names}
    files['source/' + PROBE] = probe
    files[NATIVE] = native
    files.update({'gate/' + name: output / name for name in transport.archive_files(output)})
    files.update({'preservation/' + name: preservation / name for name in transport.archive_files(preservation)})
    inventory = {name: content(path) for name, path in sorted(files.items())}
    contract = load(root / 'requirements/current-contract.json')['digest']
    require(re.fullmatch(r'[0-9a-f]{64}', contract) is not None, 'invalid contract')
    manifest = {'schema': 'zpoon.v7-legacy-delivery.v2', 'revision': revision, 'preservation': companion,
                'sourceSha256': canonical_hash(rows), 'sourceInventory': rows,
                'contractDigest': contract, 'vendor': pin, 'qualification': result, 'files': inventory}
    digest = transport.pack(archive, files, MANIFEST, encoded(manifest))
    return {'schema': 'zpoon.v7-legacy-descriptor.v2', 'archive': content(archive), 'preservationSha256': index,
            'manifestSha256': digest, 'revision': revision, 'sourceSha256': manifest['sourceSha256'],
            'contractDigest': contract, 'vendor': pin}


def verify(archive, descriptor, vendor):
    require(descriptor['schema'] == 'zpoon.v7-legacy-descriptor.v2' and
            equal(content(archive), descriptor['archive']), 'wrong archive or descriptor')
    with tempfile.TemporaryDirectory() as temp:
        issued = Path(temp).resolve() / 'issued'
        transport.unpack(archive, issued, MANIFEST, descriptor['manifestSha256'])
        return verify_issued(issued, descriptor, vendor)


def verify_issued(issued, descriptor, vendor):
    require(transport.digest(issued / MANIFEST) == descriptor['manifestSha256'], 'wrong manifest')
    manifest = load(issued / MANIFEST)
    require(manifest['schema'] == 'zpoon.v7-legacy-delivery.v2' and
            re.fullmatch(r'[0-9a-f]{40}', manifest['revision']) is not None, 'wrong delivery')
    require(all(equal(manifest[k], descriptor[k]) for k in ('revision', 'sourceSha256', 'contractDigest', 'vendor')),
            'descriptor selection differs')
    require(transport.digest(issued / 'preservation/index.json') == descriptor['preservationSha256'],
            'wrong preservation selection')
    files = manifest['files']
    require(transport.archive_files(issued) == set(files) | {MANIFEST}, 'wrong archive inventory')
    for name, identity in files.items():
        require((name.startswith(('source/', 'gate/', 'preservation/')) or name == NATIVE) and
                equal(content(issued / transport.relative(name)), identity), 'changed member: ' + name)
    source, gate = issued / 'source', issued / 'gate'
    pin = external(vendor, source)
    require(equal(pin, descriptor['vendor']), 'wrong Zebra')
    rows = sources(source, vendor.resolve(strict=True))
    require(equal([list(row) for row in rows], manifest['sourceInventory']) and
            canonical_hash(rows) == manifest['sourceSha256'], 'source closure differs')
    names = {name for name, _ in rows if name != 'vendor/zebra'} | set(EXTRA) | {PROBE, OUTCOME_BIN}
    require({name[7:] for name in files if name.startswith('source/')} == names, 'wrong source inventory')
    require(equal(load(source / 'requirements/current-contract.json')['digest'], manifest['contractDigest']), 'wrong contract')
    trusted(source)
    result = qualify(source, gate, source / PROBE, vendor.resolve(strict=True), issued / NATIVE)
    require(equal(result, manifest['qualification']), 'qualification readback differs')
    companion = preserved(source, issued / 'preservation', source / PROBE, vendor, issued / NATIVE, result,
                          descriptor['preservationSha256'])
    require(equal(companion, manifest['preservation']), 'preservation readback differs')
    return {'revision': manifest['revision'], 'sourceSha256': manifest['sourceSha256'],
            'contractDigest': manifest['contractDigest'], 'vendor': pin, 'qualification': result,
            'preservation': companion, 'scope': 'detached evidence verification; archived executables not executed'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation', required=True)
    make = sub.add_parser('export')
    for flag in ('root', 'output', 'probe', 'native', 'vendor', 'archive', 'descriptor', 'preservation'):
        make.add_argument('--' + flag, type=Path, required=True)
    make.add_argument('--revision', required=True)
    check = sub.add_parser('verify')
    for flag in ('vendor', 'archive', 'descriptor'):
        check.add_argument('--' + flag, type=Path, required=True)
    check.add_argument('--descriptor-sha256', required=True)
    args = parser.parse_args()
    archive = args.archive.parent.resolve(strict=True) / args.archive.name
    if args.operation == 'export':
        require(not args.descriptor.exists(), 'descriptor already exists')
        descriptor = export(args.root, args.output, args.probe, args.vendor, args.native, archive, args.revision,
                            args.preservation)
        verify(archive, descriptor, args.vendor)
        with args.descriptor.open('xb') as stream:
            stream.write(encoded(descriptor))
        result = {'descriptorSha256': transport.digest(args.descriptor), **descriptor}
    else:
        require(transport.digest(args.descriptor) == args.descriptor_sha256, 'wrong descriptor pin')
        result = verify(archive, load(args.descriptor), args.vendor)
    sys.stdout.buffer.write(encoded(result))


if __name__ == '__main__':
    main()
