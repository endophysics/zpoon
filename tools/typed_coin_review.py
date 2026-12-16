#!/usr/bin/env python3
"""Export and independently reconsume a typed-coin qualification without executing its probe."""
import argparse
import json
import os
from pathlib import Path
import re
import sys
import tempfile

import review_transport as transport
from observations import canonical_hash, source_inventory
from source_identity import vendor_content
from v7_digest_json import equal, load

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'typed-coin-delivery.json'
PROBE = 'lean/.lake/build/bin/typed_coin_probe'
PREFIX = 'atlas/source/zcash-zips-source/'
LOCK = 'atlas/source/source.lock.json'
ZIP_MANIFEST = 'atlas/source/source-manifest.json'
PIN = 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'
PROTOCOL = {
    'zips/zip-0248.rst': (177402, '4d381fe5c007aa77771d289c2918c835ddf96bb07f5b3ecebfea21b8d1181cbf'),
    'zips/zip-0273.md': (61224, 'ed110d49d8d5f9a2a58610331d770c3a435a9ca077e7c3c090aa6731d1367582'),
    'protocol/protocol.tex': (1056378, 'a38687446ed5be85e54d82e8879fc8137e45546dfe96dea33b48290c76cac3a8'),
}
EXTRA = tuple(PREFIX + name for name in PROTOCOL) + (LOCK, ZIP_MANIFEST, 'lean/lake-manifest.json', 'examples/downstream/lake-manifest.json')
require = transport.require


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + '\n').encode()


def content(path):
    transport.regular(path)
    return {'bytes': path.stat().st_size, 'sha256': transport.digest(path)}


def external(vendor, source):
    vendor = vendor.resolve(strict=True)
    require(vendor.is_dir() and not vendor.is_relative_to(source.resolve()), 'Zebra must be external to source')
    pin = load(source / 'requirements/vendor-zebra.json')
    require(equal(pin, load(ROOT / 'requirements/vendor-zebra.json')) and
            vendor_content(vendor) == (pin['fileCount'], pin['contentSha256']),
            'unverified external Zebra contents')
    return pin


def sources(root, vendor):
    rows = source_inventory(root, vendor=vendor)
    require(len(dict(rows)) == len(rows), 'duplicate source inventory')
    for name in EXTRA:
        content(root / name)
    lock, manifest = load(root / LOCK), load(root / ZIP_MANIFEST)
    require(lock['commit'] == manifest['commit'] == PIN and lock['repository'] == manifest['repository'],
            'wrong protocol source pin')
    for name, (size, digest) in PROTOCOL.items():
        selected = [row for row in manifest['files'] if row['path'] == name]
        identity = {'bytes': size, 'sha256': digest}
        require(len(selected) == 1 and equal({k: selected[0][k] for k in identity}, identity) and
                equal(content(root / (PREFIX + name)), identity), 'wrong pinned protocol: ' + name)
    return rows


def trusted(source):
    # The verifier imports its own readers, never programs from the capsule.
    issued = source / 'tools'
    expected = {p.name: p for p in (ROOT / 'tools').glob('*.py')}
    actual = {p.name: p for p in issued.glob('*.py')}
    require(expected.keys() == actual.keys(), 'different reader module selection')
    for name, path in actual.items():
        require(equal(content(path), content(expected[name])), 'untrusted reader module: ' + name)


def qualify(root, output, probe, vendor):
    import typed_coin_qualification
    return typed_coin_qualification.verify(root, output, probe, vendor)


def export(root, output, probe, vendor, archive, revision):
    root = root.resolve(strict=True)
    require(not output.is_symlink() and not probe.is_symlink(), 'indirect gate or probe')
    output, probe = output.resolve(strict=True), probe.resolve(strict=True)
    require(probe == root / PROBE, 'expected the selected Lake probe')
    require(re.fullmatch(r'[0-9a-f]{40}', revision) is not None, 'invalid reviewed revision')
    require(not output.is_relative_to(root) and not root.is_relative_to(output), 'gate must be outside source')
    require(os.access(probe, os.X_OK), 'selected probe is not executable')
    content(probe)
    pin = external(vendor, root)
    vendor = vendor.resolve(strict=True)
    rows = sources(root, vendor)
    trusted(root)
    result = qualify(root, output, probe, vendor)
    require(isinstance(result, dict), 'malformed qualification result')
    source_names = {name for name, _ in rows if name != 'vendor/zebra'} | set(EXTRA)
    files = {'source/' + name: root / name for name in source_names}
    files['source/' + PROBE] = probe
    files.update({'gate/' + name: output / name for name in transport.archive_files(output)})
    require(any(name.startswith('gate/') for name in files), 'empty gate')
    inventory = {name: content(path) for name, path in sorted(files.items())}
    contract = load(root / 'requirements/current-contract.json')['digest']
    require(isinstance(contract, str) and re.fullmatch(r'[0-9a-f]{64}', contract) is not None, 'invalid contract digest')
    manifest = {'schema': 'zpoon.typed-coin-delivery.v1', 'revision': revision,
                'sourceSha256': canonical_hash(rows), 'sourceInventory': rows,
                'contractDigest': contract, 'vendor': pin, 'qualification': result,
                'files': inventory}
    manifest_hash = transport.pack(archive, files, MANIFEST, encoded(manifest))
    return {'schema': 'zpoon.typed-coin-descriptor.v1', 'archive': content(archive),
            'manifestSha256': manifest_hash, 'revision': revision,
            'sourceSha256': manifest['sourceSha256'], 'contractDigest': contract, 'vendor': pin}


def verify(archive, descriptor, vendor):
    require(descriptor['schema'] == 'zpoon.typed-coin-descriptor.v1' and
            equal(content(archive), descriptor['archive']), 'wrong archive or descriptor')
    with tempfile.TemporaryDirectory() as temp:
        issued = Path(temp).resolve() / 'issued'
        transport.unpack(archive, issued, MANIFEST, descriptor['manifestSha256'])
        manifest = load(issued / MANIFEST)
        require(manifest['schema'] == 'zpoon.typed-coin-delivery.v1' and
                re.fullmatch(r'[0-9a-f]{40}', manifest['revision']) is not None,
                'wrong delivery schema or revision')
        require(all(equal(manifest[k], descriptor[k]) for k in ('revision', 'sourceSha256', 'contractDigest', 'vendor')),
                'descriptor selection differs')
        files = manifest['files']
        require(transport.archive_files(issued) == set(files) | {MANIFEST}, 'missing or unexpected archive member')
        for name, expected in files.items():
            require(name.startswith(('source/', 'gate/')) and equal(content(issued / transport.relative(name)), expected),
                    'changed archive member: ' + name)
        source, gate = issued / 'source', issued / 'gate'
        pin = external(vendor, source)
        require(equal(pin, descriptor['vendor']), 'wrong external Zebra')
        rows = sources(source, vendor.resolve(strict=True))
        require(equal([list(row) for row in rows], manifest['sourceInventory']) and
                canonical_hash(rows) == manifest['sourceSha256'], 'source closure differs')
        names = {name for name, _ in rows if name != 'vendor/zebra'} | set(EXTRA) | {PROBE}
        require({name[7:] for name in files if name.startswith('source/')} == names,
                'missing or unexpected source member')
        require(equal(load(source / 'requirements/current-contract.json')['digest'], manifest['contractDigest']),
                'wrong contract digest')
        trusted(source)
        result = qualify(source, gate, source / PROBE, vendor.resolve(strict=True))
        require(equal(result, manifest['qualification']), 'qualification readback differs')
        return {'revision': manifest['revision'], 'sourceSha256': manifest['sourceSha256'],
                'contractDigest': manifest['contractDigest'], 'vendor': pin, 'qualification': result,
                'scope': 'detached evidence verification; archived probe not executed'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation', required=True)
    make = sub.add_parser('export')
    for flag in ('root', 'output', 'probe', 'vendor', 'archive', 'descriptor'):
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
        descriptor = export(args.root, args.output, args.probe, args.vendor, archive, args.revision)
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
