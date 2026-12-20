#!/usr/bin/env python3
"""Export and reconsume experimental shielded-state evidence without executing binaries."""
import argparse
import json
import os
from pathlib import Path
import re
import sys
import tempfile

import integrity
import review_transport as transport
from observations import canonical_hash, source_inventory
from source_identity import vendor_content
from v7_digest_json import equal, load

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'v7-state-delivery.json'
EXECUTABLES = ('lean/.lake/build/bin/v7_state_probe',
               'crates/offline-native/target/release/historical-canopy-reference',
               'crates/shielded-native/target/release/shielded-native')
VECTOR = 'zebra-test/src/vectors/block-test-1-842-421.txt'
PREFIX = 'atlas/source/zcash-zips-source/'
LOCK = 'atlas/source/source.lock.json'
ZIP_MANIFEST = 'atlas/source/source-manifest.json'
PIN = 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'
PROTOCOL = {
    'zips/zip-0209.rst': (4848, '18447c7ee47f3c6f3283bbddde633ba639b7a5735eddcad85517015cc33e74e1'),
    'zips/zip-0219.md': (17286, 'a994b2331342d131f552a9de3989b1c36a6edc8062f6c8b8b45ab5769492448d'),
    'zips/zip-0224.rst': (16975, '179c31d846b697f3c75471533576794f27610333244dd760435447313f945632'),
    'zips/zip-0225.rst': (31850, '5e026434c445b0bb0a031d3271d7b8c0e4405f8107b03c16be583497b0eb333d'),
    'zips/zip-0229.md': (36035, '379a59a6af250fd5e8a7544f925a14dfaa8a6d95cffb9e5ad254182e1ff0c37a'),
    'zips/zip-0244.rst': (37575, '0bb48ee767bd475c83f4203d8c54f6aff87d55eafedb7350e1d3e221beb94266'),
    'zips/zip-0248.rst': (177402, '4d381fe5c007aa77771d289c2918c835ddf96bb07f5b3ecebfea21b8d1181cbf'),
    'zips/zip-0258.md': (12713, '237683ea48fc1e8bae7632d0bc2dcbc0a0538176333ff9753f6df3ea5bd9701f'),
    'zips/zip-0280.md': (6321, '34d8406e65845979a2ceb5a0562f49b109e227a8a9b326ed9e9d1381d4a92db5'),
    'zips/zip-2006.md': (18496, '2ed02ab1224feb19d0a817c28181cde53514706639886cceccbd5d0aa055bbf6'),
    'protocol/protocol.tex': (1056378, 'a38687446ed5be85e54d82e8879fc8137e45546dfe96dea33b48290c76cac3a8'),
}
EXTRA = tuple(PREFIX + name for name in PROTOCOL) + (LOCK, ZIP_MANIFEST, 'lean/lake-manifest.json')
MAX_ARCHIVE = 200_000_000
require = transport.require


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + '\n').encode()


def content(path):
    transport.regular(path)
    return {'bytes': path.stat().st_size, 'sha256': transport.digest(path)}


def portable(path):
    with path.open('rb') as stream:
        magic = stream.read(4)
    require(not (magic.startswith((b'\x7fELF', b'MZ')) or
                 magic in (b'\xfe\xed\xfa\xce', b'\xce\xfa\xed\xfe',
                           b'\xfe\xed\xfa\xcf', b'\xcf\xfa\xed\xfe',
                           b'\xca\xfe\xba\xbe', b'\xbe\xba\xfe\xca',
                           b'\xca\xfe\xba\xbf', b'\xbf\xba\xfe\xca')),
            'native binary in capsule: ' + str(path))


def external(vendor, source):
    vendor = vendor.resolve(strict=True)
    require(vendor.is_dir() and not vendor.is_relative_to(source.resolve()), 'Zebra must be external to source')
    pin = load(source / 'requirements/vendor-zebra.json')
    require(equal(pin, load(ROOT / 'requirements/vendor-zebra.json')) and
            vendor_content(vendor) == (pin['fileCount'], pin['contentSha256']), 'unverified external Zebra contents')
    return pin


def sources(root, vendor):
    rows = source_inventory(root, vendor=vendor)
    require(len(dict(rows)) == len(rows), 'duplicate source inventory')
    require(dict(rows)['vendor/zebra'] == load(root / 'requirements/vendor-zebra.json')['contentSha256'],
            'wrong Zebra source closure')
    require('examples/downstream/V7State.lean' in dict(rows), 'missing downstream state consumer')
    for name in EXTRA:
        content(root / name)
    lock, manifest = load(root / LOCK), load(root / ZIP_MANIFEST)
    require(lock['commit'] == manifest['commit'] == PIN and lock['repository'] == manifest['repository'], 'wrong protocol source pin')
    for name, (size, digest) in PROTOCOL.items():
        selected = [row for row in manifest['files'] if row['path'] == name]
        identity = {'bytes': size, 'sha256': digest}
        require(len(selected) == 1 and equal({k: selected[0][k] for k in identity}, identity) and
                equal(content(root / (PREFIX + name)), identity), 'wrong pinned protocol: ' + name)
    return rows


def trusted(source):
    # Never import Python from the delivered tree.
    issued = source / 'tools'
    expected = {p.name: p for p in (ROOT / 'tools').glob('*.py')}
    actual = {p.name: p for p in issued.glob('*.py')}
    require(expected.keys() == actual.keys(), 'different reader module selection')
    for name, path in actual.items():
        require(equal(content(path), content(expected[name])), 'untrusted reader module: ' + name)


def qualify(root, output, contract, vendor):
    import v7_state_qualification
    return v7_state_qualification.verify(root, output, contract, vendor)


def export(root, output, vendor, archive, revision):
    root = root.resolve(strict=True)
    require(not output.is_symlink(), 'indirect gate')
    output = output.resolve(strict=True)
    require(not output.is_relative_to(root) and not root.is_relative_to(output), 'gate must be outside source')
    require(re.fullmatch(r'[0-9a-f]{40}', revision) is not None, 'invalid reviewed revision')
    vendor = vendor.resolve(strict=True)
    pin = external(vendor, root)
    require(equal(content(root / 'vendor/zebra' / VECTOR), content(vendor / VECTOR)),
            'source Zebra fixture differs from external Zebra')
    rows = sources(root, vendor)
    trusted(root)
    contract = integrity.read_contract(root / 'requirements/current-contract.json')['digest']
    require(re.fullmatch(r'[0-9a-f]{64}', contract) is not None, 'invalid contract digest')
    binaries = {}
    for name in EXECUTABLES:
        path = root / name
        require(os.access(path, os.X_OK), 'selected binary is not executable: ' + name)
        binaries[name] = content(path)
    result = qualify(root, output, contract, vendor)
    require(isinstance(result, dict) and equal(result.get('executables'), binaries), 'gate executable identities differ')
    source_names = {name for name, _ in rows if name != 'vendor/zebra'} | set(EXTRA)
    files = {'source/' + name: root / name for name in source_names}
    files['source/vendor/zebra/' + VECTOR] = vendor / VECTOR
    files.update({'gate/' + name: output / name for name in transport.archive_files(output)})
    require('gate/receipt.json' in files, 'missing gate receipt')
    for path in files.values():
        portable(path)
    inventory = {name: content(path) for name, path in sorted(files.items())}
    manifest = {'schema': 'zpoon.v7-state-delivery.v1', 'revision': revision,
                'sourceSha256': canonical_hash(rows), 'sourceInventory': rows,
                'contractDigest': contract, 'vendor': pin, 'executables': binaries,
                'qualification': result, 'files': inventory}
    manifest_hash = transport.pack(archive, files, MANIFEST, encoded(manifest))
    require(archive.stat().st_size < MAX_ARCHIVE, 'archive exceeds 200 MB')
    require(equal(rows, sources(root, vendor)) and all(equal(content(root / n), v) for n, v in binaries.items()) and
            all(equal(content(files[n]), v) for n, v in inventory.items()), 'inputs changed while exporting')
    return {'schema': 'zpoon.v7-state-descriptor.v1', 'archive': content(archive),
            'manifestSha256': manifest_hash, 'revision': revision,
            'sourceSha256': manifest['sourceSha256'], 'contractDigest': contract,
            'vendor': pin, 'executables': binaries}


def verify(archive, descriptor, vendor):
    require(descriptor['schema'] == 'zpoon.v7-state-descriptor.v1' and
            equal(content(archive), descriptor['archive']) and archive.stat().st_size < MAX_ARCHIVE,
            'wrong archive or descriptor')
    with tempfile.TemporaryDirectory() as temp:
        issued = Path(temp).resolve() / 'issued'
        transport.unpack(archive, issued, MANIFEST, descriptor['manifestSha256'])
        manifest = load(issued / MANIFEST)
        require(manifest['schema'] == 'zpoon.v7-state-delivery.v1' and
                re.fullmatch(r'[0-9a-f]{40}', manifest['revision']) is not None, 'wrong delivery schema or revision')
        require(all(equal(manifest[k], descriptor[k]) for k in
                    ('revision', 'sourceSha256', 'contractDigest', 'vendor', 'executables')), 'descriptor selection differs')
        require(set(manifest['executables']) == set(EXECUTABLES), 'wrong external executable inventory')
        files = manifest['files']
        require(transport.archive_files(issued) == set(files) | {MANIFEST}, 'missing or unexpected archive member')
        for name, expected in files.items():
            path = issued / transport.relative(name)
            require(name.startswith(('source/', 'gate/')) and equal(content(path), expected),
                    'changed archive member: ' + name)
            portable(path)
        source, gate = issued / 'source', issued / 'gate'
        vendor = vendor.resolve(strict=True)
        pin = external(vendor, source)
        require(equal(pin, descriptor['vendor']) and equal(content(source / 'vendor/zebra' / VECTOR), content(vendor / VECTOR)),
                'wrong external Zebra or vector')
        rows = sources(source, vendor)
        require(equal([list(row) for row in rows], manifest['sourceInventory']) and
                canonical_hash(rows) == manifest['sourceSha256'], 'source closure differs')
        names = {name for name, _ in rows if name != 'vendor/zebra'} | set(EXTRA) | {'vendor/zebra/' + VECTOR}
        require({name[7:] for name in files if name.startswith('source/')} == names, 'missing or unexpected source member')
        require(integrity.read_contract(source / 'requirements/current-contract.json')['digest'] == manifest['contractDigest'], 'wrong contract digest')
        trusted(source)
        result = qualify(source, gate, manifest['contractDigest'], vendor)
        require(equal(result, manifest['qualification']) and equal(result.get('executables'), manifest['executables']),
                'qualification readback differs')
        return {'revision': manifest['revision'], 'sourceSha256': manifest['sourceSha256'],
                'contractDigest': manifest['contractDigest'], 'vendor': pin,
                'executables': manifest['executables'], 'qualification': result,
                'scope': 'detached experimental shielded-state candidate evidence; binaries not executed; no NU8 acceptance or state publication claim'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation', required=True)
    make = sub.add_parser('export')
    for flag in ('root', 'output', 'vendor', 'archive', 'descriptor'):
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
        descriptor = export(args.root, args.output, args.vendor, archive, args.revision)
        verify(archive, descriptor, args.vendor)
        with args.descriptor.open('xb') as stream:
            stream.write(encoded(descriptor))
        result = {'descriptorSha256': transport.digest(args.descriptor), **descriptor}
    else:
        require(re.fullmatch(r'[0-9a-f]{64}', args.descriptor_sha256) is not None and
                transport.digest(args.descriptor) == args.descriptor_sha256, 'wrong descriptor pin')
        result = verify(archive, load(args.descriptor), args.vendor)
    sys.stdout.buffer.write(encoded(result))


if __name__ == '__main__':
    main()
