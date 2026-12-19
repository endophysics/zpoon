#!/usr/bin/env python3
"""Issue or reconsume a sealed PQ capsule without executing anything it supplies."""
import argparse
from pathlib import Path
import tempfile

import review_transport as transport
from review_transport import archive_files, digest, require
from typed_coin_review import content
import v7_authorization_source as source
from v7_digest_json import encoded, equal, load
import v7_pq_qualification as pq

SCHEMA = 'zpoon.v7-pq.v1'
MANIFEST = 'pq-evidence.json'
DESCRIPTOR = 'delivery.json'
SOURCE = 'source.tar.gz'
EVIDENCE = 'evidence.tar.gz'


def export(args):
    root = pq.ROOT
    gate, native, upstream = (path.resolve(strict=True) for path in (args.gate, args.native, args.upstream))
    output = args.output.resolve()
    require(not output.exists() and not output.is_relative_to(root) and not output.is_relative_to(gate),
            'issue to a fresh external directory')
    selected = load(gate / 'inputs.json')
    receipt = pq.verify(root, gate, root / pq.PROBE, native, root / pq.VECTORS, upstream, args.contract)
    files = {'bin/probe': root / pq.PROBE, 'bin/vectors': root / pq.VECTORS, 'bin/bonsai-native': native}
    files.update({'gate/' + p: gate / p for p in archive_files(gate)})
    files.update({'upstream/' + p: upstream / p for p in pq.upstream_files(upstream)})
    identity = dict(schema=SCHEMA, revision=args.revision, sourceSha256=selected['sourceSha256'],
                    contractDigest=args.contract, receiptSha256=digest(gate / 'receipt.json'),
                    executions=receipt['executions'], families=receipt['families'])
    output.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as temp:
        staging = Path(temp) / 'capsule'
        staging.mkdir()
        original = source.export(root, staging / SOURCE, args.revision, selected['sourceSha256'])
        manifest = dict(identity, files={name: content(path) for name, path in files.items()})
        seal = transport.pack(staging / EVIDENCE, files, MANIFEST, encoded(manifest))
        descriptor = dict(identity, source=original, evidence=content(staging / EVIDENCE), manifestSha256=seal)
        (staging / DESCRIPTOR).write_bytes(encoded(descriptor))
        staging.rename(output)
    print(digest(output / DESCRIPTOR))


def verify(args):
    capsule = args.capsule.resolve(strict=True)
    require(archive_files(capsule) == {SOURCE, EVIDENCE, DESCRIPTOR} and
            digest(capsule / DESCRIPTOR) == args.expected_sha256, 'wrong delivery selection')
    descriptor = load(capsule / DESCRIPTOR)
    require(descriptor['schema'] == SCHEMA and equal(content(capsule / EVIDENCE), descriptor['evidence']),
            'wrong evidence archive')
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp).resolve()
        root = source.unpack(capsule / SOURCE, directory / 'checkout', descriptor)
        evidence = directory / 'evidence'
        transport.unpack(capsule / EVIDENCE, evidence, MANIFEST, descriptor['manifestSha256'])
        manifest = load(evidence / MANIFEST)
        identity = {k: v for k, v in descriptor.items() if k not in ('source', 'evidence', 'manifestSha256')}
        require(equal(identity, {k: v for k, v in manifest.items() if k != 'files'}), 'wrong issuing checkout')
        require(archive_files(evidence) == {MANIFEST, *manifest['files']}, 'wrong member inventory')
        for name, record in manifest['files'].items():
            require(name.startswith(('gate/', 'upstream/', 'bin/')) and
                    equal(content(evidence / transport.relative(name)), record), 'different member: ' + name)
        binaries, gate, upstream = evidence / 'bin', evidence / 'gate', evidence / 'upstream'
        require(archive_files(binaries) == {'probe', 'vectors', 'bonsai-native'} and
                archive_files(upstream) == set(pq.upstream_files(upstream)), 'different dependencies')
        require(digest(gate / 'receipt.json') == descriptor['receiptSha256'], 'different receipt')
        receipt = pq.verify(root, gate, binaries / 'probe', binaries / 'bonsai-native', binaries / 'vectors',
                            upstream, descriptor['contractDigest'])
        require(receipt['executions'] == descriptor['executions'] and
                equal(receipt['families'], descriptor['families']), 'different execution inventory')
    print(f"{descriptor['revision']}: {receipt['executions']} PQ observations verified")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation', required=True)
    issue = sub.add_parser('export')
    for key in ('gate', 'native', 'upstream', 'output'):
        issue.add_argument('--' + key, type=Path, required=True)
    issue.add_argument('--revision', required=True)
    issue.add_argument('--contract', required=True)
    issue.set_defaults(run=export)
    check = sub.add_parser('verify')
    check.add_argument('--capsule', type=Path, required=True)
    check.add_argument('--expected-sha256', required=True)
    check.set_defaults(run=verify)
    args = parser.parse_args()
    args.run(args)


if __name__ == '__main__':
    main()
