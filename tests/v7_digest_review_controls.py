#!/usr/bin/env python3
"""Attack a real V7 digest delivery, including independently resealed omissions."""
import argparse
import copy
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import review_transport as transport
import v7_digest_review as review


def rejected(label, action, reason=None):
    try:
        action()
    except (ValueError, KeyError, OSError, TypeError, AssertionError) as exc:
        if reason is not None and (not isinstance(exc, ValueError) or reason not in str(exc)):
            raise AssertionError(f'{label}: wrong rejection: {exc}') from exc
        return
    raise AssertionError(label + ' was accepted')


def controls(archive, descriptor, descriptor_pin, vendor):
    if transport.digest(descriptor) != descriptor_pin:
        raise ValueError('wrong independent descriptor pin')
    selected = transport.load(descriptor)
    review.verify(archive, selected, vendor)
    with tempfile.TemporaryDirectory() as temp:
        base = Path(temp).resolve()
        original = base / 'original'
        transport.unpack(archive, original, review.MANIFEST, selected['manifestSha256'])
        original_manifest = transport.load(original / review.MANIFEST)
        names = set(original_manifest['files'])
        gate = sorted(n for n in names if n.startswith('gate/'))
        nested = [n for n in gate if 'mutat' in n.lower() and n.count('/') >= 2]
        if not nested:
            raise AssertionError('real delivery has no nested mutation evidence')

        def reseal(label, mutation, reason=None):
            directory = base / label
            shutil.copytree(original, directory)
            manifest = copy.deepcopy(original_manifest)
            mutation(directory, manifest)
            files = {name: directory / name for name in manifest['files']}
            output = base / (label + '.tar.gz')
            pin = transport.pack(output, files, review.MANIFEST, review.encoded(manifest))
            revised = copy.deepcopy(selected)
            revised['archive'] = review.content(output)
            revised['manifestSha256'] = pin
            rejected(label, lambda: review.verify(output, revised, vendor), reason)

        def omit(name):
            def mutate(directory, manifest):
                (directory / name).unlink()
                del manifest['files'][name]
            return mutate

        def alter(name):
            def mutate(directory, manifest):
                path = directory / name
                path.write_bytes(path.read_bytes() + b'\nchanged\n')
                manifest['files'][name] = review.content(path)
            return mutate

        def false_index(directory, manifest):
            name = 'mutations/metadata/results.json'
            path = directory / 'gate' / name
            rows = review.load(path)
            index = rows[0]['signatures'][0]['index']
            assert type(index) is int and index == 0
            rows[0]['signatures'][0]['index'] = False
            path.write_bytes(review.encoded(rows))
            identity = review.content(path)
            manifest['files']['gate/' + name] = identity
            receipt_path = directory / 'gate/receipt.json'
            receipt = review.load(receipt_path)
            entry, = [a for a in receipt['artifacts'] if a['path'] == name]
            entry.update(identity)
            receipt_path.write_bytes(review.encoded(receipt))
            manifest['files']['gate/receipt.json'] = review.content(receipt_path)
            manifest['qualification']['receiptSha256'] = transport.digest(receipt_path)

        reseal('boolean-index', false_index, 'metadata: unrelated response field changed')
        reseal('omitted-mutation', omit(nested[0]))
        reseal('omitted-source', omit('source/lean/lake-manifest.json'))
        reseal('changed-source', alter('source/' + review.ZIP))
        reseal('changed-probe', alter('source/' + review.PROBE))
        reseal('changed-contract', alter('source/requirements/current-contract.json'))
        # Removing a trusted checker and resealing the manifest cannot redefine the reader.
        reseal('omitted-reader', omit('source/tools/v7_digest_qualification.py'))
        bad = base / 'bad-vendor'
        bad.mkdir()
        rejected('wrong Zebra', lambda: review.verify(archive, selected, bad))
        wrong = copy.deepcopy(selected)
        wrong['revision'] = '0' * 40
        rejected('wrong revision', lambda: review.verify(archive, wrong, vendor))
        wrong = copy.deepcopy(selected)
        wrong['sourceSha256'] = '0' * 64
        rejected('wrong source', lambda: review.verify(archive, wrong, vendor))
        wrong = copy.deepcopy(selected)
        wrong['contractDigest'] = '0' * 64
        rejected('wrong contract', lambda: review.verify(archive, wrong, vendor))
        wrong = copy.deepcopy(selected)
        wrong['archive']['sha256'] = '0' * 64
        rejected('wrong archive', lambda: review.verify(archive, wrong, vendor))
    return {'status': 'passed', 'controls': ['boolean-index', 'omitted-mutation', 'omitted-source', 'changed-source',
            'changed-probe', 'changed-contract', 'omitted-reader', 'wrong-zebra', 'wrong-revision',
            'wrong-source', 'wrong-contract', 'wrong-archive']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('archive', 'descriptor', 'vendor'):
        parser.add_argument('--' + flag, type=Path, required=True)
    parser.add_argument('--descriptor-sha256', required=True)
    args = parser.parse_args()
    print(json.dumps(controls(args.archive.resolve(strict=True), args.descriptor.resolve(strict=True),
                              args.descriptor_sha256, args.vendor.resolve(strict=True)), sort_keys=True))


if __name__ == '__main__':
    main()
