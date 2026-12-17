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

        def repair(directory, manifest, receipt, name=None):
            if name is not None:
                identity = review.content(directory / 'gate' / name)
                manifest['files']['gate/' + name] = identity
                entry, = [a for a in receipt['artifacts'] if a['path'] == name]
                entry.update(identity)
            receipt_path = directory / 'gate/receipt.json'
            receipt_path.write_bytes(review.encoded(receipt))
            manifest['files']['gate/receipt.json'] = review.content(receipt_path)
            manifest['qualification']['receiptSha256'] = transport.digest(receipt_path)

        def substituted_role(directory, manifest):
            base = 'gate/mutations/metadata/module-artifacts/'
            module = 'Zcash.Transaction.Digest.V7.Build'
            artifact = base + 'Zcash/Transaction/Digest/V7/Build.ir'
            inventory = base + 'inventory.json'
            path = directory / artifact
            path.write_bytes(path.read_bytes() + b'foreign runtime')
            roles = review.load(directory / inventory)
            roles['roles'][module]['.ir'] = transport.digest(path)
            (directory / inventory).write_bytes(review.encoded(roles))
            for name in (artifact, inventory):
                manifest['files'][name] = review.content(directory / name)

        def false_index(directory, manifest):
            name = 'mutations/metadata/results.json'
            path = directory / 'gate' / name
            rows = review.load(path)
            index = rows[0]['signatures'][0]['index']
            assert type(index) is int and index == 0
            rows[0]['signatures'][0]['index'] = False
            path.write_bytes(review.encoded(rows))
            repair(directory, manifest, review.load(directory / 'gate/receipt.json'), name)

        def false_credit(directory, manifest):
            receipt = review.load(directory / 'gate/receipt.json')
            cases = {row['id']: row for row in receipt['cases']}
            cases['legacy-context-65535-width']['challenge'] = cases['fault-width']['challenge']
            repair(directory, manifest, receipt)

        def wrong_phase(directory, manifest):
            receipt = review.load(directory / 'gate/receipt.json')
            path = directory / 'gate/probe.stdout'
            lines = path.read_bytes().splitlines(keepends=True)
            index, = [i for i, line in enumerate(lines) if json.loads(line)['id'] == 'pq-width-budget']
            result = json.loads(lines[index])
            assert result['error'] == 'coins'
            result['error'] = 'budget'
            lines[index] = (json.dumps(result, sort_keys=True, separators=(',', ':')) + '\n').encode()
            path.write_bytes(b''.join(lines))
            case, = [c for c in receipt['cases'] if c['id'] == result['id']]
            case['outcome'] = result['error']
            repair(directory, manifest, receipt, 'probe.stdout')

        reseal('substituted-role-and-manifest', substituted_role, 'digest receipt differs')
        reseal('boolean-index', false_index, 'metadata: unrelated response field changed')
        reseal('fictitious-rejection', false_credit, 'digest receipt differs')
        reseal('coin-error-order', wrong_phase, 'pq-width-budget: different digest observation')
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
    return {'status': 'passed', 'controls': ['substituted-role-and-manifest', 'boolean-index', 'fictitious-rejection', 'coin-error-order',
                                             'omitted-mutation', 'omitted-source', 'changed-source',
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
