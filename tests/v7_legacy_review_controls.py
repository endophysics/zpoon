#!/usr/bin/env python3
"""Challenge a real legacy evidence delivery after independently resealing it."""
import argparse
import copy
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import review_transport as transport
import v7_legacy_review as review
from v7_digest_json import encoded, loads


def rejected(label, action):
    try:
        action()
    except (ValueError, KeyError, OSError, TypeError, AssertionError, IndexError):
        return
    raise AssertionError(label + ' was accepted')


def controls(archive, descriptor, descriptor_pin, vendor):
    if transport.digest(descriptor) != descriptor_pin:
        raise ValueError('wrong independent descriptor pin')
    selected = review.load(descriptor)
    review.verify(archive, selected, vendor)
    with tempfile.TemporaryDirectory() as temp:
        base = Path(temp).resolve()
        original = base / 'original'
        transport.unpack(archive, original, review.MANIFEST, selected['manifestSha256'])
        initial = review.load(original / review.MANIFEST)
        relocated = base / 'relocated.tar.gz'
        shutil.copyfile(archive, relocated)
        review.verify(relocated, selected, vendor)
        nested = sorted(n for n in initial['files'] if n.startswith('gate/mutations/'))
        if not nested:
            raise AssertionError('missing mutation evidence')

        def reseal(label, mutation):
            directory = base / label
            shutil.copytree(original, directory)
            manifest = copy.deepcopy(initial)
            mutation(directory, manifest)
            # Re-seal the extracted manifest. Relocation above exercises the
            # real archive reader; negative controls exercise its same consumer.
            (directory / review.MANIFEST).write_bytes(review.encoded(manifest))
            revised = dict(selected, manifestSha256=transport.digest(directory / review.MANIFEST))
            rejected(label, lambda: review.verify_issued(directory, revised, vendor))
            shutil.rmtree(directory)

        def repair(directory, manifest, changed=(), removed=()):
            path = directory / 'gate/receipt.json'
            receipt = review.load(path)
            for name in changed:
                identity = review.content(directory / 'gate' / name)
                manifest['files']['gate/' + name] = identity
                entry, = [a for a in receipt['artifacts'] if a['path'] == name]
                entry.update(identity)
            receipt['artifacts'] = [a for a in receipt['artifacts'] if a['path'] not in removed]
            path.write_bytes(review.encoded(receipt))
            manifest['files']['gate/receipt.json'] = review.content(path)
            manifest['qualification']['receiptSha256'] = transport.digest(path)

        def omit(name):
            def mutate(directory, manifest):
                (directory / name).unlink()
                del manifest['files'][name]
                if name.startswith('gate/'):
                    repair(directory, manifest, removed=(name[5:],))
            return mutate

        def alter(name):
            def mutate(directory, manifest):
                path = directory / name
                path.write_bytes(path.read_bytes() + b'changed')
                manifest['files'][name] = review.content(path)
            return mutate

        def transform(name, change):
            def mutate(directory, manifest):
                path = directory / 'gate' / name
                rows = [loads(line) for line in path.read_bytes().splitlines()]
                change(rows)
                path.write_bytes(b''.join(map(encoded, rows)))
                repair(directory, manifest, changed=(name,))
            return mutate

        def substitute(rows):
            rows[0] = copy.deepcopy(rows[1])

        def duplicate(rows):
            rows.insert(1, copy.deepcopy(rows[0]))

        def retag(rows):
            ident = rows[0]['id']
            rows[0] = dict(rows[1], id=ident)

        for name in ('requests.jsonl', 'expected.jsonl', 'probe.stdout', 'proofs/audit.stdout', 'controls.json',
                     'campaign.json', 'primitive-requests.jsonl', 'primitive-replies.jsonl', 'outcomes.stdout',
                     'provider/report.json', 'proofs/environment.json',
                     'proofs/modules/Zcash/Experimental/NU8/Authorization/LegacyProofs.ir.sig'):
            reseal('omit-' + name.replace('/', '-'), omit('gate/' + name))
        reseal('omit-preservation', omit('preservation/index.json'))
        reseal('omit-cutoff', omit('preservation/cutoff/old.stdout'))
        reseal('omit-mutation', omit(nested[0]))
        reseal('substitute-request', transform('requests.jsonl', substitute))
        reseal('duplicate-response', transform('probe.stdout', duplicate))
        reseal('retag-response', transform('probe.stdout', retag))
        reseal('duplicate-primitive', transform('primitive-replies.jsonl', duplicate))
        for name in ('source/' + review.PROBE, 'source/' + review.OUTCOME_BIN, review.NATIVE,
                     'source/tools/v7_legacy_qualification.py',
                     'source/requirements/current-contract.json'):
            reseal('changed-' + name.replace('/', '-'), alter(name))
        for name in review.PROTOCOL:
            reseal('omitted-protocol-' + name.rsplit('/', 1)[-1], omit('source/' + review.PREFIX + name))
        bad = base / 'bad-vendor'
        bad.mkdir()
        rejected('wrong Zebra', lambda: review.verify(archive, selected, bad))
        for key in ('revision', 'sourceSha256', 'contractDigest', 'manifestSha256', 'preservationSha256'):
            wrong = copy.deepcopy(selected)
            wrong[key] = '0' * (40 if key == 'revision' else 64)
            rejected('wrong-' + key, lambda: review.verify(archive, wrong, vendor))
        wrong = copy.deepcopy(selected)
        wrong['archive']['sha256'] = '0' * 64
        rejected('wrong-archive', lambda: review.verify(archive, wrong, vendor))
    return {'status': 'passed', 'controls': ['relocation', 'omissions', 'same-count-substitution', 'duplicate',
            'primitive-duplicate', 'stale-probe', 'stale-native', 'untrusted-reader', 'changed-contract',
            'protocol-omissions', 'wrong-vendor', 'independent-descriptor-selection',
            'proof-companion', 'proof-environment', 'provider-evidence', 'outcome-evidence', 'preservation-evidence']}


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
