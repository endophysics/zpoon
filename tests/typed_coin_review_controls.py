#!/usr/bin/env python3
"""Challenge a real typed-coin delivery, including independently resealed evidence."""
import argparse
import copy
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import review_transport as transport
import typed_coin_review as review
from v7_digest_json import encoded as jsonl_encoded, loads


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
        original_manifest = review.load(original / review.MANIFEST)
        names = set(original_manifest['files'])
        nested = sorted(n for n in names if n.startswith('gate/mutations/') and n.count('/') >= 2)
        if not nested:
            raise AssertionError('real delivery has no mutation evidence')

        def reseal(label, mutation):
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
            rejected(label, lambda: review.verify(output, revised, vendor))

        def repair(directory, manifest, changed=(), removed=()):
            receipt_path = directory / 'gate/receipt.json'
            receipt = review.load(receipt_path)
            for name in changed:
                identity = review.content(directory / 'gate' / name)
                manifest['files']['gate/' + name] = identity
                entry, = [a for a in receipt['artifacts'] if a['path'] == name]
                entry.update(identity)
            receipt['artifacts'] = [a for a in receipt['artifacts'] if a['path'] not in removed]
            receipt_path.write_bytes(review.encoded(receipt))
            manifest['files']['gate/receipt.json'] = review.content(receipt_path)
            manifest['qualification']['receiptSha256'] = transport.digest(receipt_path)

        def omit_gate(name):
            def mutate(directory, manifest):
                (directory / 'gate' / name).unlink()
                del manifest['files']['gate/' + name]
                repair(directory, manifest, removed=(name,))
            return mutate

        def omit_source(name):
            def mutate(directory, manifest):
                (directory / 'source' / name).unlink()
                del manifest['files']['source/' + name]
            return mutate

        def alter_source(name):
            def mutate(directory, manifest):
                path = directory / 'source' / name
                path.write_bytes(path.read_bytes() + b'\nchanged\n')
                manifest['files']['source/' + name] = review.content(path)
            return mutate

        def replace_line(name, transform):
            def mutate(directory, manifest):
                path = directory / 'gate' / name
                lines = path.read_bytes().splitlines()
                rows = [loads(line) for line in lines]
                transform(rows)
                path.write_bytes(b''.join(jsonl_encoded(row) for row in rows))
                repair(directory, manifest, changed=(name,))
            return mutate

        def substituted_role(directory, manifest):
            base = 'gate/mutations/guard-null/module-artifacts/'
            module = 'Zcash.Experimental.NU8.Coins.InventoryExec'
            artifact = base + 'Zcash/Experimental/NU8/Coins/InventoryExec.olean.private'
            inventory = base + 'inventory.json'
            path = directory / artifact
            path.write_bytes(path.read_bytes() + b'foreign private body')
            roles = review.load(directory / inventory)
            roles['roles'][module]['.olean.private'] = transport.digest(path)
            (directory / inventory).write_bytes(review.encoded(roles))
            for name in (artifact, inventory):
                manifest['files'][name] = review.content(directory / name)

        def substitute(rows):
            if len(rows) < 2 or rows[0]['id'] == rows[1]['id']:
                raise AssertionError('case substitution needs distinct cases')
            rows[0] = copy.deepcopy(rows[1])

        def wrong_type(rows):
            # The request schema requires canonical string ordinals.
            rows[0]['transactions'][0]['ordinal'] = False

        def boolean_number(rows):
            def replace(value):
                if isinstance(value, dict):
                    for key, item in value.items():
                        if type(item) is int and item in (0, 1):
                            value[key] = bool(item)
                            return True
                        if replace(item):
                            return True
                elif isinstance(value, list):
                    for index, item in enumerate(value):
                        if type(item) is int and item in (0, 1):
                            value[index] = bool(item)
                            return True
                        if replace(item):
                            return True
                return False
            if not replace(rows):
                raise AssertionError('no integer response field for type control')

        reseal('substituted-role-and-manifest', substituted_role)
        reseal('omitted-mutant', omit_gate(nested[0][len('gate/'):]))
        for name in ('requests.jsonl', 'probe.stdout', 'expected.jsonl', 'audit.stdout', 'campaign.json', 'controls.json'):
            reseal('omitted-' + name, omit_gate(name))
        reseal('substituted-case', replace_line('requests.jsonl', substitute))

        def replace_origin(rows):
            alias = next(r for r in rows if r.get('id') == 'sprout-raw-7-spent-v7')
            earlier = next(r for r in rows if r.get('id') == 'sprout-raw-2-spent-v7')
            alias.update(earlier, id=alias['id'])

        def omit_retained(rows):
            rows.remove(next(r for r in rows if r.get('id') == 'sprout-raw-7-retained'))

        def change_policy(directory, manifest):
            path = directory / 'gate/policy.stdout'
            lines = path.read_text().splitlines()
            creator = next(i for i, line in enumerate(lines) if line.startswith('historical-raw-7-creator-load '))
            lines[creator] = lines[0]
            path.write_text('\n'.join(lines) + '\n')
            repair(directory, manifest, changed=('policy.stdout',))

        def promote_diagnostic(directory, manifest):
            path = directory / 'gate/receipt.json'
            receipt = review.load(path)
            row = next(r for r in receipt['cases'] if r['id'] == 'guard-null')
            row['outcome'] = 'forbidden-acceptance'
            path.write_bytes(review.encoded(receipt))
            repair(directory, manifest)

        reseal('substituted-origin', replace_line('probe.stdout', replace_origin))
        reseal('omitted-retained-alias', replace_line('probe.stdout', omit_retained))
        reseal('substituted-creator', change_policy)
        reseal('promoted-diagnostic', promote_diagnostic)
        reseal('omitted-raw-version-result', omit_gate('mutations/coupled-raw-version/results.json'))
        reseal('wrong-type', replace_line('requests.jsonl', wrong_type))
        reseal('boolean-number', replace_line('probe.stdout', boolean_number))
        def change_coin(rows):
            batch = next(r for r in rows if r.get('id') == 'mixed-kinds-gross')
            coin = next(c for c in batch['rows'][1]['spent'] if c['kind'] == 'pq')
            coin['commitment'] = bytes(b ^ 1 for b in bytes.fromhex(coin['commitment'])).hex()

        def change_message(rows):
            batch = next(r for r in rows if r.get('id') == 'shielded-site-transparent-input')
            sig = batch['rows'][1]['signing']['signatures'][0]
            sig['digest'] = bytes(b ^ 1 for b in bytes.fromhex(sig['digest'])).hex()

        def change_gross(rows):
            batch = next(r for r in rows if r.get('id') == 'digest-coupled')
            batch['rows'][1]['flows'][0] = ['0', '0']

        for label, change in (('changed-coin', change_coin), ('changed-message', change_message),
                              ('net-instead-of-gross', change_gross)):
            reseal(label, replace_line('probe.stdout', change))
        for name in review.PROTOCOL:
            token = name.rsplit('/', 1)[-1]
            reseal('omitted-' + token, omit_source(review.PREFIX + name))
            reseal('changed-' + token, alter_source(review.PREFIX + name))
        reseal('omitted-reader', omit_source('tools/typed_coin_qualification.py'))
        reseal('changed-probe', alter_source(review.PROBE))
        reseal('changed-contract', alter_source('requirements/current-contract.json'))
        bad = base / 'bad-vendor'
        bad.mkdir()
        rejected('wrong Zebra', lambda: review.verify(archive, selected, bad))
        for key in ('revision', 'sourceSha256', 'contractDigest', 'manifestSha256'):
            wrong = copy.deepcopy(selected)
            wrong[key] = '0' * (40 if key == 'revision' else 64)
            rejected('wrong-' + key, lambda: review.verify(archive, wrong, vendor))
        wrong = copy.deepcopy(selected)
        wrong['archive']['sha256'] = '0' * 64
        rejected('wrong-archive', lambda: review.verify(archive, wrong, vendor))
    return {'status': 'passed', 'controls': ['substituted-role-and-manifest', 'resealed-gate-omissions', 'resealed-mutant-omission',
            'same-count-case-substitution', 'typed-request', 'boolean-number', 'protocol-omission-and-substitution',
            'changed-coin', 'changed-message', 'net-instead-of-gross',
            'substituted-origin', 'omitted-retained-alias', 'substituted-creator',
            'promoted-diagnostic', 'omitted-raw-version-result',
            'omitted-reader', 'changed-probe', 'changed-contract', 'wrong-vendor',
            'wrong-revision', 'wrong-source', 'wrong-contract', 'wrong-manifest', 'wrong-archive']}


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
