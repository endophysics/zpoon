#!/usr/bin/env python3
"""Challenge detached shielded-state evidence, including resealed modifications."""
import argparse
import copy
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import review_transport as transport
import v7_state_review as review
from v7_digest_json import encoded


def rejected(label, stage, action):
    """Require the selected check to reject, not an unrelated earlier exception."""
    try:
        action()
    except ValueError as error:
        if stage not in str(error):
            raise AssertionError(f'{label}: expected {stage!r}, got {error!s}') from error
        return {'control': label, 'stage': stage, 'outcome': 'rejected'}
    raise AssertionError(label + ' was accepted')


def challenge_jsonl(path, check, stage, receipt_path=None, baseline=True):
    """Run result-inventory attacks against a relocated gate's fast comparison.

    check() must consume the mutated file, and perform the same independent
    result comparison as qualification. It should not rerun proof/native work.
    The exact original bytes are restored even when a check fails.
    """
    original = path.read_bytes()
    lines = original.splitlines(keepends=True)
    if len(lines) < 2 or not all(line.endswith(b'\n') for line in lines):
        raise ValueError('result control requires at least two JSONL records')
    # Strictly parse every row using the same JSON parser as the reader.
    from v7_digest_json import loads
    rows = [loads(line) for line in lines]
    altered = copy.deepcopy(rows[0])
    if type(altered) is not dict or 'id' not in altered:
        raise ValueError('result control requires object records with ids')
    if type(altered.get('retained')) is not dict or type(altered['retained'].get('height')) is not int:
        raise ValueError('result control requires retained height')
    altered['retained']['height'] += 1
    foreign = copy.deepcopy(rows[0])
    foreign['id'] = 'detached-tampered-result'
    def frame(value):
        return (json.dumps(value, separators=(',', ':'), ensure_ascii=True, allow_nan=False) + '\n').encode()
    mutations = {
        'missing-result': lines[1:],
        'duplicate-result': [lines[0], lines[0], *lines[2:]],
        'surplus-result': [*lines, frame(foreign)],
        'altered-result': [frame(altered), *lines[1:]],
    }
    outcomes = []
    receipt_original = receipt_path.read_bytes() if receipt_path is not None else None
    try:
        if baseline:
            check()
        for name, changed in mutations.items():
            path.write_bytes(b''.join(changed))
            if receipt_path is not None:
                receipt = review.load(receipt_path)
                receipt['artifacts'][path.relative_to(receipt_path.parent).as_posix()] = review.content(path)
                receipt_path.write_bytes(review.encoded(receipt))
            expected = stage[name] if isinstance(stage, dict) else stage
            outcomes.append(rejected(name, expected, check))
    finally:
        path.write_bytes(original)
        if receipt_path is not None:
            receipt_path.write_bytes(receipt_original)
    return outcomes


def challenge_families(receipt_path, check, stage, baseline=True):
    """Challenge family omission using a relocated receipt's actual consumer."""
    original = receipt_path.read_bytes()
    receipt = review.load(receipt_path)
    families = receipt['families']
    if type(families) is not dict or not families:
        raise ValueError('missing receipt families')
    outcomes = []
    try:
        if baseline:
            check()
        for family in sorted(families):
            changed = copy.deepcopy(receipt)
            del changed['families'][family]
            if 'cases' in changed:
                changed['cases'] = [case for case in changed['cases'] if case['family'] != family]
                if 'executions' in changed:
                    changed['executions'] = len(changed['cases'])
            receipt_path.write_bytes(review.encoded(changed))
            outcomes.append(rejected('omitted-family:' + family, stage, check))
    finally:
        receipt_path.write_bytes(original)
    return outcomes


def challenge_gate(root, gate, contract, vendor, result_stage='state results differ',
                   receipt_stage='state receipt differs', identity_stage='state identity differs'):
    """Use the actual detached gate reader; never run native or proof campaigns.

    Stage strings identify the expected ValueError for each class. Qualification
    should reject results before expensive later audits. Call this on a writable
    relocated copy; every modified file is restored even on failure.
    """
    gate = Path(gate).resolve(strict=True)
    receipt_path = gate / 'receipt.json'
    check = lambda: review.qualify(Path(root), gate, contract, Path(vendor))
    check()
    outcomes = challenge_jsonl(gate / 'results.jsonl', check, result_stage, receipt_path, baseline=False)
    outcomes.extend(challenge_families(receipt_path, check, receipt_stage, baseline=False))
    # Keep every native answer of a different healthy request, with the
    # target's ID. Only the causal job binding distinguishes the substitution.
    boundary = gate / 'boundary.jsonl'
    data, original_receipt = boundary.read_bytes(), receipt_path.read_bytes()
    lines = data.splitlines(keepends=True)
    records = [json.loads(line) for line in lines]
    index = next(i for i, row in enumerate(records) if row['id'] == 'healthy-after-foreign-job')
    stale = dict(records[index - 2], id=records[index]['id'])
    try:
        for label, replacement, reason in (
                ('missing-healthy', [], 'cardinality'),
                ('substituted-healthy', [encoded(stale)], records[index]['id'])):
            boundary.write_bytes(b''.join(lines[:index] + replacement + lines[index + 1:]))
            changed = review.load(receipt_path)
            changed['artifacts'][boundary.name] = review.content(boundary)
            receipt_path.write_bytes(review.encoded(changed))
            outcomes.append(rejected(label, 'boundary results differ: ' + reason, check))
    finally:
        boundary.write_bytes(data)
        receipt_path.write_bytes(original_receipt)
    original = receipt_path.read_bytes()
    receipt = review.load(receipt_path)
    try:
        for name, key in (('stale-contract', 'contractDigest'), ('stale-source', 'sourceSha256')):
            changed = copy.deepcopy(receipt)
            changed[key] = '0' * 64
            receipt_path.write_bytes(review.encoded(changed))
            expected = identity_stage[name] if isinstance(identity_stage, dict) else identity_stage
            outcomes.append(rejected(name, expected, check))
        changed = copy.deepcopy(receipt)
        changed['executables'][review.EXECUTABLES[0]]['sha256'] = '0' * 64
        receipt_path.write_bytes(review.encoded(changed))
        expected = identity_stage['stale-build'] if isinstance(identity_stage, dict) else identity_stage
        outcomes.append(rejected('stale-build', expected, check))
    finally:
        receipt_path.write_bytes(original)
    return outcomes


def _selected(descriptor, pin):
    if transport.digest(descriptor) != pin:
        raise ValueError('wrong independent descriptor pin')
    return review.load(descriptor)


def controls(archive, descriptor, descriptor_pin, vendor):
    selected = _selected(descriptor, descriptor_pin)
    review.verify(archive, selected, vendor)
    results = [rejected('wrong-descriptor-pin', 'wrong independent descriptor pin',
                        lambda: _selected(descriptor, '0' * 64))]
    with tempfile.TemporaryDirectory() as temp:
        base = Path(temp).resolve()
        original = base / 'original'
        transport.unpack(archive, original, review.MANIFEST, selected['manifestSha256'])
        initial = review.load(original / review.MANIFEST)
        gate_files = sorted(n for n in initial['files'] if n.startswith('gate/') and n != 'gate/receipt.json')
        if not gate_files:
            raise ValueError('missing retained gate evidence')
        results.extend(challenge_gate(original / 'source', original / 'gate',
                                      initial['contractDigest'], vendor))

        def reseal(label, mutation, stage):
            directory = base / label
            shutil.copytree(original, directory)
            manifest = copy.deepcopy(initial)
            mutation(directory, manifest)
            files = {name: directory / name for name in manifest['files']}
            output = base / (label + '.tar' + archive.suffix)
            pin = transport.pack(output, files, review.MANIFEST, review.encoded(manifest))
            revised = copy.deepcopy(selected)
            revised['archive'] = review.content(output)
            revised['manifestSha256'] = pin
            results.append(rejected(label, stage, lambda: review.verify(output, revised, vendor)))

        def change(name):
            def mutate(directory, manifest):
                path = directory / name
                path.write_bytes(path.read_bytes() + b'\nchanged\n')
                manifest['files'][name] = review.content(path)
            return mutate

        def native(directory, manifest):
            path = directory / 'gate/native'
            path.write_bytes(b'\x7fELF' + b'external executable')
            manifest['files']['gate/native'] = review.content(path)

        reseal('native-binary', native, 'native binary in capsule')
        # Removing or altering first-party sources must fail the source closure
        # before qualification is consulted, despite resealing the outer archive.
        reseal('stale-source', change('source/examples/downstream/V7State.lean'), 'source closure differs')
        reseal('stale-contract', change('source/requirements/current-contract.json'), 'source closure differs')
        for key in ('revision', 'sourceSha256', 'contractDigest', 'executables'):
            wrong = copy.deepcopy(selected)
            if key == 'executables':
                wrong[key][review.EXECUTABLES[0]]['sha256'] = '0' * 64
            else:
                wrong[key] = '0' * (40 if key == 'revision' else 64)
            results.append(rejected('stale-' + key, 'descriptor selection differs',
                                    lambda wrong=wrong: review.verify(archive, wrong, vendor)))
        wrong = copy.deepcopy(selected)
        wrong['archive']['sha256'] = '0' * 64
        results.append(rejected('wrong-archive', 'wrong archive or descriptor',
                                lambda: review.verify(archive, wrong, vendor)))
    return {'status': 'passed', 'controls': results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('archive', 'descriptor', 'vendor'):
        parser.add_argument('--' + flag, type=Path, required=True)
    parser.add_argument('--descriptor-sha256', required=True)
    args = parser.parse_args()
    sys.stdout.buffer.write(review.encoded(controls(args.archive, args.descriptor, args.descriptor_sha256, args.vendor)))


if __name__ == '__main__':
    main()
