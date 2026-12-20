#!/usr/bin/env python3
"""Challenge a real detached V7 block capsule and independently resealed copies."""
import argparse
import copy
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import review_transport as transport
import v7_block_review as review
import v7_block_proofs as proofs


def rejected(label, action):
    try:
        action()
    except (ValueError, KeyError, OSError, TypeError, AssertionError, IndexError):
        return
    raise AssertionError(label + ' was accepted')


def companion_controls(original):
    """Challenge the inner reader even if the outer transport is re-sealed."""
    root = original / 'source'
    folder = original / 'gate/proofs/modules'
    closure = proofs.Closure(root, [*proofs._modules(root), proofs.EXPORTER], None)
    verify = lambda: closure.verify_retained(folder, closure.order)
    verify()
    for suffix in ('.olean.private', '.ir', '.ir.sig'):
        member = proofs.OWNER.replace('.', '/') + suffix
        path = folder / member
        saved = path.read_bytes()
        try:
            path.unlink()
            for diagnostic in ('missing module inventory member: ' + member,
                               'retained module artifact or source substitution'):
                try:
                    verify()
                except ValueError as exc:
                    if str(exc) != diagnostic:
                        raise
                else:
                    raise AssertionError('accepted invalid companion: ' + member)
                path.write_bytes(saved + b'changed')
        finally:
            path.write_bytes(saved)
    verify()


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
        names = set(initial['files'])
        gate_files = sorted(n for n in names if n.startswith('gate/') and n != 'gate/receipt.json')
        if not gate_files:
            raise AssertionError('missing retained gate evidence')

        def reseal(label, mutation):
            directory = base / label
            shutil.copytree(original, directory)
            manifest = copy.deepcopy(initial)
            mutation(directory, manifest)
            files = {name: directory / name for name in manifest['files']}
            output = base / (label + '.tar.gz')
            pin = transport.pack(output, files, review.MANIFEST, review.encoded(manifest))
            revised = copy.deepcopy(selected)
            revised['archive'] = review.content(output)
            revised['manifestSha256'] = pin
            rejected(label, lambda: review.verify(output, revised, vendor))

        def remove(name):
            def mutate(directory, manifest):
                (directory / name).unlink()
                del manifest['files'][name]
            return mutate

        def change(name):
            def mutate(directory, manifest):
                path = directory / name
                path.write_bytes(path.read_bytes() + b'\nchanged\n')
                manifest['files'][name] = review.content(path)
            return mutate

        def surplus(directory, manifest):
            path = directory / 'gate/extra-evidence'
            path.write_bytes(b'extra')
            manifest['files']['gate/extra-evidence'] = review.content(path)

        def native(directory, manifest):
            path = directory / 'gate/native'
            path.write_bytes(b'\x7fELF' + b'external executable')
            manifest['files']['gate/native'] = review.content(path)

        reseal('native-binary', native)
        reseal('omitted-evidence', remove(gate_files[0]))
        reseal('changed-evidence', change(gate_files[0]))
        reseal('surplus-evidence', surplus)
        companion_controls(original)
        for name in ('tools/v7_block_qualification.py', 'requirements/current-contract.json',
                     'vendor/zebra/' + review.VECTOR, review.PREFIX + 'zips/zip-0248.rst'):
            reseal('missing-' + name.rsplit('/', 1)[-1], remove('source/' + name))
            reseal('changed-' + name.rsplit('/', 1)[-1], change('source/' + name))
        bad = base / 'bad-vendor'
        bad.mkdir()
        rejected('wrong Zebra', lambda: review.verify(archive, selected, bad))
        for key in ('revision', 'sourceSha256', 'contractDigest', 'manifestSha256'):
            wrong = copy.deepcopy(selected)
            wrong[key] = '0' * (40 if key == 'revision' else 64)
            rejected('wrong-' + key, lambda: review.verify(archive, wrong, vendor))
        wrong = copy.deepcopy(selected)
        wrong['archive']['sha256'] = '0' * 64
        rejected('wrong archive', lambda: review.verify(archive, wrong, vendor))
        wrong = copy.deepcopy(selected)
        wrong['executables'][review.EXECUTABLES[0]]['sha256'] = '0' * 64
        rejected('wrong binary identity', lambda: review.verify(archive, wrong, vendor))
    return {'status': 'passed', 'controls': ['native-binary', 'omitted-evidence', 'changed-evidence', 'surplus-evidence',
            'missing-and-changed-private-module', 'missing-and-changed-runtime-ir',
            'missing-and-changed-runtime-signature',
            'missing-and-changed-source', 'wrong-vendor', 'wrong-revision', 'wrong-source',
            'wrong-contract', 'wrong-manifest', 'wrong-archive', 'wrong-binary-identity']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('archive', 'descriptor', 'vendor'):
        parser.add_argument('--' + flag, type=Path, required=True)
    parser.add_argument('--descriptor-sha256', required=True)
    args = parser.parse_args()
    sys.stdout.buffer.write(review.encoded(controls(args.archive, args.descriptor, args.descriptor_sha256, args.vendor)))


if __name__ == '__main__':
    main()
