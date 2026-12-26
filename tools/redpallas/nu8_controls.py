#!/usr/bin/env python3
"""Reseal contradictory copies of a selected release; require semantic reader refusals."""
import argparse
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

import nu8_review as review
import nu8_route as route
from nu8_route_compare import Discrepancy, require, wire
from nu8_route_inputs import capsule, file_info
from nu8_route_proxy import info, write
import review_transport as transport


# Expected diagnostics are fixed independently of the candidate being read.
LEDGER = {
    'omit-all': 'missing process record',
    'omit-one': 'missing process record',
    'omit-recovery': 'missing process record',
    'orphan-in-deferred': 'orphan process record',
    'duplicate': 'orphan process record',
    'exit-and-empty': 'process exit status',
    'exit': 'process exit status',
    'input': 'process input fingerprint',
    'stdout-empty': 'process stdout fingerprint',
    'stdout': 'process stdout fingerprint',
    'recovery-stdout': 'process stdout fingerprint',
    'delivered': 'process delivered fingerprint',
    'missing-stderr': 'missing stderr sidecar',
    'substitute-stderr': 'process stderr fingerprint',
    'nonempty-stderr': 'unexpected stderr on successful process',
    'release-order': 'packet release order',
    'foreign-owner': 'packet timing',
    'substitute-isolated': 'process input fingerprint',
    'invent-fault': 'packet intervention marker',
}
WORKER = {
    'missing': 'worker identity record', 'empty': 'worker identity record',
    'malformed': 'worker SHA-256', 'wrong-role': 'worker executable role',
    'bool': 'worker byte length', 'size': 'worker/build byte length mismatch',
    'uniform': 'worker/build capture SHA-256 mismatch',
}
SERIAL = 'acceptance-serial'


def refused(case, expected, read):
    try:
        read()
    except Discrepancy as error:
        message = str(error)
        require(message == expected or message.startswith(expected + ' ('),
                f'{case}: expected {expected!r}, got {message!r}')
        return {'case': case, 'refusal': message}
    raise AssertionError(f'{case}: accepted inconsistent evidence')


def alter_native(root, case):
    mixed = root / 'mixed'
    if case == 'substitute-isolated':
        one, other = sorted(mixed.glob('process-*.json'))
        write(one, transport.load(other))
        return
    if case == 'invent-fault':
        path = next(mixed.glob('packet-*.json'))
        write(path, dict(transport.load(path), fault='true-to-false'))
        return
    path, = mixed.glob('process-*.json')
    if case == 'omit-all':
        for p in root.glob('*/process-*.json'):
            p.unlink()
        return
    if case in ('omit-recovery', 'recovery-stdout'):
        # The recovery job is the only one-shot process without a packet at H602.
        base = root / 'base'
        path, = [p for p in base.glob('process-*.json') if not (base / p.name.replace('process-', 'packet-')).exists()]
    if case in ('omit-one', 'omit-recovery'):
        path.unlink()
        return
    if case == 'orphan-in-deferred':
        shutil.copyfile(path, root / 'future-time' / path.name)
        return
    if case == 'duplicate':
        shutil.copyfile(path, mixed / ('process-' + '0' * 64 + '.json'))
        return
    if case in ('release-order', 'foreign-owner'):
        paths = sorted(mixed.glob('packet-*.json'), key=lambda p: transport.load(p)['releaseNs'])
        left, right = map(transport.load, paths)
        if case == 'release-order':
            left['releaseNs'], right['releaseNs'] = right['releaseNs'], left['releaseNs']
            write(paths[1], right)
        else:
            left['startedNs'] += 1
        write(paths[0], left)
        return
    if case == 'delivered':
        path, = (root / 'native-false').glob('process-*.json')
    process = transport.load(path)
    if case in ('exit', 'exit-and-empty'):
        process['exit'] = 17
    if case in ('stdout-empty', 'exit-and-empty'):
        process['stdout'] = info(b'')
    elif case in ('stdout', 'input', 'recovery-stdout'):
        process['input' if case == 'input' else 'stdout']['sha256'] = '0' * 64
    elif case == 'delivered':
        require(process['delivered'] != process['stdout'], 'missing intervention precondition')
        process['delivered'] = process['stdout']
    elif case.endswith('-stderr'):
        process['stderr'] = info(b'one\n')
        if case != 'missing-stderr':
            sidecar = mixed / ('stderr-' + process['input']['sha256'])
            with sidecar.open('xb') as f:
                f.write(b'two\n' if case == 'substitute-stderr' else b'one\n')
    write(path, process)


def change(lane, case):
    """All writes to hard-linked working copies replace the directory entry."""
    result = transport.load(lane / 'result.json')
    if case in LEDGER:
        alter_native(lane / 'native', case)
        result['native'] = route.native_identity(lane)
    else:
        path = lane / 'identity.json'
        identity = transport.load(path)
        worker = identity['worker']
        if case == 'missing':
            del identity['worker']
        elif case == 'empty':
            identity['worker'] = {}
        elif case == 'uniform':
            worker['sha256'] = info(b'different executable')['sha256']
        elif case == 'malformed':
            worker['sha256'] = 'not-a-digest'
        elif case == 'wrong-role':
            worker['name'] = 'nu8_selection'
        elif case in ('size', 'bool'):
            worker['bytes'] = True if case == 'bool' else worker['bytes'] + 1
        else:
            raise AssertionError(case)
        write(path, identity)
        result['identity'] = file_info(path)
    write(lane / 'result.json', result)


def lanes(routes, compiled, scratch):
    path = routes / 'route-inputs.json'
    inputs = capsule(path, transport.digest(path))
    results = []
    expected = {k: 'native ledger: ' + v for k, v in LEDGER.items()} | WORKER
    for case, reason in expected.items():
        with TemporaryDirectory(dir=scratch) as work:
            lane = Path(work) / ('acceptance-4' if case == 'substitute-isolated' else SERIAL)
            shutil.copytree(routes / lane.name, lane, copy_function=os.link)
            change(lane, case)
            observation = refused(case, reason, lambda: route.verify(lane, *inputs, compiled=compiled))
            results.append(dict(observation, lane=lane.name, result=transport.digest(lane / 'result.json')))
    return results


def matrices(routes, compiled, scratch):
    results = []
    for case in ('empty', 'uniform'):
        with TemporaryDirectory(dir=scratch) as work:
            paths = [Path(work) / name for name in review.LANES]
            for path in paths:
                path.mkdir()
                for name in ('identity.json', 'result.json', 'readback.json'):
                    os.link(routes / path.name / name, path / name)
                if case == 'empty' or path.name.startswith('acceptance-'):
                    change(path, case)
            results.append(refused(case, WORKER[case], lambda: route.matrix(paths, compiled=compiled)))
    return results


def releases(delivery, extracted, scratch):
    results = []
    for case, reason in [('omit-all', 'native ledger: missing process record'),
                         ('combined', WORKER['empty']), ('uniform', WORKER['uniform']),
                         ('final-build', 'compiled worker capture/final-build mismatch')]:
        with TemporaryDirectory(dir=scratch) as work:
            root = Path(work)
            copy = root / 'delivery'
            copy.mkdir()
            record = transport.load(delivery / review.INDEX)
            role = 'proofs' if case == 'final-build' else 'routes'
            for filename in ['source-inventory.json', *(k + '.tar.xz' for k in record['archives'] if k != role)]:
                shutil.copyfile(delivery / filename, copy / filename)
            source = root / role
            shutil.copytree(extracted / role, source, copy_function=os.link)
            if case == 'final-build':
                path = source / 'compiled-identities.json'
                compiled = transport.load(path)
                compiled['programs']['nu8_acceptance']['finalBuild'] = info(b'new build')['sha256']
                write(path, compiled)
            if case in ('omit-all', 'combined'):
                change(source / SERIAL, 'omit-all')
            if case in ('combined', 'uniform'):
                for name in review.LANES:
                    if case == 'combined' or name.startswith('acceptance-'):
                        change(source / name, 'empty' if case == 'combined' else 'uniform')
            # Preserve the selected empty directories. These mutations only remove
            # process records from steps which also retain packets, or replace files.
            seal = transport.load(source / review.MANIFEST)
            files = {k: source / k for k in seal['files'] if (source / k).is_file()}
            seal['files'] = {k: file_info(p) for k, p in files.items()}
            archive = copy / (role + '.tar.xz')
            manifest = transport.pack(archive, files, review.MANIFEST, wire(seal))
            record['archives'][role] = dict(file_info(archive), manifest=manifest)
            write(copy / review.INDEX, record)
            pin = transport.digest(copy / review.INDEX)
            outcome = refused(case, reason, lambda: review.verify(copy, pin, root / 'readback'))
            results.append(dict(outcome, index=pin, role=role, archive=record['archives'][role]))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('delivery', type=Path)
    parser.add_argument('--index-sha256', required=True)
    parser.add_argument('--out', type=Path, required=True, help='fresh directory for pristine readback')
    args = parser.parse_args()
    root = args.out.resolve()
    delivery = args.delivery.resolve(strict=True)
    pristine = review.verify(delivery, args.index_sha256, root)
    compiled = transport.load(root / 'proofs/compiled-identities.json')
    routes = root / 'routes'
    results = {'scope': 'Evidence inconsistency detections only; not consensus or native verdicts.',
               'index': args.index_sha256, 'pristine': pristine,
               'lane': lanes(routes, compiled, root.parent), 'matrix': matrices(routes, compiled, root.parent),
               'release': releases(delivery, root, root.parent)}
    sys.stdout.buffer.write(wire(results))


if __name__ == '__main__':
    main()
