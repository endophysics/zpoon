#!/usr/bin/env python3
"""Exercise the normal GroupHash CLI against a verified detached review slice."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from grouphash import review
from grouphash.compare import decode, wire
from grouphash.qualify import identity
import review_transport as transport
from review_transport import require


def change(case, files, scratch):
    """Use the originals for unchanged members. Rewrite *all* enclosing identities."""
    def save(name, data):
        path = scratch / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        files[name] = path

    def load(name):
        return decode(files[name].read_bytes())

    if case == 'unchanged-positive':
        return
    if case == 'empty-claims-log':
        save('claims.log', b'')
        return
    if case in ('foreign-client-mathlib', 'omitted-client-companions'):
        client, = load('client.json')
        if case == 'foreign-client-mathlib':
            mathlib, = (p for p in client['manifest']['packages'] if p['name'] == 'mathlib')
            mathlib['rev'] = mathlib['inputRev'] = '0' * 40
            client['inputs']['lake-manifest.json'] = hashlib.sha256(wire(client['manifest'])).hexdigest()
        else:
            for row in client['bindings']:
                row['available_regions'] = []
        save('client.json', wire([client]))
        return

    execution = load('execution.json')
    if case in ('failed-client-execution', 'changed-under-original-pin'):
        execution['client']['exitCode'] = 17
    elif case == 'wrong-recorded-revision':
        execution['revision'] = 'f' * 40 if execution['revision'] != 'f' * 40 else 'e' * 40
    else:
        if case == 'foreign-observer-manifest':
            name = 'native/sdk-public.build.json'
            build = load(name)
            argv = build['command']
            argv[argv.index('--manifest-path') + 1] = '/tmp/not-the-selected-observer/Cargo.toml'
            save(name, wire(build))
        else:
            run = load('native/lean.run.json')
            if case == 'foreign-native-lean-toolchain':
                run['toolchain'] = {'lean': 'Lean (version 0.0.0, x86_64-unknown-linux-gnu)'}
            elif case == 'wrong-published-point':
                roster = files['native/roster.jsonl'].read_bytes().splitlines()
                index, = (i for i, row in enumerate(roster) if decode(row)['name'] == 'hash-published')
                name = 'native/lean.stdout.jsonl'
                rows = files[name].read_bytes().splitlines(keepends=True)
                rows[index] = wire({**decode(rows[index]), 'encoding': '00' * 32})
                save(name, b''.join(rows))
                run['stdout'] = identity(files[name])
            else:
                raise ValueError(f'unknown control: {case}')
            save('native/lean.run.json', wire(run))
        header = load('native/evidence.json')
        header['files'] = {name: identity(files['native/' + name]) for name in header['files']}
        save('native/evidence.json', wire(header))
        new_pin = transport.digest(files['native/evidence.json'])
        read = execution['gates']['native']['commands'][1]
        read[0] = read[0].replace(execution['standaloneReviewPin'], new_pin)
        execution['standaloneReviewPin'] = new_pin
    save('execution.json', wire(execution))


CASES = {
    'unchanged-positive': None,
    'changed-under-original-pin': 'bad dependency: ' + review.MANIFEST,
    'wrong-published-point': 'lean/hash-published/encoding',
    'failed-client-execution': 'execution client exitCode',
    'wrong-recorded-revision': 'execution revision',
    'empty-claims-log': 'empty ancillary claims.log',
    'foreign-client-mathlib': 'unexpected inherited client dependency inventory',
    'omitted-client-companions': 'client required artifact regions',
    'foreign-native-lean-toolchain': 'Lean toolchain',
    'foreign-observer-manifest': 'sdk-public: wrong observer command',
}


def invoke(argv, case, expected):
    proc = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=90)
    if expected is None:
        require(proc.returncode == 0, f'{case}: {proc.stderr}')
        report = json.loads(proc.stdout)
        require('ancillary' in report['claims.log'] and 'unproved-isogeny-reordering' in report['controls'],
                'missing presentation scope or proof substitution control')
    else:
        last = proc.stderr.splitlines()[-1] if proc.stderr else ''
        kind, _, reason = last.partition(': ')
        require(proc.returncode == 1 and kind.rsplit('.', 1)[-1] in ('ValueError', 'Mismatch') and
                expected in reason, f'{case}: expected {expected!r}, got exit {proc.returncode}: {proc.stderr}')
    return {'probe': case, 'command': argv, 'exitCode': proc.returncode, 'category': expected,
            'stdout': proc.stdout, 'stderr': proc.stderr}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, required=True, help='verified, extracted review data')
    parser.add_argument('--source-inventory', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--manifest-sha256', required=True)
    args = parser.parse_args()
    data = args.data.resolve()
    require(transport.digest(data / review.MANIFEST) == args.manifest_sha256, 'original manifest pin')
    manifest = transport.load(data / review.MANIFEST)
    common = ['--source-inventory', str(args.source_inventory.resolve()), '--revision', args.revision]
    reader = [sys.executable, '-B', str(Path(review.__file__).resolve())]
    results = []
    for case, expected in CASES.items():
        with tempfile.TemporaryDirectory() as temp:
            scratch = Path(temp).resolve()
            files = {name: data / name for name in review.FILES}
            change(case, files, scratch)
            changed = {**manifest, 'files': {name: identity(path) for name, path in files.items()}}
            archive = scratch / 'evidence.tar.xz'
            pin = transport.pack(archive, files, review.MANIFEST, wire(changed))
            require((pin == args.manifest_sha256) == (expected is None), f'{case}: unexpected manifest change')
            selected = args.manifest_sha256 if case == 'changed-under-original-pin' else pin
            destination = scratch / 'readback'
            command = [*reader, 'verify', *common, '--archive', str(archive), '--data', str(destination),
                       '--manifest-sha256', selected]
            results.append({**invoke(command, case, expected), 'manifestSha256': pin, 'selectedPin': selected})
            if case == 'failed-client-execution':
                # The normal verifier already extracted these exact files in this scratch directory.
                (destination / review.MANIFEST).unlink()
                output = scratch / 'invalid.tar.xz'
                command = [*reader, 'issue', *common, '--archive', str(output), '--data', str(destination)]
                results.append(invoke(command, 'issue-failed-client', expected))
                require(not output.exists(), 'invalid execution was packaged')
    print(json.dumps(results, sort_keys=True))


if __name__ == '__main__':
    main()
