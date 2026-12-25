#!/usr/bin/env python3
"""Check both unified worktrees against retained native build materials and requests."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tomllib


RECORD = Path(__file__).with_suffix('.json')
DIFF = ('diff-tree', '--no-commit-id', '-r', '--raw', '--no-abbrev', '--no-renames', '-z')
CASE_INPUTS = ('block.raw', 'acceptance.json', 'acceptance.request.json',
               'captured.request.jsonl', 'unmodified.request.jsonl', 'projection.request.jsonl')


def require(condition, label):
    if not condition:
        raise ValueError(label)


def read_json(path):
    return json.loads(path.read_bytes())


def file_hash(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256')


def git(repo, *args):
    return subprocess.check_output(['git', '--no-replace-objects', '-C', repo, *args])


def tree_entries(repo, pin, paths):
    raw = git(repo, 'ls-tree', '-z', pin, '--', *paths)
    objects = {}
    for entry in raw.decode().split('\0')[:-1]:
        identity, path = entry.split('\t', 1)
        objects[path] = identity
    return objects


def check_source(repo, lane, record):
    old, new = record['capturedPin'], record['selectedPin']
    require(git(repo, 'rev-parse', 'HEAD').decode().strip() == new, f'{lane}: different worktree base')
    for pin in (old, new):
        require(git(repo, 'cat-file', '-t', pin) == b'commit\n', f'{lane}: expected a commit at {pin}')
        expected = record['sameObjects'] | {
            path: identities['captured' if pin == old else 'selected']
            for path, identities in record['adjacentTrees'].items()
        }
        actual = tree_entries(repo, pin, expected)
        for path, identity in expected.items():
            require(actual.get(path) == identity, f'{lane}: footprint differs at {pin}:{path}')
    raw = git(repo, *DIFF, old, new)
    delta = record['delta']
    require(raw.count(b'\0') == 2 * delta['paths'] and hashlib.sha256(raw).hexdigest() == delta['sha256'],
            f'{lane}: old-to-new Git delta differs')
    return raw


def paths(raw):
    return [p.decode() for p in raw.split(b'\0')[:-1]]


def check_overlay(repo, lane, record):
    # Most of A1 is untracked on top of the selected Pallas checkpoint. The new
    # Ironwood siblings do not enter the existing native requests or builds.
    footprint = set(record['sameObjects']) | record['adjacentTrees'].keys()
    tracked = paths(git(repo, 'diff', '--name-only', '--no-renames', '--ignore-submodules=dirty',
                        '-z', 'HEAD'))
    for path in tracked:
        require(not any(path == p or path.startswith(p + '/') for p in footprint),
                f'{lane}: tracked overlay enters the reviewed footprint: {path}')
    for path in paths(git(repo, 'ls-files', '--others', '--exclude-standard', '-z', '--', *sorted(footprint))):
        require(any(path == stem + '.lean' or path.startswith(stem + '/')
                    for stem in record['addedBridgeModules']),
                f'{lane}: untracked overlay enters the reviewed footprint: {path}')
    return tracked


def check_lock(repo, capsule, lane, record, registry):
    crate = record['crate']
    lock = f'crates/{crate}/Cargo.lock'
    data = (capsule / f'build/locks/{crate}.Cargo.lock').read_bytes()
    for pin in (record['capturedPin'], record['selectedPin']):
        require(git(repo, 'show', f'{pin}:{lock}') == data, f'{lane}: retained Cargo.lock differs at {pin}')
    locked = {(p['name'], p['version']): p.get('checksum') for p in tomllib.loads(data.decode())['package']}
    for name, dependency in registry.items():
        key = (name, dependency['version'])
        require(locked.get(key) == dependency['archiveSha256'], f'{lane}: wrong registry checksum for {name}')


def check_inputs(capsule, lane, record):
    inputs = record['inputs']
    paths = [capsule / name for name in inputs.get('shared', [])]
    for case in inputs['sourceOccurrences'] + inputs['controls']:
        case_dir = capsule / 'evidence' / case
        require((case_dir / 'captured.request.jsonl').is_file(), f'{lane}: missing native request for {case}')
        paths.extend(p for name in CASE_INPUTS if (p := case_dir / name).is_file())
    digest = hashlib.sha256()
    for path in sorted(paths):
        digest.update(path.relative_to(capsule).as_posix().encode() + b'\0' + file_hash(path).digest())
    require(len(paths) == inputs['files'] and digest.hexdigest() == inputs['sha256'],
            f'{lane}: original input inventory differs')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('main', type=Path, help='unified main Git worktree')
    parser.add_argument('nu8', type=Path, help='unified NU8 Git worktree')
    parser.add_argument('native', type=Path, help='extracted native capsule')
    parser.add_argument('source_identities', type=Path, help='extracted source/source-identities.json')
    parser.add_argument('--show-delta', action='store_true', help='show the base delta and tracked overlay paths')
    args = parser.parse_args()
    try:
        record = read_json(RECORD)
        provenance = read_json(args.native / 'build/provenance.json')
        selections = read_json(args.source_identities)['zpoon']
        for name, digest in record['retainedFiles'].items():
            require(file_hash(args.native / name).hexdigest() == digest, f'retained build material differs: {name}')
        for repo in (args.main, args.nu8):
            own = repo / 'tools/ironwood'
            for name, digest in record['retainedFiles'].items():
                if name.startswith('native/'):
                    require(file_hash(own / name).hexdigest() == digest, f'{repo}: build recipe differs: {name}')
            for name, digest in record['reviewedNativeTools'].items():
                require(file_hash(own / name).hexdigest() == digest, f'{repo}: native exchange tool differs: {name}')
        executables = read_json(args.native / 'evidence/executables.json')
        require({name: row['sha256'] for name, row in executables.items()} == record['executables'],
                'retained executable identities differ')
        for lane, entry in record['lanes'].items():
            require(selections[lane]['source'] == entry['selectedPin'], f'{lane}: selected formal pin differs')
            require(provenance[lane] == entry['capturedPin'], f'{lane}: retained build pin differs')
            repo = args.main if lane == 'main' else args.nu8
            delta = check_source(repo, lane, entry)
            tracked = check_overlay(repo, lane, entry)
            check_lock(repo, args.native, lane, entry, record['registry'])
            check_inputs(args.native, lane, entry)
            if lane == 'main':
                profile = 'profiles/configured-regtest-nu63.json'
                retained = (args.native / 'evidence/historical-profile.json').read_bytes()
                for pin in (entry['capturedPin'], entry['selectedPin']):
                    require(git(repo, 'show', f'{pin}:{profile}') == retained,
                            f'{lane}: retained primitive profile differs at {pin}')
            if args.show_delta:
                fields = delta.decode().split('\0')[:-1]
                for i in range(0, len(fields), 2):
                    print(f'{lane}\t{fields[i]}\t{fields[i + 1]}')
                for path in tracked:
                    print(f'{lane}\toverlay\t{path}')
            print(f'{lane}: {entry["delta"]["paths"]} committed path changes and {len(tracked)} tracked overlay paths; '
                  f'reviewed bounded native footprint and {entry["inputs"]["files"]} retained input files matched')
            print(f'{lane}: {entry["delta"]["impact"]}')
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f'native reuse: {exc}\n')
    print('Retained build and executable identities match; no build, worker execution, or acceptance replay performed.')


if __name__ == '__main__':
    main()
