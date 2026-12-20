"""Issue or reconsume a Sapling capsule. Run only the trusted reader, never archive programs."""
import argparse
from pathlib import Path

from branch_sessions import encode
from historical_v5_bytes import _strict_equal as equal
from review_transport import archive_files, digest, load, pack, require, unpack
from sapling_recovery_qualification import check_evidence, GATE

MANIFEST = 'sapling-recovery-capsule.json'


def _receipt(runtime):
    row = load(runtime / 'receipt.json')
    require(row['gate'] == GATE and row['status'] == 'passed' and row['failure'] is None and
            type(row['executions']) is int and row['executions'] == len(row['cases']), 'not a passing Sapling gate')
    origin = load(runtime / 'dependencies.json')['output']
    expected = [dict(path=str(Path(origin) / name), bytes=(runtime / name).stat().st_size, sha256=digest(runtime / name))
                for name in sorted(archive_files(runtime) - {'receipt.json'})]
    equal(sorted(row['artifacts'], key=lambda x: x['path']), expected, 'runtime custody')
    return row


def _paths(deps):
    root = Path(deps['root'])
    paths = {i['path']: 'source/' + Path(i['path']).relative_to(root).as_posix() for i in deps['sources']}
    for item in [*deps['programs'], deps['python'], deps['lean'], deps['nativeTest']['executable']]:
        paths[item['path']] = 'programs/' + Path(item['path']).name
    require(len(set(paths.values())) == len(paths), 'duplicate capsule role')
    return paths


def issue(runtime, archive):
    row = _receipt(runtime)
    check_evidence(runtime, row['cases'], row['families'])
    deps = load(runtime / 'dependencies.json')
    files = {f'runtime/{name}': runtime / name for name in archive_files(runtime)}
    files.update({rel: Path(src) for src, rel in _paths(deps).items()})
    manifest = dict(schemaVersion=2, contract=deps['contractDigest'], source=deps['sourceSha256'],
                    checkout=deps['checkout'], buildSha256=deps['buildSha256'],
                    roles={name: digest(path) for name, path in files.items()})
    return pack(archive, files, MANIFEST, encode(manifest))


def _members(expected, found):
    missing = expected - found
    if missing:
        raise ValueError('missing recovery artifact: ' + min(missing))
    require(expected == found, 'unexpected recovery artifact')


def consume(archive, destination, expected):
    unpack(archive, destination, MANIFEST, expected)
    manifest = load(destination / MANIFEST)
    files = archive_files(destination) - {MANIFEST}
    _members(set(manifest['roles']), files)
    for name in files:
        require(digest(destination / name) == manifest['roles'][name], 'changed recovery artifact: ' + name)
    runtime = destination / 'runtime'
    row = _receipt(runtime)
    deps = load(runtime / 'dependencies.json')
    require(manifest['schemaVersion'] == 2 and manifest['source'] == deps['sourceSha256'] and
            manifest['checkout'] == deps['checkout'] and manifest['buildSha256'] == deps['buildSha256'] and
            manifest['contract'] == deps['contractDigest'], 'different issuer identity')
    paths = _paths(deps)
    _members(set(paths.values()) | {'runtime/' + n for n in archive_files(runtime)}, files)
    check_evidence(runtime, row['cases'], row['families'], resolve=lambda original: destination / paths[original])
    return row['executions']


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation', required=True)
    build = sub.add_parser('issue')
    build.add_argument('runtime', type=Path)
    build.add_argument('archive', type=Path)
    check = sub.add_parser('consume')
    check.add_argument('archive', type=Path)
    check.add_argument('destination', type=Path)
    check.add_argument('manifest_sha256')
    args = parser.parse_args()
    if args.operation == 'issue':
        print(issue(args.runtime.resolve(strict=True), args.archive))
    else:
        print(consume(args.archive, args.destination.resolve(), args.manifest_sha256), 'controls reconsumed')
