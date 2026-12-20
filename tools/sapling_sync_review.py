"""Join four source-bound deliveries; cold review never runs a delivered probe."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib

import integrity
import sapling_sync_audit as audit
from observations import source_closure
import review_transport as transport
from review_transport import archive_files, digest, require
import sapling_recovery_capsule as recovery
from sapling_recovery_source import SDK, GENERATED_INPUTS
import v7_block_review as block
from v7_digest_json import encoded, equal, load, loads
import v7_pq_review as pq

ROOT = Path(__file__).resolve().parents[1]
DESCRIPTOR = 'distribution.json'
SCHEMA = 'zpoon.sapling-nu8-sync.v2'
MODULES = 'audit-modules.tar.gz'
MANIFEST = 'audit-modules.json'
FILES = {'matrix.json', 'sapling.tar.gz', MODULES, 'block.tar.gz', 'block.json', 'block-export.json',
         'pq/delivery.json', 'pq/source.tar.gz', 'pq/evidence.tar.gz', 'script/dependencies.json',
         'script/receipt.json', 'zip219.tar.gz', *(f'sdk/{n}-{v}.crate' for n, v in SDK)}


def _members(directory, names):
    found = archive_files(directory)
    missing = names - found
    if missing:
        raise ValueError('missing distribution artifact: ' + min(missing))
    require(found == names, 'unexpected distribution artifacts: ' + ', '.join(sorted(found - names)))


def _seal_audit(checkout, directory, plan):
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp).resolve() / 'audit'
        files, build = plan.issue(checkout, work)
        paths = {name: work / 'build/lib/lean' / name for name in files}
        record = dict(plan.selected, roots=plan.roots, files=files, build=build)
        return transport.pack(directory / MODULES, paths, MANIFEST, encoded(record))


def _check_audit(directory, descriptor, plan, *, historical_build=None):
    with tempfile.TemporaryDirectory() as temp:
        modules = Path(temp).resolve() / 'modules'
        transport.unpack(directory / MODULES, modules, MANIFEST, descriptor['auditManifestSha256'])
        record = load(modules / MANIFEST)
        expected = dict(plan.selected, roots=plan.roots)
        if historical_build is None:
            expected['build'] = record['build']
            files = plan.check(modules, record['build'], historical=False)
        else:
            files = plan.check(modules, historical_build, historical=True)
        _members(modules, files.keys() | {MANIFEST})
        require(equal(record, dict(expected, files=files)), 'different private audit inventory')


def _selection(root, directory, revision, contract):
    selected = dict(revision=revision, sourceSha256=source_closure(root), contractDigest=contract)
    require(integrity.read_contract(root / 'requirements/current-contract.json')['digest'] == contract,
            'different trusted contract')
    for name in ('matrix.json', 'block.json', 'pq/delivery.json'):
        row = load(directory / name)
        for key, value in selected.items():
            require(row.get(key) == value, 'different ' + key + ': ' + name)
    descriptor = directory / 'block.json'
    require(equal(load(directory / 'block-export.json'),
                  dict(load(descriptor), descriptorSha256=digest(descriptor))), 'different block export')
    lock = tomllib.loads((root / 'Cargo.lock').read_text())['package']
    for name, version in SDK:
        entry, = [r for r in lock if r['name'] == name and r['version'] == version]
        require(digest(directory / f'sdk/{name}-{version}.crate') == entry['checksum'], 'foreign SDK: ' + name)
    return selected


def _recovery(directory, selected):
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp).resolve() / 'recovery'
        count = recovery.consume(directory / 'sapling.tar.gz', path, selected['saplingManifestSha256'])
        deps = load(path / 'runtime/dependencies.json')
        basis = deps['checkout']
        require(basis['commit'] == selected['revision'] and not basis['otherUntrackedCount'] and
                equal(basis['dirtyEntries'], [dict(path=p, status='generated') for p in GENERATED_INPUTS]) and
                all(deps[k] == selected[k] for k in ('sourceSha256', 'contractDigest')), 'different recovery basis')
        authority = load(path / 'runtime/inputs/script-vm-capsule.json')
        for name in ('receipt.json', 'dependencies.json'):
            require(equal(block.content(directory / 'script' / name), authority['roles']['output/' + name]),
                    'foreign original Script record: ' + name)
        shared = load(directory / 'block.json')['executables']
        programs = {Path(p['path']).name: p for p in deps['programs']}
        for name in ('mixed_block_commitments_probe', 'sha256-batch', 'blake2b256-batch'):
            binary, = [v for k, v in shared.items() if Path(k).name == name]
            require(equal(binary, {k: programs[name][k] for k in ('bytes', 'sha256')}), 'foreign shared program: ' + name)
        return count


def _zip219(directory, record):
    # This gate's trusted reader establishes relocated module roots in a
    # separate Python process, after comparing the complete reader inventory.
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp).resolve() / 'zip219'
        pin = record['zip219ManifestSha256']
        transport.unpack(directory / 'zip219.tar.gz', path, 'zip219-review.json', pin)
        checked = loads(subprocess.check_output([sys.executable, '-I', '-B', str(ROOT / 'tools/zip219_review.py'),
                        'verify', '--issued-root', str(path), '--manifest-sha256', pin, '--vendor', str(ROOT / 'vendor/zebra')]))
        require(checked['selection'] == ['zip219'] and checked['partial'] is True and
                all(checked[k] == record[k] for k in ('sourceSha256', 'contractDigest')), 'foreign ZIP 219 selection')
        print(checked['gates']['zip219']['executions'], 'ZIP 219 and preservation observations verified', flush=True)


def seal(args):
    directory = args.directory.resolve(strict=True)
    _members(directory, FILES - {MODULES})
    selected = _selection(ROOT, directory, args.revision, args.contract)
    manifest = _seal_audit(ROOT, directory, audit.plan(ROOT, directory, selected))
    record = dict(selected, schema=SCHEMA, auditManifestSha256=manifest, saplingManifestSha256=args.sapling_manifest,
                  zip219ManifestSha256=args.zip219_manifest,
                  files={name: block.content(directory / name) for name in sorted(FILES)})
    descriptor = directory / DESCRIPTOR
    with descriptor.open('xb') as stream:
        stream.write(encoded(record))
    print(digest(descriptor))


def _authenticated(args, root, schema):
    directory = args.directory.resolve(strict=True)
    _members(directory, FILES | {DESCRIPTOR})
    descriptor = directory / DESCRIPTOR
    require(digest(descriptor) == args.expected_sha256, 'wrong distribution descriptor')
    record = load(descriptor)
    require(record['schema'] == schema and set(record['files']) == FILES, 'wrong distribution selection')
    for name in sorted(FILES):
        require(equal(block.content(directory / name), record['files'][name]), 'changed distribution artifact: ' + name)
    selected = _selection(root, directory, record['revision'], record['contractDigest'])
    require(selected['sourceSha256'] == record['sourceSha256'], 'different trusted source')
    return directory, record, audit.plan(root, directory, selected)


def _historical_audit(args):
    # A separate, externally pinned comparison, never a v1 fallback in verify.
    root = args.source.resolve(strict=True)
    directory, record, plan = _authenticated(args, root, 'zpoon.sapling-nu8-sync.v1')
    path = args.receipt.resolve()
    require(not path.is_relative_to(directory), 'keep the comparison outside the original delivery')
    if args.issue:
        with tempfile.TemporaryDirectory() as temp:
            _, build = plan.issue(ROOT, Path(temp).resolve() / 'audit')
        _check_audit(directory, record, plan, historical_build=build)
        with path.open('xb') as stream:
            stream.write(encoded(dict(descriptorSha256=args.expected_sha256, build=build)))
        print(digest(path))
    else:
        require(digest(path) == args.expected_receipt_sha256, 'wrong audit comparison digest')
        comparison = load(path)
        require(set(comparison) == {'descriptorSha256', 'build'} and
                comparison['descriptorSha256'] == args.expected_sha256, 'foreign audit comparison')
        _check_audit(directory, record, plan, historical_build=comparison['build'])
        print(len(plan.modules), 'audit groups verified against source build; component review separate')


def verify(args):
    directory, record, plan = _authenticated(args, ROOT, SCHEMA)
    _check_audit(directory, record, plan)
    count = _recovery(directory, record)
    print(count, 'Sapling observations verified', flush=True)
    _zip219(directory, record)
    pq.verify(argparse.Namespace(capsule=directory / 'pq', expected_sha256=record['files']['pq/delivery.json']['sha256']))
    result = block.verify(directory / 'block.tar.gz', load(directory / 'block.json'), ROOT / 'vendor/zebra')
    print(result['qualification']['executions'], 'block observations verified')
    print(record['revision'], record['sourceSha256'], record['contractDigest'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(required=True)
    make = sub.add_parser('seal')
    make.add_argument('--revision', required=True)
    make.add_argument('--contract', required=True)
    make.add_argument('--sapling-manifest', required=True)
    make.add_argument('--zip219-manifest', required=True)
    make.set_defaults(run=seal)
    check = sub.add_parser('verify')
    check.add_argument('--expected-sha256', required=True)
    check.set_defaults(run=verify)
    bind = sub.add_parser('bind-audit', help='compare v1 modules with a new isolated build')
    compare = sub.add_parser('verify-audit', help='check only the pinned v1 audit comparison')
    compare.add_argument('--expected-receipt-sha256', required=True)
    for command in (bind, compare):
        command.add_argument('--source', type=Path, required=True)
        command.add_argument('--receipt', type=Path, required=True)
        command.add_argument('--expected-sha256', required=True)
        command.set_defaults(run=_historical_audit, issue=command is bind)
    for command in (make, check, bind, compare):
        command.add_argument('--directory', type=Path, required=True)
    args = parser.parse_args()
    args.run(args)


if __name__ == '__main__':
    main()
