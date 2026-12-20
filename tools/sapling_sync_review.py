"""Join four source-bound deliveries; cold review never runs a delivered probe."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib

import integrity
from lean_artifacts import module_files
from lean_header import private_imports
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
SCHEMA = 'zpoon.sapling-nu8-sync.v1'
AUDITS = ('Tests.V7PQDependencies', 'Tests.V7PQVM', 'Tests.V7PQSeparation', 'Tests.V7PQVectors',
          'Tests.HistoricalNu8RawProbe', 'Tests.V7BlockDependencies', 'Zcash.Runtime.Zip219Probe',
          'Tests.WireV7Shielded', 'Zcash.Meta.V7IntegrityAudit')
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


def _audit_inputs(root):
    # These are the Lake-built modules of the probes and private inspections,
    # not the independent mutation overlays or the Sapling actor build.
    for edge in private_imports(root / 'lean', AUDITS):
        module = edge.removeprefix('import all ')
        obj = Path(module.replace('.', '/') + '.olean')
        yield from module_files(obj).values()
        yield obj.with_suffix('.trace')


def _audit(directory, selected, seal):
    paths = {p.as_posix() for p in _audit_inputs(ROOT)}
    archive = directory / MODULES
    if seal:
        files = {p: ROOT / 'lean/.lake/build/lib/lean' / p for p in paths}
        record = dict(selected, roots=AUDITS, files={k: block.content(v) for k, v in files.items()})
        return transport.pack(archive, files, MANIFEST, encoded(record))
    with tempfile.TemporaryDirectory() as temp:
        modules = Path(temp).resolve() / 'modules'
        transport.unpack(archive, modules, MANIFEST, selected['auditManifestSha256'])
        _members(modules, paths | {MANIFEST})
        expected = {k: selected[k] for k in ('revision', 'sourceSha256', 'contractDigest')}
        record = load(modules / MANIFEST)
        require(equal(record, dict(expected, roots=AUDITS, files={p: block.content(modules / p) for p in paths})),
                'different private audit inventory')


def _selection(directory, revision, contract):
    selected = dict(revision=revision, sourceSha256=source_closure(ROOT), contractDigest=contract)
    require(integrity.read_contract(ROOT / 'requirements/current-contract.json')['digest'] == contract,
            'different trusted contract')
    for name in ('matrix.json', 'block.json', 'pq/delivery.json'):
        row = load(directory / name)
        for key, value in selected.items():
            require(row.get(key) == value, 'different ' + key + ': ' + name)
    descriptor = directory / 'block.json'
    require(equal(load(directory / 'block-export.json'),
                  dict(load(descriptor), descriptorSha256=digest(descriptor))), 'different block export')
    lock = tomllib.loads((ROOT / 'Cargo.lock').read_text())['package']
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
    selected = _selection(directory, args.revision, args.contract)
    audit = _audit(directory, selected, True)
    record = dict(selected, schema=SCHEMA, auditManifestSha256=audit, saplingManifestSha256=args.sapling_manifest,
                  zip219ManifestSha256=args.zip219_manifest,
                  files={name: block.content(directory / name) for name in sorted(FILES)})
    descriptor = directory / DESCRIPTOR
    with descriptor.open('xb') as stream:
        stream.write(encoded(record))
    print(digest(descriptor))


def verify(args):
    directory = args.directory.resolve(strict=True)
    _members(directory, FILES | {DESCRIPTOR})
    descriptor = directory / DESCRIPTOR
    require(digest(descriptor) == args.expected_sha256, 'wrong distribution descriptor')
    record = load(descriptor)
    require(record['schema'] == SCHEMA and set(record['files']) == FILES, 'wrong distribution selection')
    for name in sorted(FILES):
        require(equal(block.content(directory / name), record['files'][name]), 'changed distribution artifact: ' + name)
    selected = _selection(directory, record['revision'], record['contractDigest'])
    require(selected['sourceSha256'] == record['sourceSha256'], 'different trusted source')
    _audit(directory, record, False)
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
    for command in (make, check):
        command.add_argument('--directory', type=Path, required=True)
    args = parser.parse_args()
    args.run(args)


if __name__ == '__main__':
    main()
