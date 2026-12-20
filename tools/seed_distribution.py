#!/usr/bin/env python3
"""Build and independently verify the complete seed-backing release transport.

The verifier imports only its installed reader, never Python code from the release.
The archive SHA-256 must be obtained over an independent trusted channel.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import unicodedata

import review_transport as transport
import script_vm_capsule as capsule
import zip_source

PROTOCOL_COMMIT = 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'
PROTOCOL_MANIFEST = '333c535cacea6e1be8d41dfc6e711b88d18804d1f3b906bf9440dcfc64c957ea'

PRIOR_PIN = 'ca320e33036784ae52829da238be473963f918c6712d3ce35d60334b5fd34eb5'
OBJECTS = (
    '19ce53fb9e8aa4de4d407b954d5e3aaca03ec11b8ab43ee164b6f4be9e666be6',
    '23617114af08c3ed9a8e96cb63989b23564fd5d2950ff0cab67aa8890dfdb19a',
    '3a8a6e0c4efba9a6ae8a8afb3234a9b4ab24d8998d6461c97a98e06c1ae3320c',
    '635ed205310195dfe5d70eea5dce52c138e315fab289c90b1f61f7e79072308e',
    'd1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf',
    'fd431da2ab6a08c47fb8d921c56049487e95a7caa12fc7563e8ca638f05f8c62',
)
GATES = ('historical-seed-backing', 'historical-branch')
SCHEMA = 'zpoon.seed-distribution.v1'
INSTRUCTIONS = ('Verify this ordinary uncompressed tar using an independently installed current '
                'tools/seed_distribution.py and a separately authenticated archive SHA-256: '
                'python3 -B tools/seed_distribution.py verify --archive RELEASE.tar --sha256 PIN '
                '--work-dir FRESH_DIRECTORY. The installed reader and all its Python modules must '
                'match both sealed current source inventories. Python 3.13 or later and the system '
                'zstd program are required. No archived executable or reader is run. Prior receipts '
                'are retained historical identities, not new executions.')


def require(condition, message):
    transport.require(condition, message)


def canonical(value):
    return (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()


def info(path):
    transport.regular(path)
    return {'bytes': path.stat().st_size, 'sha256': transport.digest(path)}


def inventory(root):
    return {name: info(root / name) for name in sorted(transport.archive_files(root))}


def verify_prior(root):
    require(info(root / 'SHA256SUMS')['sha256'] == PRIOR_PIN, 'prior checksum pin mismatch')
    expected = {}
    for line in (root / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        match = re.fullmatch(r'([0-9a-f]{64})  \./(.+)', line)
        require(match is not None, 'invalid prior checksum row')
        name = transport.relative(match[2]).as_posix()
        require(name != 'SHA256SUMS' and name not in expected, 'duplicate prior checksum')
        expected[name] = match[1]
    actual = inventory(root)
    require(set(actual) == set(expected) | {'SHA256SUMS'}, 'prior inventory mismatch')
    for name, digest in expected.items():
        require(actual[name]['sha256'] == digest, 'prior checksum mismatch: ' + name)


def manifest_from_archive(path, gate):
    filename = capsule.FORMATS[gate][0]
    with tarfile.open(path, 'r:gz') as archive:
        members = [member for member in archive if member.name == filename]
        require(len(members) == 1 and members[0].isfile(), 'missing capsule manifest')
        with archive.extractfile(members[0]) as stream:
            data = stream.read()
    return hashlib.sha256(data).hexdigest()


def sums_bytes(contents, manifest_data):
    rows = {name: item['sha256'] for name, item in contents.items()}
    rows['distribution.json'] = hashlib.sha256(manifest_data).hexdigest()
    return ''.join(f'{digest}  ./{name}\n' for name, digest in sorted(rows.items())).encode()


def build(seed, branch, upstream, prior, records, output):
    for path in (seed, branch, upstream):
        transport.regular(path)
    verify_prior(prior)
    require(records.is_dir() and not records.is_symlink(), 'missing records directory')
    files = {'historical-seed-backing.tar.gz': seed, 'historical-branch.tar.gz': branch,
             'upstream.tar.zst': upstream}
    for prefix, root in (('prior', prior), ('records', records)):
        for name in sorted(transport.archive_files(root)):
            files[prefix + '/' + name] = root / name
    require(any(name.startswith('records/') for name in files), 'empty current records')
    contents = {name: info(path) for name, path in sorted(files.items())}
    manifest = {'schema': SCHEMA, 'contents': contents,
                'capsuleManifestSha256': {gate: manifest_from_archive(files[gate + '.tar.gz'], gate)
                                           for gate in GATES},
                'priorSHA256SUMS': PRIOR_PIN, 'instructions': INSTRUCTIONS}
    data = canonical(manifest)
    sums = sums_bytes(contents, data)
    with tarfile.open(output, 'x:', format=tarfile.PAX_FORMAT) as archive:
        for name, path in sorted(files.items()):
            header = tarfile.TarInfo(name)
            header.size = contents[name]['bytes']
            with path.open('rb') as stream:
                archive.addfile(header, stream)
        for name, payload in (('distribution.json', data), ('SHA256SUMS', sums)):
            header = tarfile.TarInfo(name)
            header.size = len(payload)
            archive.addfile(header, io.BytesIO(payload))
    return {'archive': str(output), 'sha256': transport.digest(output), 'bytes': output.stat().st_size}


def extract(package, root, *, upstream=False):
    """Only sources retain the executable marker. Defer links until all writes finish."""
    prefixes = ('vendor', 'atlas')
    seen, links = set(), []
    for member in package:
        name = member.name.rstrip('/')
        path = transport.relative(name)
        require(not upstream or path.parts[0] in prefixes,
                'unexpected archive path: ' + name)
        key = unicodedata.normalize('NFC', name).casefold()
        require(key not in seen and not member.islnk() and member.sparse is None,
                'duplicate or unsafe archive member: ' + name)
        seen.add(key)
        target = root / path
        if member.isdir():
            require(upstream, 'directory in distribution archive')
            target.mkdir(parents=True, exist_ok=True)
        elif member.isfile():
            require(not member.linkname and member.size >= 0, 'unsafe regular member: ' + name)
            target.parent.mkdir(parents=True, exist_ok=True)
            with package.extractfile(member) as source, target.open('xb') as dest:
                shutil.copyfileobj(source, dest)
                if upstream:
                    os.fchmod(dest.fileno(), 0o755 if member.mode & 0o111 else 0o644)
            require(target.stat().st_size == member.size, 'truncated archive member: ' + name)
        elif upstream and member.issym():
            link = member.linkname
            require(link and not link.startswith('/') and '\\' not in link and '\x00' not in link,
                    'unsafe upstream symlink')
            resolved = os.path.normpath(os.path.join(str(path.parent), link))
            require(not resolved.startswith('../') and resolved != '..' and
                    any(resolved == p or resolved.startswith(p + '/') for p in prefixes),
                    'escaping upstream symlink')
            links.append((target, link))
        else:
            raise ValueError('unsafe archive member: ' + name)
    for target, link in links:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(link)


def verify_layout(root):
    manifest_path = root / 'distribution.json'
    manifest = transport.load(manifest_path)
    require(set(manifest) == {'schema', 'contents', 'capsuleManifestSha256', 'priorSHA256SUMS', 'instructions'}
            and manifest['schema'] == SCHEMA and manifest['priorSHA256SUMS'] == PRIOR_PIN
            and manifest['instructions'] == INSTRUCTIONS, 'invalid distribution manifest')
    contents = manifest['contents']
    require(isinstance(contents, dict), 'invalid distribution contents')
    actual = inventory(root)
    require(set(actual) == set(contents) | {'distribution.json', 'SHA256SUMS'}, 'distribution membership mismatch')
    require({'historical-seed-backing.tar.gz', 'historical-branch.tar.gz', 'upstream.tar.zst'} <= set(contents)
            and any(x.startswith('prior/') for x in contents)
            and any(x.startswith('records/') for x in contents)
            and all(x in GATE_ARCHIVES or x == 'upstream.tar.zst' or x.startswith(('prior/', 'records/'))
                    for x in contents), 'invalid distribution layout')
    for name, expected in contents.items():
        require(actual[name] == expected, 'distribution content mismatch: ' + name)
    require((root / 'SHA256SUMS').read_bytes() == sums_bytes(contents, manifest_path.read_bytes()),
            'distribution checksums mismatch')
    require(set(manifest['capsuleManifestSha256']) == set(GATES) and
            all(re.fullmatch('[0-9a-f]{64}', pin) for pin in manifest['capsuleManifestSha256'].values()),
            'invalid capsule manifest pins')
    verify_prior(root / 'prior')
    return manifest


GATE_ARCHIVES = {gate + '.tar.gz' for gate in GATES}


def restore_upstream(archive, destination):
    """Materialize an upstream tar stream; validate the entire pinned ZIP package."""
    destination.mkdir()
    extract(archive, destination, upstream=True)
    package = destination / 'atlas/source'
    require(all(p.is_dir() and not p.is_symlink() for p in
                (destination / 'vendor', destination / 'vendor/zebra', destination / 'atlas', package)),
            'missing upstream source trees')
    rows = zip_source.check(package)
    lock = transport.load(package / 'source.lock.json')
    require(lock['repository'] == zip_source.REPOSITORY and lock['commit'] == PROTOCOL_COMMIT,
            'unexpected protocol source selection')
    require(transport.digest(package / 'source-manifest.json') == PROTOCOL_MANIFEST,
            'unexpected pinned protocol manifest')
    return {'commit': lock['commit'], 'manifestSha256': PROTOCOL_MANIFEST,
            'lockSha256': transport.digest(package / 'source.lock.json'), 'fileCount': len(rows),
            'executables': sum(row['mode'] == '100755' for row in rows.values())}


def unpack_upstream(archive, destination):
    process = subprocess.Popen(['zstd', '-d', '-c', str(archive)], stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=process.stdout, mode='r|') as package:
            protocol = restore_upstream(package, destination)
        while process.stdout.read(1024 * 1024):
            pass
    except BaseException:
        process.kill()
        process.wait()
        raise
    finally:
        process.stdout.close()
    require(process.wait() == 0, 'upstream decompression failed')
    return protocol


def check_required(root, gate):
    manifest = transport.load(root / capsule.FORMATS[gate][0])
    basenames = ('historical-canopy-reference', 'historical_branch_probe', 'blake2b256-batch',
                 'python', 'lean', 'sha256-batch')
    for digest, basename in zip(OBJECTS, basenames):
        role = 'objects/' + digest
        require(role in manifest['roles'] and manifest['roles'][role]['sha256'] == digest,
                'missing required original object role: ' + role)
        require(any(mapped == role and (Path(original).name.startswith('python') if basename == 'python'
                                      else Path(original).name == basename)
                    for original, mapped in manifest['originalPaths'].items()),
                'missing required original path mapping: ' + role)
    if gate == 'historical-branch':
        role = 'output/native/historical-canopy-reference'
        require(role in manifest['roles'] and manifest['roles'][role]['sha256'] == OBJECTS[0],
                'missing required native copy role')


def expect_failure(label, expected, operation):
    try:
        operation()
    except ValueError as error:
        require(expected in str(error), f'{label} failed at wrong stage: {error}')
        return {'control': label, 'refused': True, 'stage': expected}
    raise ValueError(label + ' unexpectedly accepted')


def without(path, backup, operation):
    require(not backup.exists() and not backup.is_symlink(), 'control backup already exists')
    path.rename(backup)
    try:
        return operation()
    finally:
        backup.rename(path)


def verify_capsule(root, gate, pin, vendor, installed):
    """An earlier campaign needs its exact independently installed Python closure."""
    if installed is None:
        return capsule.verify(root, pin, vendor, name=gate)
    require(installed.is_dir() and installed.resolve() == installed and
            not installed.is_relative_to(root.parent), 'use a separate installed capsule reader')
    transport.select_checker(root / 'source', installed)
    for path in installed.iterdir():
        require(path.suffix == '.py', 'unexpected installed reader member')
        transport.regular(path)
    # Isolate imports from the current verifier, user site, PYTHONPATH and cwd.
    result = subprocess.check_output([
        sys.executable, '-B', '-E', '-s', '-S', str(installed / 'script_vm_capsule.py'),
        '--gate', gate, 'verify', '--issued-root', str(root), '--manifest-sha256', pin,
        '--vendor', str(vendor)], cwd=installed)
    return json.loads(result, object_pairs_hook=transport.unique)


def verify(archive, sha256, work_dir, *, capsule_reader=None):
    require(re.fullmatch('[0-9a-f]{64}', sha256) is not None, 'invalid external archive pin')
    transport.regular(archive)
    require(transport.digest(archive) == sha256, 'archive pin mismatch')
    require(not work_dir.exists() and not work_dir.is_symlink(), 'work directory must be fresh')
    work_dir.mkdir()
    layout = work_dir / 'distribution'
    layout.mkdir()
    with tarfile.open(archive, 'r:') as package:
        extract(package, layout)
    manifest = verify_layout(layout)
    controls = []
    manifest_path = layout / 'distribution.json'
    original = manifest_path.read_bytes()
    try:
        stale = transport.load(manifest_path)
        stale['contents']['upstream.tar.zst']['bytes'] += 1
        manifest_path.write_bytes(canonical(stale))
        controls.append(expect_failure('stale distribution manifest', 'distribution content mismatch',
                                       lambda: verify_layout(layout)))
    finally:
        manifest_path.write_bytes(original)
    upstream = work_dir / 'upstream'
    protocol = unpack_upstream(layout / 'upstream.tar.zst', upstream)
    vendor = upstream / 'vendor/zebra'
    roots = {}
    for gate in GATES:
        root = work_dir / gate
        pin = manifest['capsuleManifestSha256'][gate]
        transport.unpack(layout / (gate + '.tar.gz'), root, capsule.FORMATS[gate][0], pin)
        check_required(root, gate)
        roots[gate] = root
    selected = [transport.load(roots[gate] / capsule.FORMATS[gate][0]) for gate in GATES]
    require(all(selected[0][field] == selected[1][field]
                for field in ('sourceSha256', 'contractDigest', 'externalVendor')),
            'current capsules use different source, contract or Zebra identities')
    branch = roots['historical-branch']
    branch_pin = manifest['capsuleManifestSha256']['historical-branch']
    branch_verify = lambda: capsule.verify(branch, branch_pin, vendor, name='historical-branch')
    for label, role in (('missing original object', 'objects/' + OBJECTS[0]),
                        ('missing native copy', 'output/native/historical-canopy-reference')):
        controls.append(without(branch / role, work_dir / 'control-backup', lambda label=label: expect_failure(
            label, 'capsule member mismatch', branch_verify)))
    controls.append(without(vendor, work_dir / 'control-backup', lambda: expect_failure(
        'missing external vendor', 'unavailable external Zebra', branch_verify)))
    seed = roots['historical-seed-backing']
    def seed_verify():
        return capsule.verify(seed, manifest['capsuleManifestSha256']['historical-seed-backing'],
                              vendor, name='historical-seed-backing')
    pristine = seed / 'output/mutations/pristine/lean/Tests/SeedMutationWitness.lean'
    controls.append(without(pristine, work_dir / 'control-backup', lambda: expect_failure(
        'missing pristine witness', 'capsule member mismatch', seed_verify)))
    session = 'output/mutations/session-nu7-seed-double-credit-history/output.jsonl'
    with (seed / session).open('r+b', buffering=0) as stream:
        first = stream.read(1)
        try:
            stream.seek(0)
            stream.write(bytes([first[0] ^ 1]))
            controls.append(expect_failure('substituted installation session', 'bad dependency: ' + session,
                                           seed_verify))
        finally:
            stream.seek(0)
            stream.write(first)
    results = {gate: verify_capsule(roots[gate], gate, manifest['capsuleManifestSha256'][gate],
                                    vendor, capsule_reader) for gate in GATES}
    for gate, result in results.items():
        deps = transport.load(roots[gate] / 'output/dependencies.json')
        require(deps['protocol']['sha256'] == protocol['lockSha256'], 'foreign protocol source lock')
        require(result['gate'] == gate and result['manifestSha256'] == manifest['capsuleManifestSha256'][gate]
                and result['sourceSha256'] == selected[0]['sourceSha256']
                and result['contractDigest'] == selected[0]['contractDigest'], 'foreign capsule verification')
    return {'schema': 'zpoon.seed-distribution.receipt.v2', 'archiveSha256': sha256, 'protocol': protocol,
            'distributionReaderSha256': transport.digest(Path(__file__)),
            'distributionManifestSha256': transport.digest(manifest_path), 'priorSHA256SUMS': PRIOR_PIN,
            'controls': controls, 'verifications': results, 'vendor': selected[0]['externalVendor'],
            'capsuleManifestSha256': manifest['capsuleManifestSha256'],
            'roleCounts': {gate: len(item['roles']) for gate, item in zip(GATES, selected)},
            'originalObjects': OBJECTS, 'distributionFiles': len(manifest['contents']) + 2}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    make = commands.add_parser('build')
    for option in ('seed', 'branch', 'upstream', 'prior', 'records', 'output'):
        make.add_argument('--' + option, type=Path, required=True)
    check = commands.add_parser('verify')
    check.add_argument('--archive', type=Path, required=True)
    check.add_argument('--sha256', required=True)
    check.add_argument('--work-dir', type=Path, required=True)
    check.add_argument('--capsule-reader', type=Path,
                       help='separately installed, source-only tools directory matching the sealed campaigns')
    args = parser.parse_args()
    if args.command == 'build':
        result = build(args.seed.absolute(), args.branch.absolute(), args.upstream.absolute(),
                       args.prior.absolute(), args.records.absolute(), args.output.absolute())
    else:
        result = verify(args.archive.absolute(), args.sha256, args.work_dir.absolute(),
                        capsule_reader=args.capsule_reader.absolute() if args.capsule_reader else None)
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
