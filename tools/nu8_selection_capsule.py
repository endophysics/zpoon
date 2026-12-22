#!/usr/bin/env python3
"""Create and inspect a detached NU8 selection review transport.

The adjacent .json descriptor must be authenticated independently. The trusted
reader is imported from this installation, never from the extracted archive.
This tool checks transport and delegates semantic claims to that reader; it
neither executes bundled programs nor replays the original native executions.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import tempfile
import unicodedata

BASE = '75404318eab64c85271086f1cf1ec5c98d63f31b'
LIMIT = 200_000_000
EXPANDED_LIMIT = 2_000_000_000
ROOT = Path(__file__).resolve().parent.parent
FORMAT = 'nu8-selection-transport-v1'
# Strong executable signatures are searched at every offset, not just at the
# filename or first byte. PE's short MZ signature is only meaningful at offset 0.
NATIVE = (b'\x7fELF', b'\xfe\xed\xfa\xce', b'\xce\xfa\xed\xfe',
          b'\xfe\xed\xfa\xcf', b'\xcf\xfa\xed\xfe', b'\xca\xfe\xba\xbe',
          b'\xbe\xba\xfe\xca', b'\xca\xfe\xba\xbf', b'\xbf\xba\xfe\xca',
          b'!<arch>\n', b'\x00asm')
OPAQUE = (b'\xfd7zXZ\x00', b'\x1f\x8b\x08', b'PK\x03\x04', b'PK\x05\x06',
          b'7z\xbc\xaf\x27\x1c', b'Rar!\x1a\x07', b'\x28\xb5\x2f\xfd')
PRIVATE = re.compile(rb'-----BEGIN (?:[A-Z ]*PRIVATE KEY|OPENSSH PRIVATE KEY)-----')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def relative(name):
    require(isinstance(name, str) and name and '\\' not in name and '\x00' not in name
            and ':' not in name, 'invalid path')
    p = PurePosixPath(name)
    require(not p.is_absolute() and str(p) == name and all(x not in ('.', '..') for x in p.parts),
            'noncanonical or escaping path: ' + name)
    return p


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'duplicate JSON key: ' + key)
        result[key] = value
    return result


def load(data):
    return json.loads(data, object_pairs_hook=unique)


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + '\n').encode()


def file_info(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return {'bytes': path.stat().st_size, 'sha256': h.hexdigest()}


def content_kind(path):
    """Classify opaque and native content even under misleading extensions."""
    tail = b''
    offset = 0
    with path.open('rb') as f:
        while data := f.read(1024 * 1024):
            joined = tail + data
            if any(m in joined for m in NATIVE) or (offset == 0 and data.startswith(b'MZ')):
                return 'native binary'
            if any(m in joined for m in OPAQUE) or re.search(rb'\x42\x5a\x68[1-9]\x31\x41\x59\x26\x53\x59', joined):
                return 'opaque archive'
            if offset == 0 and len(data) >= 262 and data[257:262] == b'ustar':
                return 'opaque archive'
            if PRIVATE.search(joined):
                return 'private key'
            tail = joined[-128:]
            offset += len(data)
    return None


def contained(root, name):
    path = root
    for part in relative(name).parts:
        path = path / part
        mode = path.lstat().st_mode
        require(not stat.S_ISLNK(mode), 'link forbidden: ' + name)
    require(stat.S_ISREG(path.stat().st_mode) and path.stat().st_nlink == 1,
            'not an independent regular file: ' + name)
    return path


def git(root, *args):
    return subprocess.check_output(['git', *args], cwd=root)


def source_selection(root, base=BASE):
    head = git(root, 'rev-parse', '--verify', 'HEAD^{commit}').decode().strip()
    require(git(root, 'merge-base', '--is-ancestor', base, head) == b'', 'baseline not ancestor')
    require(not git(root, 'status', '--porcelain=v1', '--untracked-files=all', '--ignore-submodules=all'),
            'source worktree must be clean, including untracked files')
    entries = git(root, 'ls-tree', '-rz', '--full-tree', head).split(b'\0')
    files, excluded, gitlinks, source_objects = {}, [], [], {}
    for entry in filter(None, entries):
        header, rawname = entry.split(b'\t', 1)
        mode, kind, oid = header.decode('ascii').split(' ')
        name = rawname.decode('utf-8')
        relative(name)
        if kind == 'commit' and mode == '160000':
            gitlinks.append({'path': name, 'revision': oid})
            continue
        require(kind == 'blob' and mode in ('100644', '100755'), 'source link or special file: ' + name)
        path = contained(root, name)
        # Verify the actual checkout bytes, independently of Git's stat cache.
        blob = hashlib.sha1()
        blob.update(('blob %d\0' % path.stat().st_size).encode())
        with path.open('rb') as f:
            for block in iter(lambda: f.read(1024 * 1024), b''):
                blob.update(block)
        require(blob.hexdigest() == oid, 'source differs from HEAD: ' + name)
        classification = content_kind(path)
        if classification:
            require(classification != 'private key', 'private key in source: ' + name)
            excluded.append({'path': name, 'reason': classification, 'git_blob': oid,
                             'location': 'git:' + head + ':' + name, **file_info(path)})
        else:
            files['source/' + name] = path
            source_objects[name] = {'mode': mode, 'git_blob': oid}
    delta = git(root, 'diff', '--binary', '--full-index', base, head, '--')
    return head, files, excluded, gitlinks, delta, source_objects


def evidence_selection(root):
    require(root.is_dir() and not root.is_symlink(), 'evidence must be a directory')
    files, excluded = {}, []
    for base, dirs, names in os.walk(root, followlinks=False):
        for name in dirs:
            require(not (Path(base) / name).is_symlink(), 'evidence link forbidden')
        for name in names:
            path = Path(base) / name
            rel = path.relative_to(root).as_posix()
            path = contained(root, rel)
            kind = content_kind(path)
            require(kind not in ('opaque archive', 'private key'), f'{kind} forbidden: {rel}')
            if kind:
                excluded.append({'path': rel, 'reason': kind, **file_info(path),
                                 'target': 'see original observations; not inferred by transport'})
            else:
                files['evidence/' + rel] = path
    return files, excluded


def tar_add(tar, name, stream, size):
    relative(name)
    header = tarfile.TarInfo(name)
    header.size, header.mode, header.mtime = size, 0o644, 0
    tar.addfile(header, stream)


def pack(output, evidence, root=ROOT, base=BASE):
    output = Path(output).absolute()
    descriptor = Path(str(output) + '.json')
    require(str(output).endswith('.tar.xz'), 'archive must end in .tar.xz')
    require(not output.exists() and not descriptor.exists(), 'archive or descriptor already exists')
    head, files, source_excluded, gitlinks, delta, source_objects = source_selection(root, base)
    evidence_files, evidence_excluded = evidence_selection(Path(evidence).absolute())
    files.update(evidence_files)
    require(evidence_files, 'empty evidence selection')
    inventory = {name: file_info(path) for name, path in sorted(files.items())}
    inventory['baseline.diff'] = {'bytes': len(delta), 'sha256': hashlib.sha256(delta).hexdigest()}
    pin_path = root / 'requirements/vendor-zebra.json'
    pin = load(pin_path.read_bytes()) if pin_path.exists() else None
    external = [{'path': link['path'], 'revision': link['revision'],
                 'location': 'https://github.com/ZcashFoundation/zebra.git' if link['path'] == 'vendor/zebra' else 'git submodule',
                 'content_identity': pin if link['path'] == 'vendor/zebra' else None,
                 'status': 'external; content not verified by transport'} for link in gitlinks]
    manifest = {'format': FORMAT, 'base': base, 'head': head, 'files': inventory,
                'source_objects': source_objects,
                'excluded_source': source_excluded, 'excluded_evidence': evidence_excluded,
                'external': external,
                'scope': 'Original observations are retained, not rerun. Excluded and external content is not verified.',
                'authentication': 'Authenticate the external descriptor independently.'}
    manifest_bytes = encoded(manifest)
    output.parent.mkdir(parents=True, exist_ok=True)
    try:
        with tarfile.open(output, 'x:xz', preset=6, format=tarfile.PAX_FORMAT) as tar:
            for name, path in sorted(files.items()):
                with path.open('rb') as f:
                    tar_add(tar, name, f, inventory[name]['bytes'])
            tar_add(tar, 'baseline.diff', io.BytesIO(delta), len(delta))
            tar_add(tar, 'manifest.json', io.BytesIO(manifest_bytes), len(manifest_bytes))
        info = file_info(output)
        require(info['bytes'] <= LIMIT, 'compressed size exceeds 200000000 bytes')
        descriptor.write_bytes(encoded({'format': FORMAT, 'archive': output.name, **info,
                                        'manifest_sha256': hashlib.sha256(manifest_bytes).hexdigest(),
                                        'base': base, 'head': head}))
    except BaseException:
        output.unlink(missing_ok=True)
        descriptor.unlink(missing_ok=True)
        raise
    return manifest


def extract(archive, destination):
    archive = Path(archive).absolute()
    desc = load(Path(str(archive) + '.json').read_bytes())
    require(desc.get('format') == FORMAT and desc.get('archive') == archive.name, 'descriptor identity')
    info = file_info(archive)
    require(info['bytes'] <= LIMIT and all(desc.get(k) == v for k, v in info.items()), 'archive digest or size')
    seen, inventory, total = set(), {}, 0
    with tarfile.open(archive, 'r:xz') as tar:
        for member in tar:
            name = member.name
            relative(name)
            key = unicodedata.normalize('NFC', name).casefold()
            require(key not in seen and member.type in (tarfile.REGTYPE, tarfile.AREGTYPE)
                    and not member.linkname and member.sparse is None and member.size >= 0,
                    'duplicate or unsafe archive member: ' + name)
            require(name in ('manifest.json', 'baseline.diff') or name.startswith(('source/', 'evidence/')),
                    'unexpected member: ' + name)
            seen.add(key)
            total += member.size
            require(total <= EXPANDED_LIMIT, 'expanded size limit')
            dest = destination.joinpath(*PurePosixPath(name).parts)
            dest.parent.mkdir(parents=True, exist_ok=True)
            h = hashlib.sha256()
            with tar.extractfile(member) as src, dest.open('xb') as out:
                remaining = member.size
                while remaining:
                    chunk = src.read(min(1024 * 1024, remaining))
                    require(chunk, 'truncated member: ' + name)
                    out.write(chunk)
                    h.update(chunk)
                    remaining -= len(chunk)
            inventory[name] = {'bytes': member.size, 'sha256': h.hexdigest()}
    require('manifest.json' in inventory, 'missing manifest')
    require(inventory.pop('manifest.json')['sha256'] == desc.get('manifest_sha256'), 'manifest digest')
    manifest = load((destination / 'manifest.json').read_bytes())
    require(manifest.get('format') == FORMAT and manifest.get('base') == desc.get('base')
            and manifest.get('head') == desc.get('head'), 'manifest identity')
    require(inventory == manifest.get('files'), 'member inventory mismatch')
    require(any(n.startswith('source/') for n in inventory) and any(n.startswith('evidence/') for n in inventory),
            'source or evidence missing')
    objects = manifest.get('source_objects')
    require(isinstance(objects, dict) and set(objects) == {
        n.removeprefix('source/') for n in inventory if n.startswith('source/')
    }, 'source object inventory mismatch')
    for name, metadata in objects.items():
        require(isinstance(metadata, dict) and metadata.get('mode') in ('100644', '100755'),
                'invalid source mode: ' + name)
        path = destination / 'source' / name
        blob = hashlib.sha1()
        blob.update(('blob %d\0' % path.stat().st_size).encode())
        with path.open('rb') as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                blob.update(chunk)
        require(blob.hexdigest() == metadata.get('git_blob'), 'source blob mismatch: ' + name)
    for name in inventory:
        kind = content_kind(destination / name)
        require(kind is None, f'{kind} forbidden: {name}')
    return manifest


def run_reader(archive, challenge=False):
    # Import from the trusted installation only; do not add extracted paths to sys.path.
    reader = importlib.import_module('nu8_selection_reader')
    with tempfile.TemporaryDirectory(prefix='nu8-selection-detached-') as temp:
        root = Path(temp)
        manifest = extract(archive, root)
        require(reader.read(root / 'evidence/commands.json')['workerSource'] == manifest['head'],
                'worker checkpoint differs from archived source')
        result = reader.verify(root / 'evidence', root / 'source')
        require(isinstance(result, dict), 'trusted reader returned invalid verification report')
        report = {'transport': 'verified; authenticate descriptor independently', 'head': manifest['head'],
                  'verification': result}
        if challenge:
            result = reader.challenges(root / 'evidence', root / 'source')
            require(isinstance(result, dict), 'trusted reader returned invalid challenge report')
            report['challenges'] = result
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument('--pack', metavar='FILE')
    modes.add_argument('--verify', metavar='FILE')
    modes.add_argument('--challenge', metavar='FILE')
    parser.add_argument('--evidence', metavar='DIR')
    args = parser.parse_args()
    try:
        if args.pack:
            require(args.evidence is not None, '--pack requires --evidence')
            manifest = pack(args.pack, args.evidence)
            # Pack is itself verified after a fresh detached extraction.
            try:
                report = run_reader(args.pack)
            except BaseException:
                Path(args.pack).unlink(missing_ok=True)
                Path(str(args.pack) + '.json').unlink(missing_ok=True)
                raise
            report['excluded_source'] = manifest['excluded_source']
            report['excluded_evidence'] = manifest['excluded_evidence']
            report['external'] = manifest['external']
        else:
            require(args.evidence is None, '--evidence is only valid with --pack')
            report = run_reader(args.verify or args.challenge, bool(args.challenge))
        print(json.dumps(report, sort_keys=True, indent=2))
        return 0
    except (ValueError, OSError, subprocess.SubprocessError, tarfile.TarError, ImportError, json.JSONDecodeError) as exc:
        print('capsule error:', exc, file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
