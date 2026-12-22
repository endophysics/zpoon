#!/usr/bin/env python3
"""Package explicitly inventoried NU8 deployment evidence without running it.

The input contract is an externally reviewed JSON document, format
``nu8-deployment-selection-v1``. Its exact bytes are required again at verify
 time; neither a self-consistent archive nor a descriptor authenticates it.
See ``schema`` for a machine-readable example and command details.
"""
import argparse
import hashlib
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

from source_identity import vendor_content

LIMIT = 200_000_000
EXPANDED_LIMIT = 2_000_000_000
REPO = Path(__file__).resolve().parent.parent
HEX = re.compile(r"[0-9a-f]{64}\Z")
COMMIT = re.compile(r"(?:[0-9a-f]{40}|[0-9a-f]{64})\Z")
MAGICS = (b"\x7fELF", b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca", b"\xca\xfe\xba\xbf", b"\xbf\xba\xfe\xca", b"!<arch>\n", b"MZ", b"\0asm")
PRIVATE = re.compile(rb"-----BEGIN (?:[A-Z ]*PRIVATE KEY|OPENSSH PRIVATE KEY)-----|\bAKIA[0-9A-Z]{16}\b")
BINARY_SUFFIXES = {'.o', '.a', '.so', '.dylib', '.dll', '.exe', '.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig', '.bc', '.rlib', '.rmeta', '.pyc', '.class', '.wasm'}
BLOCKED = {'.git', '.lake', 'target', '__pycache__', 'node_modules'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def path_name(s):
    require(isinstance(s, str) and s and '\\' not in s and '\0' not in s, 'invalid path')
    p = PurePosixPath(s)
    require(not p.is_absolute() and str(p) == s and all(x not in ('.', '..') and x not in BLOCKED for x in p.parts), 'unsafe path: ' + s)
    return s


def digest(data):
    return hashlib.sha256(data).hexdigest()


def info(data):
    return {'bytes': len(data), 'sha256': digest(data)}


def file_info(path):
    with open(path, 'rb') as stream:
        return {'bytes': os.fstat(stream.fileno()).st_size, 'sha256': hashlib.file_digest(stream, 'sha256').hexdigest()}


def encoding(obj):
    return (json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True) + '\n').encode()


def record(row):
    require(isinstance(row, dict) and set(row) == {'bytes', 'sha256'} and type(row['bytes']) is int and row['bytes'] >= 0 and isinstance(row['sha256'], str) and HEX.fullmatch(row['sha256']), 'invalid hash/size record')
    return row


def regular(root, name):
    path_name(name)
    root = Path(root).resolve(strict=True)
    p = root
    for part in PurePosixPath(name).parts:
        p = p / part
        mode = p.lstat().st_mode
        require(not stat.S_ISLNK(mode), 'symlink forbidden: ' + name)
    require(stat.S_ISREG(p.stat().st_mode), 'not a regular file: ' + name)
    return p


def content_check(name, data):
    require(not data.startswith(MAGICS), 'native/binary artifact: ' + name)
    require(not any(name.endswith(s) for s in BINARY_SUFFIXES), 'compiled artifact: ' + name)
    require(not PRIVATE.search(data), 'private credential material: ' + name)


def unique_strings(value, label):
    require(isinstance(value, list) and all(isinstance(x, str) and x for x in value) and len(set(value)) == len(value), 'invalid ' + label)
    return value


def validate_spec(spec):
    require(isinstance(spec, dict) and set(spec) == {'format', 'revision', 'upstream', 'source_files', 'dependency', 'scopes', 'external', 'excluded_binaries', 'unavailable', 'sensitivity_review'}, 'selection fields')
    require(spec['format'] == 'nu8-deployment-selection-v1' and isinstance(spec['revision'], str) and COMMIT.fullmatch(spec['revision']), 'selection identity')
    require(isinstance(spec['upstream'], str) and spec['upstream'].startswith(('https://', 'ssh://')) and not any(c.isspace() for c in spec['upstream']), 'immutable upstream identity required')
    require(spec['sensitivity_review'] == 'reviewed; no real private keys, credentials or wallet material', 'sensitivity review required')
    source = unique_strings(spec['source_files'], 'source files')
    require(source, 'empty source selection')
    for name in source: path_name(name)
    dep = spec['dependency']
    require(isinstance(dep, dict) and set(dep) == {'path', 'pin', 'upstream'}, 'dependency fields')
    path_name(dep['path']); path_name(dep['pin'])
    require(dep['pin'] in source and isinstance(dep['upstream'], str) and dep['upstream'].startswith('https://'), 'dependency pin/upstream')
    scopes = spec['scopes']
    require(isinstance(scopes, dict) and scopes, 'empty scope selection')
    require(set(scopes) <= {'proofs', 'mutations', 'regressions', 'deployments', 'originals', 'run'}, 'unknown evidence scope')
    require('run' not in scopes or {'regressions', 'deployments'} <= set(scopes), 'run scope requires both positive scopes')
    for name, scope in scopes.items():
        require(isinstance(name, str) and re.fullmatch(r'[A-Za-z0-9_-]+', name), 'invalid scope name')
        require(isinstance(scope, dict) and set(scope) == {'root', 'manifest', 'manifest_identity', 'required', 'assertions', 'association'}, 'scope fields: ' + name)
        path_name(scope['root']); path_name(scope['manifest']); record(scope['manifest_identity'])
        required = unique_strings(scope['required'], 'required positives')
        require(required, 'scope must require positive evidence')
        for p in required: path_name(p)
        require(isinstance(scope['assertions'], list) and scope['assertions'], 'scope requires identity/positive assertions')
        for a in scope['assertions']:
            require(isinstance(a, dict) and set(a) == {'file', 'pointer', 'equals'} and a['file'] in required and isinstance(a['pointer'], str) and (a['pointer'] == '' or a['pointer'].startswith('/')), 'invalid assertion')
        require(isinstance(scope['association'], str) and scope['association'].strip(), 'scope association required')
    for key in ('external', 'excluded_binaries', 'unavailable'):
        require(isinstance(spec[key], list), 'invalid ' + key)
    for row in spec['external']:
        require(isinstance(row, dict) and set(row) == {'location', 'identity', 'reason'} and isinstance(row['location'], str) and row['location'] and isinstance(row['reason'], str) and row['reason'], 'external entry')
        record(row['identity'])
    for row in spec['excluded_binaries']:
        require(isinstance(row, dict) and set(row) == {'path', 'identity', 'architecture', 'run', 'reason'} and all(isinstance(row[k], str) and row[k] for k in ('architecture', 'run', 'reason')), 'excluded binary entry')
        path_name(row['path']); record(row['identity'])
    for row in spec['unavailable']:
        require(isinstance(row, dict) and set(row) == {'item', 'reason'} and all(isinstance(v, str) and v for v in row.values()), 'unavailable entry')
    return spec


def pointer(data, value):
    for part in value.split('/')[1:] if value else []:
        require(not re.search(r'~(?![01])', part), 'invalid JSON pointer escape')
        part = part.replace('~1', '/').replace('~0', '~')
        if isinstance(data, dict):
            require(part in data, 'missing assertion coordinate: ' + value)
            data = data[part]
        elif isinstance(data, list):
            require(re.fullmatch(r'0|[1-9][0-9]*', part) and int(part) < len(data), 'invalid assertion array coordinate: ' + value)
            data = data[int(part)]
        else:
            raise ValueError('missing assertion coordinate: ' + value)
    return data


def check_scope(scope, files, prefix):
    manifest_path = prefix + scope['manifest']
    require(manifest_path in files and info(files[manifest_path]) == scope['manifest_identity'], 'original scope manifest mismatch: ' + manifest_path)
    manifest = json.loads(files[manifest_path])
    require(isinstance(manifest, dict) and set(manifest) == {'format', 'files'} and manifest['format'] == 'nu8-deployment-scope-inventory-v1' and isinstance(manifest['files'], dict) and manifest['files'], 'invalid original scope inventory')
    require(scope['manifest'] not in manifest['files'], 'scope inventory cannot contain itself')
    for name, identity in manifest['files'].items():
        path_name(name); record(identity)
        require(prefix + name in files and info(files[prefix + name]) == identity, 'missing or altered scope file: ' + prefix + name)
    require(set(scope['required']) <= manifest['files'].keys(), 'missing required positive from original inventory')
    require({x for x in files if x.startswith(prefix)} == {manifest_path} | {prefix + x for x in manifest['files']}, 'scope contains unmanifested or omitted files')
    for assertion in scope['assertions']:
        actual = pointer(json.loads(files[prefix + assertion['file']]), assertion['pointer'])
        expected = assertion['equals']
        require(type(actual) is type(expected) and actual == expected, 'identity/positive assertion failed: ' + prefix + assertion['file'] + assertion['pointer'])


def check_families(spec, files):
    scopes = spec['scopes']
    if 'proofs' in scopes:
        for name in ('KernelAudit.lean', 'KernelAudit.log', 'inventory.json', 'Public.log', 'Stable0.log', 'Stable1.log'):
            require('evidence/proofs/' + name in files and files['evidence/proofs/' + name], 'missing proof audit: ' + name)
    if 'mutations' in scopes:
        summary_path = 'evidence/mutations/summary.json'
        require(summary_path in files, 'missing mutation summary')
        summary = json.loads(files[summary_path])
        require(isinstance(summary, dict) and isinstance(summary.get('runnerSha256'), str) and HEX.fullmatch(summary['runnerSha256']) and isinstance(summary.get('cases'), list) and summary['cases'], 'invalid mutation summary')
        ids = set()
        for case in summary['cases']:
            require(isinstance(case, dict) and isinstance(case.get('id'), str) and re.fullmatch(r'[A-Za-z0-9_-]+', case['id']) and case['id'] not in ids and isinstance(case.get('classification'), str) and case['classification'], 'invalid mutation case')
            ids.add(case['id'])
            result_path = 'evidence/mutations/' + case['id'] + '/result.json'
            require(result_path in files, 'missing mutation result: ' + case['id'])
            result = json.loads(files[result_path])
            require(isinstance(result, dict) and result.get('classification') == case['classification'], 'mutation result classification mismatch: ' + case['id'])
    if 'run' not in scopes:
        return
    key = 'evidence/run/identity.json'
    require(key in files, 'missing run identity')
    identity = json.loads(files[key])
    require(isinstance(identity, dict) and identity.get('revision') == spec['revision'], 'run revision mismatch')
    producers = identity.get('producers')
    require(isinstance(producers, dict) and producers, 'missing producers')
    for name, producer in producers.items():
        require(isinstance(name, str) and name and isinstance(producer, dict) and isinstance(producer.get('sha256'), str) and HEX.fullmatch(producer['sha256']) and isinstance(producer.get('arch'), str) and producer['arch'], 'invalid producer identity')
        require(any(row['identity']['sha256'] == producer['sha256'] and row['architecture'] == producer['arch'] for row in spec['excluded_binaries']), 'producer lacks matching excluded original binary: ' + name)
    positives = identity.get('positiveCases')
    require(isinstance(positives, list) and positives and all(isinstance(p, str) for p in positives) and len(positives) == len(set(positives)), 'missing positive case identities')
    represented = set()
    for name in positives:
        path_name(name)
        parts = PurePosixPath(name).parts
        require(len(parts) >= 2 and parts[0] in ('regressions', 'deployments') and 'evidence/' + name in files and files['evidence/' + name], 'missing named positive: ' + name)
        require('/'.join(parts[1:]) in scopes[parts[0]]['required'], 'positive must be a required case: ' + name)
        represented.add(parts[0])
    require(represented == {'regressions', 'deployments'}, 'positive cases must cover both scope families')
    sources = identity.get('sources')
    require(isinstance(sources, dict) and sources, 'missing source identities')
    for name, sha in sources.items():
        path_name(name)
        require(name.endswith('.lean') and isinstance(sha, str) and HEX.fullmatch(sha) and 'source/' + name in files and digest(files['source/' + name]) == sha, 'run source identity mismatch: ' + name)
    refs = identity.get('reference')
    require(isinstance(refs, dict) and refs, 'missing reference identities')
    for name, sha in refs.items():
        path_name(name)
        require(isinstance(sha, str) and HEX.fullmatch(sha) and 'evidence/' + name in files and digest(files['evidence/' + name]) == sha, 'run reference identity mismatch: ' + name)
    decision = 'source/decisions/modern-conformance.json'
    require(decision in files and isinstance(identity.get('decisionSha256'), str) and digest(files[decision]) == identity['decisionSha256'], 'run decision identity mismatch')


def source_files(spec):
    resolved = subprocess.check_output(['git', 'rev-parse', '--verify', spec['revision'] + '^{commit}'], cwd=REPO, text=True).strip()
    require(resolved == spec['revision'], 'revision is not an exact commit')
    with tempfile.TemporaryFile() as raw:
        subprocess.run(['git', 'archive', '--format=tar', resolved, '--', *spec['source_files']], cwd=REPO, stdout=raw, check=True)
        raw.seek(0)
        result = {}
        with tarfile.open(fileobj=raw, mode='r:') as tar:
            for m in tar:
                name = m.name.rstrip('/')
                path_name(name)
                if m.isdir(): continue
                require(m.isfile() and name in spec['source_files'] and name not in result, 'unexpected source archive member: ' + name)
                result[name] = tar.extractfile(m).read()
        require(set(result) == set(spec['source_files']), 'source file absent at selected revision')
        return result


def inventory(args):
    root = Path(args.root).resolve(strict=True)
    require(root.is_dir(), 'scope root must be a directory')
    output = Path(args.output).absolute()
    require(not output.exists(), 'inventory output already exists')
    rows = {}
    def onerror(exc):
        raise exc
    for base, directories, names in os.walk(root, followlinks=False, onerror=onerror):
        for name in sorted(directories):
            p = Path(base) / name
            require(not p.is_symlink(), 'scope contains a directory link: ' + str(p))
            path_name(p.relative_to(root).as_posix())
        for name in sorted(names):
            p = Path(base) / name
            if p == output:
                continue
            relative = path_name(p.relative_to(root).as_posix())
            rows[relative] = file_info(regular(root, relative))
    require(rows, 'scope must not be empty')
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open('xb') as f:
        f.write(encoding({'format': 'nu8-deployment-scope-inventory-v1', 'files': dict(sorted(rows.items()))}))
    print('inventoried', len(rows), 'files to', output)
    print('This is a snapshot, not authentication or proof that the original campaign was complete.')


def build(args):
    spec_bytes = Path(args.selection).read_bytes()
    spec = validate_spec(json.loads(spec_bytes))
    source = source_files(spec)
    dep = spec['dependency']
    pin = json.loads(source[dep['pin']])
    require(isinstance(pin, dict) and isinstance(pin.get('revision'), str) and COMMIT.fullmatch(pin['revision']) and type(pin.get('fileCount')) is int and isinstance(pin.get('contentSha256'), str) and HEX.fullmatch(pin['contentSha256']), 'invalid dependency pin')
    pinned_tree = subprocess.check_output(['git', 'rev-parse', '--verify', spec['revision'] + ':' + dep['path']], cwd=REPO, text=True).strip()
    require(pinned_tree == pin['revision'], 'dependency revision differs from selected source gitlink')
    count, sha = vendor_content(REPO / dep['path'])
    require((count, sha) == (pin['fileCount'], pin['contentSha256']), 'actual dependency content does not match archived pin')
    files = {'source/' + k: v for k, v in source.items()}
    evidence = Path(args.evidence).resolve(strict=True)
    mappings = {}
    for value in args.scope:
        name, sep, directory = value.partition('=')
        require(sep and name in spec['scopes'] and name not in mappings and directory, 'invalid --scope mapping')
        mappings[name] = Path(directory).resolve(strict=True)
    require(set(mappings) == set(spec['scopes']), 'provide --scope NAME=PATH for every selected scope')
    for name, scope in spec['scopes'].items():
        root = mappings[name]
        require(root.is_dir(), 'missing scope root: ' + name)
        manifest = regular(root, scope['manifest']).read_bytes()
        require(info(manifest) == scope['manifest_identity'], 'scope manifest identity mismatch: ' + name)
        inv = json.loads(manifest)
        require(isinstance(inv, dict) and isinstance(inv.get('files'), dict), 'invalid scope manifest')
        prefix = 'evidence/' + name + '/'
        files[prefix + scope['manifest']] = manifest
        for rel in inv['files']:
            files[prefix + path_name(rel)] = regular(root, rel).read_bytes()
        check_scope(scope, files, prefix)
    for row in spec['excluded_binaries']:
        require(file_info(regular(evidence, row['path'])) == row['identity'], 'excluded original binary identity mismatch: ' + row['path'])
    require(sum(len(data) for data in files.values()) <= EXPANDED_LIMIT, 'expanded selection exceeds reader limit; split into independent scopes')
    for name, data in files.items(): content_check(name, data)
    check_families(spec, files)
    manifest = {'format': 'nu8-deployment-delivery-v1', 'selection_sha256': digest(spec_bytes), 'revision': spec['revision'], 'upstream': spec['upstream'], 'dependency': {'upstream': dep['upstream'], 'pin': pin, 'verification': 'local content matched archived pin at packaging; dependency not included'}, 'scopes': spec['scopes'], 'external': spec['external'], 'excluded_binaries': spec['excluded_binaries'], 'unavailable': spec['unavailable'], 'files': {k: info(v) for k, v in sorted(files.items())}, 'limitations': ['Hashes are integrity checks, not authentication.', 'Original evidence is not re-executed; receipt claims and semantic completeness require independent review.', 'Secret detection is not exhaustive.']}
    files['manifest.json'] = encoding(manifest)
    output = Path(args.output).absolute()
    require(str(output).endswith('.tar.xz'), 'output must end in .tar.xz')
    descriptor = Path(str(output) + '.json')
    require(not output.exists() and not descriptor.exists(), 'output already exists')
    output.parent.mkdir(parents=True, exist_ok=True)
    try:
        with tarfile.open(output, 'x:xz', format=tarfile.PAX_FORMAT) as tar:
            for name, data in sorted(files.items()):
                entry = tarfile.TarInfo(name); entry.size = len(data); entry.mode = 0o644; entry.mtime = 0
                tar.addfile(entry, io.BytesIO(data))
        archive_identity = file_info(output)
        require(archive_identity['bytes'] <= LIMIT, 'archive exceeds 200000000 bytes; split into independent scopes')
        descriptor.write_bytes(encoding({'format': 'nu8-deployment-descriptor-v1', 'archive': output.name, 'identity': archive_identity, 'selection_sha256': digest(spec_bytes), 'revision': spec['revision']}))
    except BaseException:
        output.unlink(missing_ok=True); descriptor.unlink(missing_ok=True)
        raise
    print('built', output, descriptor)


def verify(args):
    spec_bytes = Path(args.selection).read_bytes()
    spec = validate_spec(json.loads(spec_bytes))
    desc = json.loads(Path(args.descriptor).read_bytes())
    archive_path = Path(args.archive)
    require(isinstance(desc, dict) and set(desc) == {'format', 'archive', 'identity', 'selection_sha256', 'revision'} and desc['format'] == 'nu8-deployment-descriptor-v1' and desc['archive'] == archive_path.name and desc['revision'] == spec['revision'] and desc['selection_sha256'] == digest(spec_bytes), 'descriptor identity mismatch')
    record(desc['identity'])
    require(archive_path.stat().st_size <= LIMIT and file_info(archive_path) == desc['identity'], 'archive identity mismatch')
    files = {}; total = 0
    with tarfile.open(archive_path, 'r:xz') as tar:
        for member in tar:
            name = path_name(member.name)
            require(member.isfile() and name not in files, 'unsafe or duplicate archive member: ' + name)
            total += member.size
            require(total <= EXPANDED_LIMIT, 'expanded archive exceeds limit')
            files[name] = tar.extractfile(member).read()
    require('manifest.json' in files, 'missing delivery manifest')
    manifest = json.loads(files.pop('manifest.json'))
    require(isinstance(manifest, dict) and set(manifest) == {'format', 'selection_sha256', 'revision', 'upstream', 'dependency', 'scopes', 'external', 'excluded_binaries', 'unavailable', 'files', 'limitations'}, 'delivery manifest fields')
    require(manifest['format'] == 'nu8-deployment-delivery-v1' and manifest['selection_sha256'] == digest(spec_bytes) and manifest['revision'] == spec['revision'] and manifest['upstream'] == spec['upstream'], 'delivery identity mismatch')
    for key in ('scopes', 'external', 'excluded_binaries', 'unavailable'):
        require(manifest[key] == spec[key], 'selection mismatch: ' + key)
    require(manifest['files'] == {k: info(v) for k, v in sorted(files.items())}, 'archive file inventory mismatch')
    require({k for k in files if k.startswith('source/')} == {'source/' + s for s in spec['source_files']}, 'source selection mismatch')
    require(all(k.startswith(('source/', 'evidence/')) for k in files), 'unknown archive path')
    for name, data in files.items(): content_check(name, data)
    pin = json.loads(files['source/' + spec['dependency']['pin']])
    require(manifest['dependency'] == {'upstream': spec['dependency']['upstream'], 'pin': pin, 'verification': 'local content matched archived pin at packaging; dependency not included'}, 'dependency identity mismatch')
    for name, scope in spec['scopes'].items(): check_scope(scope, files, 'evidence/' + name + '/')
    require(all(any(k.startswith('evidence/' + n + '/') for n in spec['scopes']) for k in files if k.startswith('evidence/')), 'unknown scope')
    check_families(spec, files)
    print('PASS: archive integrity, selected inventories and explicit JSON assertions; no code was executed.')
    print('Dependency content was checked by the producer, not by this reader; independently obtain and verify it.')
    print('Authenticate the selection and descriptor independently. This is not semantic campaign reconsumption.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    b = sub.add_parser('build')
    for key in ('selection', 'evidence', 'output'): b.add_argument('--' + key, required=True)
    b.add_argument('--scope', action='append', default=[], metavar='NAME=PATH')
    v = sub.add_parser('verify')
    for key in ('selection', 'archive', 'descriptor'): v.add_argument('--' + key, required=True)
    sub.add_parser('schema')
    inv = sub.add_parser('inventory')
    inv.add_argument('--root', required=True)
    inv.add_argument('--output', required=True)
    args = parser.parse_args()
    try:
        if args.command == 'build': build(args)
        elif args.command == 'verify': verify(args)
        elif args.command == 'inventory': inventory(args)
        else:
            print('Selection keys: format, revision, upstream, source_files, dependency, scopes, external, excluded_binaries, unavailable, sensitivity_review.')
            print('dependency: {path, pin, upstream}; archived pin is the existing vendor-zebra.json format.')
            print('scopes: {NAME: {root, manifest, manifest_identity, required, assertions, association}}.')
            print('Each original manifest: {"format":"nu8-deployment-scope-inventory-v1","files":{"relative/path":{"bytes":N,"sha256":"..."}}}; excludes itself. Pin its bytes in manifest_identity.')
            print('Assertions: [{"file":"required.json","pointer":"/case/id","equals":"expected"}]. Required positive files must be present in original inventory.')
            print('external entries: {location, identity, reason}; excluded_binaries: {path, identity, architecture, run, reason}; unavailable: {item, reason}. Identity is {bytes,sha256}.')
            print('inventory --root DIR --output DIR/SCOPE-INVENTORY.json snapshots a complete scope; independently authenticate its identity and coverage.')
            print('Provide each selected scope with --scope NAME=PATH. Excluded binary paths are relative to --evidence; source paths are relative to the selected Git revision.')
            print('Run scope requires regressions and deployments; run/identity.json binds revision, producers, positiveCases, sources, reference and decisionSha256. Proof scopes require the six audit files.')
            print('Preserve the independently reviewed selection and original inventory; verify never runs archive-supplied code.')
        return 0
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError, tarfile.TarError, json.JSONDecodeError) as exc:
        print('delivery error:', exc, file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
