#!/usr/bin/env python3
"""Seal or independently reconsume the NU8 economics evidence capsule.

The sidecar is an external transport anchor, not a signature. Verification checks
retained observations; it does not rerun Lean, native code, or establish that a
reported execution actually occurred. Execute this reader from a trusted copy.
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
import tarfile
import tempfile
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
BASE = '1863e37248a3cc616461d323100214fa8e52380d'
SCHEMA = 'zpoon.nu8-economics.capsule.v1'
EVIDENCE_SCHEMA = 'zpoon.nu8-economics.evidence.v1'
MANIFEST = 'capsule.json'
LIMIT = 200_000_000
EXPANDED_LIMIT = 1_000_000_000
HEX40 = re.compile(r'[0-9a-f]{40}\Z')
HEX64 = re.compile(r'[0-9a-f]{64}\Z')
EXCLUDED_BLOBS = {
    'fixtures/historical/note-tree-traces.json.gz': '3601ceee3c40069e6902a028a6b8fced1d022188',
    'atlas/source/zcash-zips-source/protocol/incremental_merkle.odg': '8040cc4ac4a7f58eb1653e41498cd932e89d70c8',
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'duplicate JSON key: ' + key)
        result[key] = value
    return result


def loads(data):
    return json.loads(data, object_pairs_hook=unique)


def encode(data):
    return (json.dumps(data, sort_keys=True, indent=2, ensure_ascii=True) + '\n').encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def object_id(kind, data):
    return hashlib.sha1(kind.encode() + b' ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def path_ok(name):
    require(isinstance(name, str) and name and '\\' not in name and ':' not in name and '\0' not in name,
            'invalid path')
    p = PurePosixPath(name)
    require(p.parts and not p.is_absolute() and p.as_posix() == name and
            all(x not in ('.', '..') for x in p.parts),
            'unsafe path: ' + name)
    return name


def forbidden(data):
    # Reject machine-code containers for every architecture, including universal
    # Mach-O and static libraries. Reject opaque compressed archives as well: an
    # architecture check on their outer header would otherwise be misleading.
    magics = (b'\x7fELF', b'MZ', b'!<arch>\n', b'!<thin>\n', b'PK\x03\x04',
              b'\xfd7zXZ\x00', b'\x1f\x8b', b'BZh', b'7z\xbc\xaf\x27\x1c',
              b'\xfe\xed\xfa\xce', b'\xce\xfa\xed\xfe', b'\xfe\xed\xfa\xcf', b'\xcf\xfa\xed\xfe',
              b'\xca\xfe\xba\xbe', b'\xbe\xba\xfe\xca', b'\xca\xfe\xba\xbf', b'\xbf\xba\xfe\xca')
    return data.startswith(magics) or (len(data) > 262 and data[257:262] == b'ustar')


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def tree(commit):
    rows = []
    for entry in git('ls-tree', '-rz', '--full-tree', commit).split(b'\0'):
        if not entry:
            continue
        head, name = entry.split(b'\t', 1)
        mode, kind, oid = head.decode('ascii').split(' ')
        name = path_ok(name.decode('utf-8'))
        require((mode, kind) in (('100644', 'blob'), ('100755', 'blob'), ('160000', 'commit')),
                'unsupported tracked file mode: ' + name)
        rows.append({'path': name, 'mode': mode, 'oid': oid})
    return rows


def tree_id(rows):
    root = {}
    for row in rows:
        name = path_ok(row['path'])
        require(row['mode'] in ('100644', '100755', '160000') and HEX40.fullmatch(row['oid']),
                'invalid tree row')
        node = root
        parts = name.split('/')
        for part in parts[:-1]:
            node = node.setdefault(part, {})
            require(isinstance(node, dict), 'tree file/directory collision')
        require(parts[-1] not in node, 'duplicate tree path')
        node[parts[-1]] = (row['mode'], row['oid'])

    def build(node):
        entries = []
        for name, value in node.items():
            if isinstance(value, dict):
                mode, oid, key = '40000', build(value), (name + '/').encode()
            else:
                mode, oid = value
                key = name.encode()
            entries.append((key, mode.encode() + b' ' + name.encode() + b'\0' + bytes.fromhex(oid)))
        return object_id('tree', b''.join(value for _, value in sorted(entries)))
    return build(root)


def commit_tree(content, expected):
    require(object_id('commit', content) == expected, 'commit object identity mismatch')
    first = content.split(b'\n', 1)[0]
    require(first.startswith(b'tree ') and HEX40.fullmatch(first[5:].decode('ascii')), 'bad commit tree')
    return first[5:].decode('ascii')


def regular(path):
    st = path.lstat()
    require(stat.S_ISREG(st.st_mode) and st.st_nlink == 1 and path.resolve() == path.absolute(),
            'nonregular or indirect file: ' + str(path))
    return path.read_bytes()


def record_files():
    status = git('status', '--porcelain=v1', '-z', '--untracked-files=all').split(b'\0')
    for item in status:
        if not item:
            continue
        name = item[3:].decode('utf-8')
        require(name.startswith('artifacts/nu8-economics/'), 'worktree is not clean: ' + name)
    head = git('rev-parse', 'HEAD').decode().strip()
    require(HEX40.fullmatch(head) is not None, 'invalid HEAD')
    base, current = tree(BASE), tree(head)
    files = {'source/HEAD.commit': git('cat-file', 'commit', head),
             'source/BASE.commit': git('cat-file', 'commit', BASE),
             'source/delta.patch': git('diff', '--binary', '--no-renames', BASE, head, '--')}
    excluded = []
    for row in current:
        name, mode = row['path'], row['mode']
        if mode == '160000':
            excluded.append({'path': name, 'oid': row['oid'], 'reason': 'external git submodule'})
            continue
        data = regular(ROOT / name)
        require(object_id('blob', data) == row['oid'], 'source differs from HEAD: ' + name)
        if forbidden(data):
            require(EXCLUDED_BLOBS.get(name) == row['oid'], 'unreviewed excluded source: ' + name)
            excluded.append({'path': name, 'oid': row['oid'], 'reason': 'binary or opaque archive excluded'})
        else:
            files['source/current/' + name] = data
    old = {r['path']: r for r in base}
    new = {r['path']: r for r in current}
    for name in sorted(old.keys() | new.keys()):
        a, b = old.get(name), new.get(name)
        if a == b or a is None or a['mode'] == '160000':
            continue
        data = git('cat-file', 'blob', a['oid'])
        require(not forbidden(data), 'cannot transport changed excluded base file: ' + name)
        files['source/base-changed/' + name] = data
    directory = ROOT / 'artifacts/nu8-economics'
    require(directory.is_dir() and directory.resolve() == directory.absolute(), 'missing evidence directory')
    for path in directory.rglob('*'):
        require(not path.is_symlink(), 'evidence contains a symlink: ' + str(path))
        if path.is_dir():
            continue
        name = path_ok(path.relative_to(directory).as_posix())
        data = regular(path)
        require(not forbidden(data), 'binary or opaque evidence archive: ' + name)
        files['evidence/' + name] = data
    return files, {'head': head, 'base': BASE, 'currentTree': current, 'baseTree': base,
                   'excluded': excluded}


def verify_delta(files, source):
    old = {r['path']: r for r in source['baseTree']}
    new = {r['path']: r for r in source['currentTree']}
    changed = {n for n in old.keys() | new.keys() if old.get(n) != new.get(n)}
    require(not any((old.get(n) or new[n])['mode'] == '160000' or
                    (new.get(n) or old[n])['mode'] == '160000' for n in changed),
            'changed submodule cannot be checked by this capsule')
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        for name in changed:
            if name in old:
                data = files['source/base-changed/' + name]
                require(object_id('blob', data) == old[name]['oid'], 'base blob mismatch: ' + name)
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
                path.chmod(0o755 if old[name]['mode'] == '100755' else 0o644)
        result = subprocess.run(['git', 'apply', '--no-index', '--binary', '-'], cwd=root,
                                input=files['source/delta.patch'], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        require(result.returncode == 0 or (not changed and not files['source/delta.patch']),
                'source delta does not apply: ' + result.stderr.decode(errors='replace'))
        for name in changed:
            path = root / name
            if name not in new:
                require(not path.exists(), 'delta failed to remove: ' + name)
            else:
                require(path.is_file() and object_id('blob', path.read_bytes()) == new[name]['oid'],
                        'delta result differs: ' + name)
                require(bool(path.stat().st_mode & 0o111) == (new[name]['mode'] == '100755'),
                        'delta file mode differs: ' + name)
    require({n.removeprefix('source/base-changed/') for n in files if n.startswith('source/base-changed/')} ==
            {n for n in changed if n in old}, 'wrong base changed-file inventory')


def verify_run(files, native):
    def evidence(name):
        return loads(files['evidence/'+name])
    def source(name):
        return files['source/current/'+path_ok(name)]
    sources = evidence('execution-sources.json')
    for name, digest in sources.items():
        require(sha(source(name)) == digest, 'stale execution input: '+name)
    closure = evidence('lean.json')
    require(closure['excluded'] and closure['modules'].keys() == closure['imports'].keys() ==
            closure['sourceSha256'].keys() and 'Tests.NU8EconomicsDependencies' in closure['modules'],
            'incomplete private closure')
    for module, roles in closure['modules'].items():
        name = 'lean/'+module.replace('.','/')+'.lean'
        require(sources[name] == closure['sourceSha256'][module] and
                set(roles)=={'.olean','.olean.server','.olean.private','.ir','.ir.sig'} and
                all(HEX64.fullmatch(h) for h in roles.values()) and
                set(closure['imports'][module]) <= closure['modules'].keys(), 'incomplete module: '+module)
    zips = evidence('zips.json')
    pin = loads(source('decisions/modern-conformance.json'))['zips']
    require(zips['pin']==pin and len(zips['files'])==pin['fileCount'] and tree_id(zips['files'])==pin['tree'],
            'wrong normative source closure')
    for row in zips['files']:
        name = row['path']
        if not row['included']:
            require(name == 'protocol/incremental_merkle.odg','unapproved normative source exclusion')
            continue
        data = files['evidence/zips/'+name]
        require(object_id('blob',data)==row['oid'] and sha(data)==row['sha256'], 'substituted ZIP: '+name)
    binaries = {item['name']:item['sha256'] for item in native}
    mutations = evidence('mutations.json')
    m = mutations['metadata']
    require(mutations==evidence('mutants/summary.json') and mutations['baseline']=='reproduced' and
            m['nativeSha256']==binaries['production'] and m['probeSha256']==binaries['nu8_economics_probe'] and
            m['fixtureSha256']==sha(files['evidence/mutation-fixture.json']), 'stale mutation run')
    for module,digest in m['sourceSha256'].items():
        require(sources['lean/'+module.replace('.','/')+'.lean']==digest,'stale mutated source')
    expected = {'execution':'behavioral_kill','coupled_accounting':'behavioral_kill',
                'recovery_matching':'targeted_proof_kill','composition':'targeted_proof_kill',
                'source':'targeted_proof_kill'}
    require(len(mutations['results'])==len(expected) and
            {r['kind']:r['classification'] for r in mutations['results']}==expected, 'incomplete mutation campaign')
    for result in mutations['results']:
        raw = evidence('mutants/'+path_ok(result['id'])+'/result.json')
        require(all(raw[k]==v for k,v in result.items()),'mutation result mismatch')
    signed = evidence('signed.json')
    request,reply = signed['verification']
    calls = reply['calls']
    positive = evidence('cases/economic-v7-genuine-ironwood/input.json')['request']
    require(request==reply['request'] and request['pool']=='ironwood' and
            [r['args']['kind'] for r in calls]==['proof','signature','signature','signature'] and
            all(r['accepted'] is True for r in calls) and reply['derived']==calls[-1]['args']['key'] and
            signed['original'] and positive['sourceHex'].endswith(signed['original']), 'signed receipt mismatch')
    for name in ('fees','coins'):
        caller = evidence('caller-'+name+'.json')
        require(caller['excluded'] and len(caller['inputs'])==len(caller['responses'])>0 and
                caller['responses']==caller['expectations'], 'caller regression: '+name)
    require(evidence('operational.json')['exit']==12 and evidence('dependencies.json')['unavailable'] and
            b'nu8-economics: checked ' in files['evidence/axioms.log'], 'incomplete operational or proof audit')
    joined = 'evidence/joined/checks.json' in files
    if joined:
        checks = evidence('joined/checks.json')
        require(checks['nativeIdentities']==native and len(checks['accepted'])==13 and
                len(set(checks['economic']))==9 and checks['supplied']==[
                    'funded-h600','changed-revision','funded-rollback'], 'incomplete joined receipts')
        supplied = {k:evidence('joined/funded/'+k+'.json') for k in ['funded-h599',*checks['supplied']]}
        require(supplied['funded-h599']['basis']=='supplied-funded' and
                supplied['funded-h600']['observed']['fdldf']>0 and
                supplied['changed-revision']['status']=='provider' and
                supplied['changed-revision']['observed']==supplied['funded-h600']['observed'] and
                supplied['funded-rollback']['observed']==supplied['funded-h599']['observed'],
                'funded branch publication mismatch')
        for ident in checks['economic']:
            pair = evidence('joined/'+path_ok(ident)+'.json')
            observed = pair['observation']
            require(pair['input']['request']['id']==observed['id']==ident and
                    observed['pure']==observed['staged']==pair['expectation'], 'joined economic disagreement')
        for check in checks['accepted']:
            name = path_ok(check['id'])
            before = evidence('joined/accepted/'+name+'.request.json')
            after = evidence('joined/accepted/'+name+'.json')
            if 'source' in check:
                raw = before['blocks'][0]['sourceHex']
                comparison = evidence('joined/joined-'+name+'.json')
                require(after['status']=='ok' and sha(bytes.fromhex(raw))==check['source'] and
                        comparison['input']['request']['sourceHex']==raw, 'foreign accepted source')
            else:
                height = check.get('restored',check.get('unchanged'))
                baseline = evidence('joined/accepted/h'+str(height)+'.json')['observed']
                require(after['observed']==baseline and after['status']==('ok' if 'restored' in check else 'rejected'),
                        'publication changed on refusal or replay')
    return {'privateModules':len(closure['modules']), 'mutations':len(expected), 'joinedReceipts':joined}


def verify_semantics(files, source):
    require(source['base'] == BASE and HEX40.fullmatch(source['head']), 'unexpected source revision')
    for label, rows in (('BASE', source['baseTree']), ('HEAD', source['currentTree'])):
        rev = source['base'] if label == 'BASE' else source['head']
        require(tree_id(rows) == commit_tree(files['source/' + label + '.commit'], rev),
                label + ' source tree mismatch')
    expected_source = set()
    exclusions = []
    for row in source['currentTree']:
        name = row['path']
        key = 'source/current/' + name
        if row['mode'] == '160000':
            exclusions.append({'path': name, 'oid': row['oid'], 'reason': 'external git submodule'})
        elif key in files:
            require(not forbidden(files[key]) and object_id('blob', files[key]) == row['oid'],
                    'source blob mismatch: ' + name)
            expected_source.add(key)
        else:
            require(EXCLUDED_BLOBS.get(name) == row['oid'], 'omitted or unreviewed source: ' + name)
            exclusions.append({'path': name, 'oid': row['oid'], 'reason': 'binary or opaque archive excluded'})
    require(exclusions == source['excluded'] and
            {n for n in files if n.startswith('source/current/')} == expected_source,
            'source inventory mismatch')
    verify_delta(files, source)
    e = loads(files['evidence/evidence.json'])
    require(e['schema'] == EVIDENCE_SCHEMA and e['sourceCommit'] == source['head'], 'stale evidence source')
    cases = e['cases']
    require(isinstance(cases, list) and cases, 'no cases')
    index = loads(files['evidence/cases.json'])
    anchor = loads(files['source/current/fixtures/nu8-economics/review-case-ids.json'])
    require(isinstance(index, list) and len(index) == len(cases) and
            anchor == [{'id': c['id'], 'family': c['family']} for c in cases],
            'case inventory omission or committed case anchor mismatch')
    seen_ids, seen_paths = set(), set()
    for case, entry in zip(cases, index):
        require(set(case) == {'id', 'family', 'input', 'observation', 'expectation'}, 'bad case fields')
        ident, family = case['id'], case['family']
        require(isinstance(ident, str) and ident and ident not in seen_ids and
                isinstance(family, str) and family, 'duplicate or invalid case id/family')
        seen_ids.add(ident)
        row = {'id': ident, 'family': family}
        parsed = {}
        for role in ('input', 'observation', 'expectation'):
            name = path_ok(case[role])
            require(name not in seen_paths, 'case file reused: ' + name)
            seen_paths.add(name)
            data = files['evidence/' + name]
            row[role] = sha(data)
            parsed[role] = loads(data)
        require(row == entry, 'case inventory or case association mismatch: ' + ident)
        require(isinstance(parsed['input'], dict) and parsed['input'].get('id') == ident and
                isinstance(parsed['observation'], dict) and parsed['observation'].get('id') == ident and
                isinstance(parsed['expectation'], dict) and
                encode(parsed['observation'].get('pure')) == encode(parsed['expectation']) and
                encode(parsed['observation'].get('staged')) == encode(parsed['expectation']),
                'case input/observation/expectation mismatch: ' + ident)
    native = e['nativeIdentities']
    require(isinstance(native, list) and native and loads(files['evidence/native.json']) == native,
            'native identity record mismatch')
    source_hashes = {sha(files[n]) for n in expected_source}
    native_names = set()
    for row in native:
        require(set(row) == {'name', 'sha256', 'architecture', 'toolchain', 'excluded', 'lockSha256'} and
                isinstance(row['name'], str) and row['name'] and row['name'] not in native_names and
                HEX64.fullmatch(row['sha256']) and HEX64.fullmatch(row['lockSha256']) and
                row['lockSha256'] in source_hashes and row['excluded'] is True and
                isinstance(row['architecture'], str) and row['architecture'] and row['toolchain'],
                'invalid original native identity')
        native_names.add(row['name'])
    for name in ('mutations.json', 'axioms.log', e['reproducibility']):
        require(bool(files['evidence/' + path_ok(name)]), 'missing required evidence: ' + name)
    loads(files['evidence/mutations.json'])
    require('source/current/decisions/modern-conformance.json' in files, 'missing conformance decision')
    require(files['source/current/tools/nu8_economics_review.py'] == Path(__file__).read_bytes(),
            'archive reader differs from trusted reader')
    return {**verify_run(files,native), 'cases': len(cases), 'sourceCommit': source['head'], 'baseCommit': BASE,
            'sourceExclusions': exclusions, 'nativeIdentities': native,
            'scope': 'Reconsumed retained bytes and case associations against the committed case inventory; '
                     'native execution, Lean recheck, cryptographic validity, economic correctness, and '
                     'completeness of that inventory are not established.'}


def inventory(files):
    return {name: {'sha256': sha(data), 'size': len(data)} for name, data in sorted(files.items())}


def validate(files):
    manifest = loads(files[MANIFEST])
    require(manifest['schema'] == SCHEMA, 'wrong capsule schema')
    payload = {k: v for k, v in files.items() if k != MANIFEST}
    require(manifest['files'] == inventory(payload), 'archive inventory mismatch')
    return verify_semantics(payload, manifest['source'])


def read_archive(archive):
    require(archive.name.endswith('.tar.xz') and archive.stat().st_size <= LIMIT, 'bad archive type or size')
    files, seen, size = {}, set(), 0
    with tempfile.TemporaryDirectory() as temp, tarfile.open(archive, 'r:xz') as tar:
        root = Path(temp)
        for item in tar:
            name = path_ok(item.name)
            key = unicodedata.normalize('NFC', name).casefold()
            require(key not in seen and item.type in (tarfile.REGTYPE, tarfile.AREGTYPE) and
                    not item.linkname and item.sparse is None and item.size >= 0, 'unsafe archive member: ' + name)
            seen.add(key)
            size += item.size
            require(size <= EXPANDED_LIMIT, 'expanded archive too large')
            data = tar.extractfile(item).read()
            require(len(data) == item.size, 'truncated archive member: ' + name)
            require(name == MANIFEST or not forbidden(data), 'binary or nested archive: ' + name)
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open('xb') as output:
                output.write(data)
            files[name] = path.read_bytes()
    return files


def sidecar(archive):
    return Path(str(archive) + '.json')


def verify(archive):
    descriptor_path = sidecar(archive)
    require(not descriptor_path.is_symlink(), 'indirect archive descriptor')
    descriptor = loads(regular(descriptor_path.resolve()))
    require(descriptor['schema'] == SCHEMA and descriptor['archive'] == archive.name and
            descriptor['size'] == archive.stat().st_size and descriptor['sha256'] == sha(archive.read_bytes()),
            'outer archive identity mismatch')
    result = validate(read_archive(archive))
    require(result['sourceCommit'] == descriptor['sourceCommit'], 'external source identity mismatch')
    return result


def pack(archive):
    require(archive.name.endswith('.tar.xz') and not archive.exists() and not sidecar(archive).exists(),
            'archive must be a new .tar.xz path')
    files, source = record_files()
    files[MANIFEST] = encode({'schema': SCHEMA, 'source': source, 'files': inventory(files)})
    validate(files)
    try:
        with tarfile.open(archive, 'x:xz', preset=1) as tar:
            for name, data in sorted(files.items()):
                path_ok(name)
                info = tarfile.TarInfo(name)
                info.size = len(data)
                info.mode = 0o644
                tar.addfile(info, io.BytesIO(data))
        require(archive.stat().st_size <= LIMIT, 'archive exceeds 200,000,000 bytes')
        sidecar(archive).write_bytes(encode({'schema': SCHEMA, 'archive': archive.name,
                                             'size': archive.stat().st_size, 'sha256': sha(archive.read_bytes()),
                                             'sourceCommit': source['head']}))
        result = verify(archive)
        Path(str(archive) + '.verification.json').write_bytes(encode(result))
        return result
    except Exception:
        archive.unlink(missing_ok=True)
        sidecar(archive).unlink(missing_ok=True)
        raise


def challenge(archive):
    verify(archive)
    original = read_archive(archive)
    manifest = loads(original[MANIFEST])
    evidence = loads(original['evidence/evidence.json'])
    require(len(evidence['cases']) >= 2, 'case-swap challenge needs at least two cases')
    results = []
    with tempfile.TemporaryDirectory() as temp:
        changed = Path(temp) / archive.name
        data = bytearray(archive.read_bytes())
        require(bool(data), 'empty archive')
        data[-1] ^= 1
        changed.write_bytes(data)
        sidecar(changed).write_bytes(sidecar(archive).read_bytes())
        try:
            verify(changed)
        except ValueError as exc:
            results.append({'control': 'archive-byte', 'rejected': True, 'reason': str(exc)})
        else:
            raise ValueError('control accepted: archive-byte')
    def trial(label, change):
        files = original.copy()
        m = loads(encode(manifest))
        change(files, m)
        # Re-seal the payload inventory: these are semantic controls, not merely
        # a test that a changed archive fails its outer checksum.
        files[MANIFEST] = encode({**m, 'files': inventory({k: v for k, v in files.items() if k != MANIFEST})})
        try:
            validate(files)
        except (ValueError, KeyError, TypeError, IndexError, UnicodeError) as exc:
            results.append({'control': label, 'rejected': True, 'reason': str(exc)})
        else:
            raise ValueError('control accepted: ' + label)
    def omission(files, m):
        e = loads(files['evidence/evidence.json'])
        case = e['cases'].pop()
        files['evidence/evidence.json'] = encode(e)
        index = loads(files['evidence/cases.json'])
        index.pop()
        files['evidence/cases.json'] = encode(index)
        for role in ('input', 'observation', 'expectation'):
            del files['evidence/' + case[role]]
    def substitution(files, m):
        case = evidence['cases'][0]
        key = 'evidence/' + case['input']
        obj = loads(files[key]); obj['id'] = 'substituted-case'; files[key] = encode(obj)
    def swap(files, m):
        e = loads(files['evidence/evidence.json'])
        a, b = e['cases'][:2]
        a['observation'], b['observation'] = b['observation'], a['observation']
        files['evidence/evidence.json'] = encode(e)
    def stale(files, m):
        e = loads(files['evidence/evidence.json']); e['sourceCommit'] = BASE
        files['evidence/evidence.json'] = encode(e)
    def source_substitution(files, m):
        key = 'source/current/decisions/modern-conformance.json'
        files[key] += b'\n'
    def source_omission(files, m):
        key = 'source/current/decisions/modern-conformance.json'
        del files[key]
        row = next(r for r in m['source']['currentTree'] if r['path'] == key.removeprefix('source/current/'))
        m['source']['excluded'].append({'path': row['path'], 'oid': row['oid'],
                                        'reason': 'binary or opaque archive excluded'})
    def mutation_omission(files, m):
        changed = loads(files['evidence/mutations.json'])
        changed['results'].pop()
        files['evidence/mutations.json'] = files['evidence/mutants/summary.json'] = encode(changed)
    def substituted_native(files, m):
        e = loads(files['evidence/evidence.json'])
        e['nativeIdentities'][0]['sha256'] = '0'*64
        files['evidence/evidence.json'] = encode(e)
        files['evidence/native.json'] = encode(e['nativeIdentities'])
    for label, fn in [('omitted-case', omission), ('substituted-input', substitution),
                      ('swapped-case-observations', swap), ('stale-source', stale),
                      ('substituted-source', source_substitution), ('omitted-source', source_omission),
                      ('omitted-mutation', mutation_omission), ('substituted-native', substituted_native)]:
        trial(label, fn)
    return {'controls': results, 'scope': 'Actual in-memory mutations with re-sealed inventories; no native rerun.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--pack', type=Path)
    group.add_argument('--verify', type=Path)
    group.add_argument('--challenge', type=Path)
    args = parser.parse_args()
    try:
        if args.pack:
            result = pack(args.pack.absolute())
        elif args.verify:
            result = verify(args.verify.absolute())
        else:
            result = challenge(args.challenge.absolute())
        print(encode(result).decode(), end='')
    except (ValueError, KeyError, TypeError, IndexError, UnicodeError, OSError, subprocess.CalledProcessError,
            tarfile.TarError) as exc:
        parser.exit(1, 'error: ' + str(exc) + '\n')


if __name__ == '__main__':
    main()
