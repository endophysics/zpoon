"""Portable first-party Git tree plus the complete pinned Zebra source, without caches."""
from hashlib import sha1
import os
from pathlib import Path
import re
import subprocess

from observations import canonical_hash
import review_transport as transport
from review_transport import require
from source_identity import ADMIN, verify_vendor
import typed_coin_review as review
from v7_digest_json import encoded, equal, load

MANIFEST = 'shielded-source.json'
GENERATED = 'examples/downstream/lake-manifest.json'
VENDOR = 'vendor/zebra'
# No archive-defined links are extracted. Restore only these fixed, relative
# entries of the selected Zebra Git tree, then recheck its complete fingerprint.
LINKS = {
    '.claude/skills': '../.agents/skills',
    'CLAUDE.md': 'AGENTS.md',
    'zebrad/tests/common/lightwalletd/proto/compact_formats.proto': '../lightwallet-protocol/walletrpc/compact_formats.proto',
    'zebrad/tests/common/lightwalletd/proto/service.proto': '../lightwallet-protocol/walletrpc/service.proto',
}
REQUIRED = {
    'requirements/current-contract.json', 'requirements/model.json', 'requirements/schema.json',
    'profiles/configured-regtest-nu7.json', 'requirements/vendor-zebra.json', 'toolchains.lock.toml',
    'docs/nu8-source-inventory.md', 'docs/qualification.md', 'lean/lakefile.toml',
    'lean/Zcash/Experimental/NU8/Authorization/ScopeProofs.lean',
    'lean/Zcash/Runtime/WireV7/AuthorizationWire.lean', 'lean/Zcash/Runtime/WireV7/AuthorizationProbe.lean',
    'crates/shielded-native/Cargo.toml', 'crates/shielded-native/Cargo.lock',
    'fixtures/v7-shielded-authorization/controls.json',
    'lean/Tests/V7AuthorizationSchemes.lean', 'tools/v7_authorization_evidence.py',
    'tools/v7_authorization_review.py', 'tools/v7_authorization_source.py', 'tools/v7_native_mutations.py',
    'tools/v7_authorization_reference.py', 'tools/v7_authorization_cases.py', 'tools/v7_authorization_faults.py',
    'tools/v7_authorization_qualification.py', 'tools/v7_authorization_mutations.py',
    'crates/offline-native/src/historical/ironwood_recovery.rs', 'tools/v7_action_observer.py',
    *('crates/shielded-native/src/' + s + '.rs' for s in
      ('main', 'protocol', 'protocol_fixture', 'recovery', 'sapling', 'sapling_fixture', 'strict_json', 'types')),
    *('lean/Zcash/Experimental/NU8/Authorization/Shielded/' + s + '.lean' for s in
      ('Spec', 'Types', 'Plan', 'Exec', 'PlanProofs', 'Action', 'ActionCheck', 'Sapling', 'SaplingCheck',
       'Coverage', 'CompositionProofs', 'VerifiedInputs')),
}


def blob(path):
    # Git object IDs identify the reviewed tree. Archive authentication uses
    # SHA-256 separately, including files outside the Git tree.
    h = sha1(f'blob {path.stat().st_size}\0'.encode())
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def tree_id(entries):
    tree = {}
    for name, (mode, oid) in entries.items():
        parts = transport.relative(name).parts
        directory = tree
        for component in parts[:-1]:
            directory = directory.setdefault(component, {})
        directory[parts[-1]] = (mode, oid)

    def emit(directory):
        rows = []
        for name, item in directory.items():
            folder = isinstance(item, dict)
            mode, oid = ('40000', emit(item)) if folder else item
            rows.append((name.encode() + (b'/' if folder else b''),
                         f'{mode} {name}\0'.encode() + bytes.fromhex(oid)))
        data = b''.join(row for _, row in sorted(rows))
        return sha1(f'tree {len(data)}\0'.encode() + data).hexdigest()
    return emit(tree)


def pristine(root, revision):
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=root)
    require(re.fullmatch('[a-f0-9]{40}', revision) and git('rev-parse', 'HEAD').decode().strip() == revision,
            'select the complete producing Git revision')
    require(not git('diff', '--cached', '--name-only', '-z', 'HEAD') and
            not git('ls-files', '--others', '--exclude-standard', '-z'), 'staged or untracked changes in source')
    entries = {}
    for row in git('ls-tree', '-r', '-z', revision).split(b'\0')[:-1]:
        meta, name = row.decode().split('\t', 1)
        mode, _, oid = meta.split()
        entries[name] = [mode, oid]
    require(REQUIRED <= entries.keys() and GENERATED not in entries, 'incomplete project source selection')
    require(entries.get(VENDOR, [None])[0] == '160000', 'missing Zebra gitlink')
    for name, (mode, oid) in entries.items():
        if name == VENDOR:
            continue
        path = root / transport.relative(name)
        transport.regular(path)
        require(mode == ('100755' if path.stat().st_mode & 0o111 else '100644') and blob(path) == oid,
                'dirty source: ' + name)
    tree = git('rev-parse', revision + '^{tree}').decode().strip()
    require(tree_id(entries) == tree, 'incomplete committed tree')
    return entries, tree


def export(root, archive, revision, source_hash):
    entries, tree = pristine(root, revision)
    pin = verify_vendor(root, entries[VENDOR][1])
    files = {name: root / name for name in entries if name != VENDOR}
    files[GENERATED] = root / GENERATED
    vendor = root / VENDOR
    for base, directories, names in os.walk(vendor, followlinks=False):
        directories[:] = sorted(set(directories) - ADMIN)
        for name in sorted(set(names) - ADMIN):
            path = Path(base) / name
            if not path.is_symlink():
                files[path.relative_to(root).as_posix()] = path
    require(canonical_hash(review.sources(root, vendor)) == source_hash, 'source changed since qualification')
    manifest = dict(schema=1, revision=revision, tree=tree, tracked=entries, dirty=[], vendor=pin,
                    vendorLinks=LINKS, generated=[GENERATED], sourceSha256=source_hash,
                    files={name: review.content(path) for name, path in files.items()})
    digest = transport.pack(archive, {'source/' + name: p for name, p in files.items()}, MANIFEST, encoded(manifest))
    return dict(manifestSha256=digest, archive=review.content(archive), tree=tree)


def inspect(directory, delivery):
    manifest = load(directory / MANIFEST)
    require(manifest['schema'] == 1 and manifest['dirty'] == [] and manifest['generated'] == [GENERATED]
            and equal(manifest['vendorLinks'], LINKS) and manifest['revision'] == delivery['revision']
            and manifest['sourceSha256'] == delivery['sourceSha256'], 'different source delivery')
    entries = manifest['tracked']
    files = manifest['files']
    require(REQUIRED <= entries.keys() and VENDOR in entries and
            entries[VENDOR] == ['160000', manifest['vendor']['revision']] and
            tree_id(entries) == manifest['tree'] == delivery['source']['tree'], 'missing or substituted Git tree')
    require({name for name in files if not name.startswith(VENDOR + '/')} == (set(entries) - {VENDOR}) | {GENERATED},
            'unaccounted source changes')
    require(transport.archive_files(directory) == {MANIFEST} | {'source/' + n for n in files},
            'missing or surplus source member')
    root = directory / 'source'
    for name, identity in files.items():
        path = root / transport.relative(name)
        require(equal(review.content(path), identity), 'modified source member: ' + name)
        if name in entries:
            mode, oid = entries[name]
            require(mode in ('100644', '100755') and blob(path) == oid, 'dirty source: ' + name)
    # Git stores the executable bit. Re-establish it only from the verified
    # project tree, never from tar modes. No archived code is invoked here.
    for name, (mode, _) in entries.items():
        if mode == '100755':
            (root / name).chmod(0o755)
    for name, target in LINKS.items():
        path = root / VENDOR / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.symlink_to(target)
    require(equal(verify_vendor(root, entries[VENDOR][1]), manifest['vendor']), 'incomplete Zebra source')
    require(canonical_hash(review.sources(root, root / VENDOR)) == delivery['sourceSha256'], 'different source closure')
    review.trusted(root)
    return root


def unpack(archive, directory, delivery):
    require(equal(review.content(archive), delivery['source']['archive']), 'wrong source archive')
    transport.unpack(archive, directory, MANIFEST, delivery['source']['manifestSha256'])
    return inspect(directory, delivery)
