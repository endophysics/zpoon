#!/usr/bin/env python3
"""Export and reconsume checked actor observations without executing archived code."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import review_transport as transport
import integrity
from observations import canonical_hash, source_closure
from source_identity import vendor_content

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'script-vm-capsule.json'
SCHEMA = 'zpoon.script-vm.capsule.v1'
FORMATS = {'script-vm': (MANIFEST, SCHEMA),
           'historical-branch': ('historical-branch-capsule.json', 'zpoon.historical-branch.capsule.v1'),
           'historical-seed-backing': ('historical-seed-backing-capsule.json', 'zpoon.historical-seed-backing.capsule.v1'),
           'concrete-blake': ('concrete-blake-capsule.json', 'zpoon.concrete-blake.capsule.v2'),
           'sapling-state-provenance': ('sapling-state-provenance-capsule.json', 'zpoon.sapling-state-provenance.capsule.v1'),
           'sapling-tree-component': ('sapling-tree-capsule.json', 'zpoon.sapling-tree.capsule.v1')}


def reader(name):
    if name == 'historical-branch':
        import branch_qualification as gate
    elif name == 'historical-seed-backing':
        import seed_qualification as gate
    elif name == 'sapling-state-provenance':
        import sapling_provenance_qualification as gate
    elif name == 'concrete-blake':
        import concrete_blake_qualification as gate
    elif name == 'sapling-tree-component':
        import sapling_tree_qualification as gate
    else:
        require(name == 'script-vm', 'unknown evidence gate')
        import script_vm_qualification as gate
    return gate

SCOPE = 'retained observations only; no archived command or executable is run'
SUFFIXES = {'.c', '.cxx', '.cpp', '.h', '.hpp', '.rs', '.lock', '.toml', '.lean', '.py', '.sh', '.json', '.nix', '.md'}
SKIP = {'.git', '.lake', 'target', '__pycache__', '.cargo-home'}
TOP = ('Cargo.toml', 'Cargo.lock', 'toolchains.lock.toml', 'rust-toolchain.toml', '.cargo/config.toml')
TREES = ('lean', 'crates', 'xtask', 'fuzz', 'requirements', 'tools', 'profiles', 'tests', 'fixtures', 'scripts', 'examples', 'decisions', 'docs')


def require(condition, message):
    transport.require(condition, message)


def absolute(value):
    require(isinstance(value, str), 'invalid original path')
    path = Path(value)
    require(path.is_absolute() and '..' not in path.parts and path.as_posix() == value, 'invalid original path')
    return path


def content(path):
    transport.regular(path)
    return {'bytes': path.stat().st_size, 'sha256': transport.digest(path)}


def identity(item):
    require(isinstance(item, dict) and set(item) == {'path', 'bytes', 'sha256'} and
            type(item['bytes']) is int and item['bytes'] >= 0 and isinstance(item['sha256'], str) and
            re.fullmatch('[0-9a-f]{64}', item['sha256']), 'invalid identity')
    absolute(item['path'])
    return {'bytes': item['bytes'], 'sha256': item['sha256']}


def identities(value):
    if isinstance(value, dict):
        if set(value) == {'path', 'bytes', 'sha256'}:
            yield value
        else:
            for child in value.values():
                yield from identities(child)
    elif isinstance(value, list):
        for child in value:
            yield from identities(child)


def inventory(root, vendor):
    """The exact observations.source_closure inventory, with contents retained separately."""
    rows, paths = [], {}
    def add(name, path):
        if path.is_symlink():
            rows.append([name, 'link:' + os.readlink(path)])
            if not path.is_file():
                return
            resolved = path.resolve(strict=True)
            require(resolved.is_relative_to(root), 'source link escapes source root')
            path = resolved
        transport.regular(path)
        rows.append([name, transport.digest(path)])
        paths[name] = path
    for name in TOP:
        add(name, root / name)
    rows.append(['vendor/zebra', vendor])
    for name in TREES:
        for directory, children, names in os.walk(root / name, followlinks=False):
            children[:] = sorted(set(children) - SKIP - ({'artifacts', 'corpus'} if name == 'fuzz' else set()))
            for basename in sorted(set(names) - SKIP):
                path = Path(directory) / basename
                if path.is_symlink() or (path.is_file() and (name == 'fixtures' or path.suffix in SUFFIXES or
                                                              basename in ('lean-toolchain', 'Makefile', 'Dockerfile'))):
                    add(path.relative_to(root).as_posix(), path)
    return sorted(rows), paths


def vendor_pin(root, vendor):
    pin = transport.load(root / 'requirements/vendor-zebra.json')
    require(not vendor.is_symlink() and vendor.is_dir(), 'unavailable external Zebra')
    count, digest = vendor_content(vendor)
    require((count, digest) == (pin['fileCount'], pin['contentSha256']), 'unverified external Zebra')
    return pin


def trusted_reader(roles, gate):
    """Only independently installed Python modules identical to the sealed source may check it."""
    trusted = Path(__file__).resolve().parent
    module = {'script-vm': 'script_vm_qualification.py', 'sapling-tree-component': 'sapling_tree_qualification.py',
              'sapling-state-provenance': 'sapling_provenance_qualification.py',
              'historical-branch': 'branch_qualification.py',
              'historical-seed-backing': 'seed_qualification.py',
              'concrete-blake': 'concrete_blake_qualification.py'}
    require(Path(gate.__file__).resolve() == trusted / module[gate.GATE], 'untrusted gate reader')
    scripts = {path.name: path for path in trusted.glob('*.py')}
    sealed = {role.removeprefix('source/tools/') for role in roles
              if role.startswith('source/tools/') and '/' not in role.removeprefix('source/tools/')
              and role.endswith('.py')}
    require(set(scripts) == sealed, 'reader source inventory differs')
    for name, path in scripts.items():
        require(content(path) == roles['source/tools/' + name], 'reader differs from sealed source: ' + name)


def receipt_check(receipt, name='script-vm'):
    require(type(receipt.get('schemaVersion')) is int and receipt['schemaVersion'] == 1 and
            receipt.get('gate') == name and receipt.get('status') == 'passed' and
            receipt.get('failure') is None, f'invalid {name} receipt')
    families, cases = receipt['families'], receipt['cases']
    require(isinstance(families, dict) and families and all(isinstance(k, str) and type(v) is int and v > 0
            for k, v in families.items()) and type(receipt['executions']) is int and
            receipt['executions'] == sum(families.values()) and isinstance(cases, list) and cases,
            f'invalid {name} accounting')
    return cases, families


def export(output, archive, root=ROOT, *, name='script-vm'):
    filename, schema = FORMATS[name]
    selected = name
    root, output = root.resolve(strict=True), output.resolve(strict=True)
    archive = archive.resolve()
    require(root != output and not output.is_relative_to(root / 'tools'), 'invalid output directory')
    require(not archive.is_relative_to(root) and not archive.is_relative_to(output),
            'archive must not modify the source or sealed output')
    receipt = transport.load(output / 'receipt.json')
    cases, families = receipt_check(receipt, selected)
    pin = vendor_pin(root, root / 'vendor/zebra')
    rows, sources = inventory(root, pin['contentSha256'])
    closure = canonical_hash(rows)
    require(closure == source_closure(root), 'source inventory mismatch')
    dependencies = transport.load(output / 'dependencies.json')
    contract = integrity.read_contract(root / 'requirements/current-contract.json')['digest']
    require(dependencies['sourceSha256'] == closure and dependencies['contractDigest'] == contract,
            'foreign source closure or contract')
    files, roles, originals = {}, {}, {}

    def retain(role, path):
        transport.relative(role)
        # Cargo hardlinks release binaries into deps/. Only issuer-side
        # objects may have aliases. The packer writes ordinary file bytes,
        # never a hardlink entry; the detached reader still requires nlink=1.
        if role.startswith('objects/'):
            require(path.is_file() and path.resolve(strict=True) == path, 'indirect issuer object')
            info = {'bytes': path.stat().st_size, 'sha256': transport.digest(path)}
        else:
            info = content(path)
        require(role not in roles or roles[role] == info, 'conflicting role')
        roles[role] = info
        files.setdefault(role, path)
        return info

    for name, path in sources.items():
        retain('source/' + name, path)
        originals[str(root / name)] = 'source/' + name
    for path in sorted(output.rglob('*')):
        if path.is_dir() and not path.is_symlink():
            continue
        transport.regular(path)
        role = 'output/' + path.relative_to(output).as_posix()
        retain(role, path)
        originals[str(path)] = role
    require('output/receipt.json' in roles and 'output/dependencies.json' in roles, 'missing gate output')

    # Every identity is assigned by its original absolute path, never by basename.
    objects = list(identities(receipt)) + list(identities(dependencies))
    for path in sorted(output.rglob('*.json')):
        if path.is_file():
            objects.extend(identities(transport.load(path)))
    for item in objects:
        expected = identity(item)
        path = absolute(item['path'])
        if path.is_relative_to(output):
            role = 'output/' + path.relative_to(output).as_posix()
        elif path.is_relative_to(root) and path.relative_to(root).as_posix() in sources:
            role = 'source/' + path.relative_to(root).as_posix()
        else:
            role = 'objects/' + expected['sha256']
        require(retain(role, path) == expected, 'changed original identity: ' + str(path))
        require(path.as_posix() not in originals or originals[path.as_posix()] == role, 'conflicting original identity')
        originals[path.as_posix()] = role
    # Check before sealing, using the exact same maintained reader as detached use.
    gate = reader(selected)
    trusted_reader(roles, gate)
    gate.check_evidence(output, cases, families, resolve=lambda path: absolute(str(path)))
    manifest = {'schema': schema, 'gate': selected, 'scope': SCOPE, 'evidenceClass': 'retained observations',
                'sourceSha256': closure, 'sourceInventory': rows, 'externalVendor': pin, 'contractDigest': contract,
                'origin': {'source': str(root), 'output': str(output)}, 'roles': roles, 'originalPaths': originals,
                'receipt': 'output/receipt.json', 'dependencies': 'output/dependencies.json'}
    data = (json.dumps(manifest, sort_keys=True, indent=2) + '\n').encode()
    return transport.pack(archive, files, filename, data)


def verify(issued, expected, vendor, *, name='script-vm'):
    filename, schema = FORMATS[name]
    selected = name
    issued = issued.resolve(strict=True)
    transport.regular(issued / filename)
    require(transport.digest(issued / filename) == expected, 'bad manifest digest')
    manifest = transport.load(issued / filename)
    require(manifest['schema'] == schema and manifest['gate'] == selected and manifest['scope'] == SCOPE and
            manifest['evidenceClass'] == 'retained observations', 'unknown capsule scope')
    roles = manifest['roles']
    require(isinstance(roles, dict) and transport.archive_files(issued) == {filename, *roles}, 'capsule member mismatch')
    for role, expected_content in roles.items():
        path = issued / transport.relative(role)
        require(content(path) == expected_content, 'bad dependency: ' + role)
    require(manifest['receipt'] == 'output/receipt.json' and manifest['dependencies'] == 'output/dependencies.json',
            'wrong gate roles')
    rows = manifest['sourceInventory']
    require(isinstance(rows, list) and rows == sorted(rows) and canonical_hash(rows) == manifest['sourceSha256'],
            'source inventory mismatch')
    source_rows = [r for r in rows if isinstance(r, list) and len(r) == 2 and r[0] != 'vendor/zebra' and
                   not r[1].startswith('link:')]
    require(len(source_rows) == len({r[0] for r in source_rows}) and
            {'source/' + r[0] for r in source_rows} == {r for r in roles if r.startswith('source/')},
            'source role inventory mismatch')
    for name, digest in source_rows:
        require(roles['source/' + name]['sha256'] == digest, 'source content mismatch: ' + name)
    pin = vendor_pin(issued / 'source', vendor)
    require(pin == manifest['externalVendor'] and ['vendor/zebra', pin['contentSha256']] in rows,
            'foreign vendor identity')
    origin = manifest['origin']
    source, output = absolute(origin['source']), absolute(origin['output'])
    require(source != output, 'ambiguous original roots')
    originals = manifest['originalPaths']
    require(isinstance(originals, dict), 'invalid original roles')
    for original, role in originals.items():
        path = absolute(original)
        require(role in roles, 'unretained original role')
        if path.is_relative_to(output):
            require(role == 'output/' + path.relative_to(output).as_posix(), 'wrong output role')
        elif path.is_relative_to(source) and 'source/' + path.relative_to(source).as_posix() in roles:
            require(role == 'source/' + path.relative_to(source).as_posix(), 'wrong source role')
        else:
            require(role == 'objects/' + roles[role]['sha256'], 'wrong external role')
    def resolve(path):
        name = str(absolute(str(path)))
        require(name in originals, 'unmapped original path: ' + name)
        return issued / transport.relative(originals[name])
    receipt = transport.load(issued / manifest['receipt'])
    cases, families = receipt_check(receipt, selected)
    deps = transport.load(issued / manifest['dependencies'])
    contract = integrity.read_contract(issued / 'source/requirements/current-contract.json')['digest']
    require(deps['sourceSha256'] == manifest['sourceSha256'] and
            deps['contractDigest'] == manifest['contractDigest'] == contract, 'foreign source closure or contract')
    all_items = list(identities(receipt)) + list(identities(deps))
    for path in sorted((issued / 'output').rglob('*.json')):
        all_items.extend(identities(transport.load(path)))
    for item in all_items:
        require(content(resolve(item['path'])) == identity(item), 'foreign original identity')
    # This import resolves in the independently selected reader, never in the archive.
    gate = reader(selected)
    trusted_reader(roles, gate)
    gate.check_evidence(issued / 'output', cases, families, resolve=resolve)
    return {'gate': selected, 'evidenceClass': manifest['evidenceClass'], 'scope': SCOPE,
            'sourceSha256': manifest['sourceSha256'], 'contractDigest': contract, 'families': families,
            'executions': receipt['executions'], 'manifestSha256': expected,
            'receiptSha256': roles[manifest['receipt']]['sha256']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gate', choices=FORMATS, default='script-vm')
    commands = parser.add_subparsers(dest='operation', required=True)
    make = commands.add_parser('export')
    make.add_argument('output', type=Path)
    make.add_argument('archive', type=Path)
    extract = commands.add_parser('unpack')
    extract.add_argument('archive', type=Path)
    extract.add_argument('destination', type=Path)
    extract.add_argument('--manifest-sha256', required=True)
    check = commands.add_parser('verify')
    check.add_argument('--issued-root', type=Path, required=True)
    check.add_argument('--manifest-sha256', required=True)
    check.add_argument('--vendor', type=Path, required=True)
    args = parser.parse_args()
    if args.operation == 'export':
        print(export(args.output, args.archive, name=args.gate))
    elif args.operation == 'unpack':
        transport.unpack(args.archive, args.destination, FORMATS[args.gate][0], args.manifest_sha256)
    else:
        print(json.dumps(verify(args.issued_root, args.manifest_sha256, args.vendor, name=args.gate), sort_keys=True))


if __name__ == '__main__':
    main()
