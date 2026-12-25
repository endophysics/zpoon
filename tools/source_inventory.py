#!/usr/bin/env python3
"""Tracked source export and relocation checks; inventories must be trusted separately."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib
import unicodedata

import review_transport as transport
from lean_artifacts import require_package
from lean_owners import OWNED_PREFIXES, module_source
from source_identity import EXAMPLE_MANIFESTS, metadata, qualification_files

INVENTORY = 'source-inventory.json'
SCHEMA = 'zpoon.tracked-source.v1'


def tracked_entries(root):
    result = subprocess.run(['git', 'ls-files', '--stage', '-z'], cwd=root,
                            check=True, stdout=subprocess.PIPE)
    entries = {}
    for raw in result.stdout.split(b'\0'):
        if not raw:
            continue
        metadata, name = raw.split(b'\t', 1)
        mode, oid, stage = metadata.decode('ascii').split()
        name = os.fsdecode(name)
        transport.require(stage == '0' and name not in entries, f'unmerged source: {name}')
        transport.require(mode in ('100644', '100755', '120000', '160000'), f'unsupported tracked mode: {name}')
        entries[name] = (mode, oid)
    transport.require(entries, 'empty tracked inventory')
    return entries


def tracked(root):
    return [name for name, (mode, _) in tracked_entries(root).items() if mode != '160000']




def check_source_name(name):
    path = transport.relative(name)
    if name.endswith('.lean'):
        transport.require(not any(part.startswith('.') for part in path.parts),
                          f'hidden Lean source: {name}')
    return path


def inventory(root):
    files, links, external = {}, {}, {}
    entries = tracked_entries(root)
    # Export all tracked files, not just the qualification subset. Refuse to
    # silently drop real source observed by a producer outside the index.
    extra = {path.relative_to(root).as_posix() for path in qualification_files(root)} - entries.keys()
    transport.require(not extra, f'unregistered qualification sources: {sorted(extra)}')
    transport.require(not EXAMPLE_MANIFESTS.intersection(entries), 'tracked generated example manifest')
    for name, (mode, oid) in entries.items():
        if mode == '160000':
            transport.require(name == 'vendor/zebra', f'unexpected submodule: {name}')
            external[name] = oid
            continue
        if metadata(name):
            continue
        check_source_name(name)
        path = root / name
        if mode == '120000':
            transport.require(path.is_symlink(), f'missing tracked link: {name}')
            target = path.resolve()
            transport.require(target.is_relative_to(root) and target != path,
                              f'escaping tracked link: {name}')
            target_name = target.relative_to(root).as_posix()
            transport.require(target_name in entries and entries[target_name][0] in ('100644', '100755'),
                              f'untracked link target: {name}')
            links[name] = target_name
            path = target
        transport.regular(path)
        files[name] = {'sha256': transport.digest(path), 'bytes': path.stat().st_size,
                       'executable': bool(path.stat().st_mode & 0o111)}
    transport.require(INVENTORY not in files, 'inventory must be generated, not tracked')
    return {'schema': SCHEMA, 'files': files, 'external': external, 'materialized_links': links}


def encoded(data):
    return (json.dumps(data, sort_keys=True, indent=2) + '\n').encode()


def validate_inventory(data):
    transport.require(isinstance(data, dict) and set(data) == {'schema', 'files', 'external', 'materialized_links'} and
                      data['schema'] == SCHEMA and isinstance(data['files'], dict) and data['files'] and
                      isinstance(data['external'], dict) and isinstance(data['materialized_links'], dict),
                      'invalid source inventory')
    for name, oid in data['external'].items():
        transport.require(name == 'vendor/zebra' and isinstance(oid, str) and len(oid) in (40, 64) and
                          all(c in '0123456789abcdef' for c in oid), 'invalid external dependency')
    for name, target in data['materialized_links'].items():
        transport.require(name in data['files'] and target in data['files'] and name != target,
                          'invalid materialized link')
    keys = set()
    for name, row in data['files'].items():
        check_source_name(name)
        key = unicodedata.normalize('NFC', name).casefold()
        transport.require(key not in keys and key != INVENTORY.casefold(), f'colliding source member: {name}')
        keys.add(key)
        transport.require(not metadata(name) and name not in EXAMPLE_MANIFESTS and name != INVENTORY and
                          isinstance(row, dict) and
                          set(row) == {'bytes', 'sha256', 'executable'} and type(row['bytes']) is int and
                          row['bytes'] >= 0 and type(row['executable']) is bool and isinstance(row['sha256'], str) and
                          len(row['sha256']) == 64 and all(c in '0123456789abcdef' for c in row['sha256']),
                          f'invalid inventory member: {name}')
    return data['files']


def verify(root, trusted_inventory):
    """Verify every byte against an independently supplied inventory, not archive code."""
    root = root.resolve()
    data = trusted_inventory.read_bytes()
    expected = transport.load(trusted_inventory)
    files = validate_inventory(expected)
    transport.require((root / INVENTORY).read_bytes() == data, 'embedded inventory differs from trusted inventory')
    transport.require(transport.archive_files(root) == set(files) | {INVENTORY}, 'source inventory mismatch')
    for name, row in files.items():
        path = root / name
        transport.regular(path)
        transport.require(path.stat().st_size == row['bytes'] and transport.digest(path) == row['sha256'] and
                          bool(path.stat().st_mode & 0o111) == row['executable'],
                          f'source content mismatch: {name}')
    return expected


def export(root, archive, external_inventory):
    root = root.resolve()
    transport.require(str(archive).endswith('.tar.xz'), 'source export requires .tar.xz')
    transport.require(not external_inventory.exists(), 'inventory already exists')
    selected_modules(root)
    record = inventory(root)
    validate_inventory(record)
    data = encoded(record)
    files = {name: (root / record['materialized_links'].get(name, name)) for name in record['files']}
    transport.pack(archive, files, INVENTORY, data, preserve_executable=True)
    with external_inventory.open('xb') as stream:
        stream.write(data)
    return hashlib.sha256(data).hexdigest()


def relocate(archive, destination, trusted_inventory):
    data = trusted_inventory.read_bytes()
    validate_inventory(transport.load(trusted_inventory))
    transport.require(not destination.exists() and not destination.is_symlink(), 'relocation requires a fresh directory')
    destination = destination.parent.resolve() / destination.name
    with tempfile.TemporaryDirectory(dir=destination.parent) as temp:
        staging = Path(temp) / 'source'
        transport.unpack(archive, staging, INVENTORY, hashlib.sha256(data).hexdigest(), preserve_executable=True)
        verify(staging, trusted_inventory)
        staging.rename(destination)


def selected_modules(root, *, source_names=None):
    """Select registered modules; source_names must come from an independently bound inventory."""
    root = root.resolve()
    package = root / 'lean'
    require_package(package)
    contract_only = False
    if source_names is not None:
        names = set(source_names)
    elif (root / INVENTORY).is_file():
        names = set(validate_inventory(transport.load(root / INVENTORY)))
    elif (root / '.git').exists():
        names = set(tracked(root))
    else:
        # Legacy detached source bundles have no Git index. Their selected
        # contract already inventories every audited non-Meta module.
        contract = transport.load(root / 'requirements/current-contract.json')
        names = {module_source(package, row['module']).relative_to(root).as_posix()
                 for row in contract['import_graph'] if row['module'].split('.')[0] in OWNED_PREFIXES}
        contract_only = True
    owners = {module_source(package, prefix).relative_to(root).with_suffix('').as_posix(): prefix
              for prefix in OWNED_PREFIXES}
    expected = {name for name in names if name.endswith('.lean') and not metadata(name)
                and any(name == owner + '.lean' or name.startswith(owner + '/') for owner in owners)}
    for name in expected:
        check_source_name(name)
    found = {}

    def record(path, owner):
        name = path.relative_to(root).as_posix()
        if path.suffix == '.lean' and not metadata(name):
            check_source_name(name)
            transport.regular(path)
            found[name] = '.'.join(path.relative_to(owner).with_suffix('').parts)

    for name, prefix in owners.items():
        directory = root / name
        alternate = (package / 'vendor' if directory.parent == package else package) / prefix
        for path in (alternate, alternate.with_suffix('.lean')):
            transport.require(not path.exists() and not path.is_symlink(), f'competing Lean source owner: {path}')
        source = directory.with_suffix('.lean')
        if source.exists() or source.is_symlink():
            record(source, directory.parent)
        transport.require(directory.absolute() == directory.resolve(), f'indirect source directory: {directory}')
        for base, dirs, files in os.walk(directory, followlinks=False):
            base = Path(base)
            for entry in dirs:
                path = base / entry
                transport.require(not path.is_symlink(), f'indirect source directory: {path}')
            for entry in files:
                record(base / entry, directory.parent)
    if contract_only:
        found = {name: module for name, module in found.items() if not module.startswith('Zcash.Meta.')}
    transport.require(found.keys() == expected,
                      f'Lean source membership mismatch: missing={sorted(expected - found.keys())}, '
                      f'unexpected={sorted(found.keys() - expected)}')
    transport.require('lean/Zcash.lean' in found, 'missing registered Zcash umbrella')
    config = tomllib.loads((package / 'lakefile.toml').read_text())
    roots = {exe['root'] for exe in config.get('lean_exe', [])}
    modules, applications = [], []
    for module in ('Zcash', *(found[name] for name in sorted(found) if name != 'lean/Zcash.lean')):
        if not module.startswith('Zcash.Meta.'):
            (applications if module in roots else modules).append(module)
    return modules, applications


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    build = commands.add_parser('export')
    build.add_argument('root', type=Path)
    build.add_argument('archive', type=Path)
    build.add_argument('inventory', type=Path)
    extract = commands.add_parser('relocate')
    extract.add_argument('archive', type=Path)
    extract.add_argument('destination', type=Path)
    extract.add_argument('inventory', type=Path, help='independently trusted inventory')
    args = parser.parse_args()
    if args.command == 'export':
        print(export(args.root, args.archive, args.inventory))
    else:
        relocate(args.archive, args.destination, args.inventory)
        print('verified relocated source')


if __name__ == '__main__':
    main()
