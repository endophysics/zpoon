"""Validate the single-target GroupHash public consumer without opening its build tree."""

import hashlib
from pathlib import Path, PurePosixPath
import posixpath

from lean_artifacts import PACKAGE_MODULES, checked_lean_toolchain
import public_consumer
from redpallas import client_artifacts
from review_transport import require

_CLIENT = 'GroupHashClient'
_TARGET = 'grouphash_client'
_BUILD = PurePosixPath('.lake/build/lib/lean')
# The selected 4.37.1 distribution and pinned Mathlib cache supply split
# groups for these directly imported namespaces in this public build. This is
# an availability policy, not the set of regions loaded by a particular edge.
_EXTERNAL_SPLIT = {'Init', 'Lean', 'Std', 'Mathlib'}


def _absolute(value, category):
    require(isinstance(value, str) and '\0' not in value, category)
    path = PurePosixPath(value)
    require(path.is_absolute() and path.anchor == '/' and '..' not in path.parts
            and str(path) == value, category)
    return path


def _retained_inputs(record, client_dir, package_dir, package_hashes, client_toolchain_hash):
    require(record.get('package_inputs') == package_hashes, 'client package inputs differ')
    manifest = record.get('manifest')
    dependency = public_consumer.dependency_directory(manifest)
    require(manifest.keys() == {'version', 'name', 'packages', 'lakeDir', 'packagesDir', 'fixedToolchain'}
            and manifest['name'] == 'zpoonPublicClient', 'unexpected client dependency inventory')
    require(posixpath.normpath(client_dir / dependency) == str(package_dir), 'foreign client dependency')

    inputs = record.get('inputs')
    require(isinstance(inputs, dict) and inputs.keys() == package_hashes.keys(), 'client input inventory')
    require(inputs['lean-toolchain'] == client_toolchain_hash, 'client lean-toolchain input differs')
    config = public_consumer._client_config(public_consumer._path_requirement(str(package_dir)), [_TARGET])
    require(inputs['lakefile.toml'] == hashlib.sha256(config.encode('utf-8')).hexdigest(),
            'client lakefile.toml input differs')
    require(client_artifacts.valid_digest(inputs['lake-manifest.json']), 'client lake-manifest.json input digest')


def _binding_rows(actual, expected, roots):
    require(isinstance(actual, list) and len(actual) == sum(len(n['imports']) for n in expected.values()),
            'public import inventory')
    edges = ({'importer': name, **edge} for name in sorted(expected) for edge in expected[name]['imports'])
    toolchain_root = None
    for row, edge in zip(actual, edges, strict=True):
        require(isinstance(row, dict)
                and row.keys() == edge.keys() | {'artifact', 'artifact_root', 'artifact_sha256', 'available_regions'}
                and all(type(row[k]) is type(v) and row[k] == v for k, v in edge.items()), 'public import binding')
        owner = row['artifact_root']
        require(isinstance(owner, str) and (owner in roots or owner == 'toolchain'), 'client artifact owner')
        relative = PurePosixPath(*edge['module'].split('.')).with_suffix('.olean')
        path = _absolute(row['artifact'], 'client artifact path')
        if owner == 'toolchain':
            if toolchain_root is None:
                require(len(path.parts) > len(relative.parts) + 2, 'client toolchain artifact root')
                toolchain_root = path.parents[len(relative.parts) - 1]
                require(toolchain_root.parts[-2:] == ('lib', 'lean'), 'client toolchain artifact root')
            artifact_root = toolchain_root
        else:
            artifact_root = roots[owner]
        require(path == artifact_root / relative, 'client artifact path')
        regions = row['available_regions']
        require(isinstance(regions, list), 'client artifact regions')
        normalized = []
        for part in regions:
            require(isinstance(part, dict), 'client artifact regions')
            companion = _absolute(part.get('path'), 'client artifact regions')
            require(companion.parent == path.parent, 'client artifact region path')
            normalized.append(part | {'path': companion.name})
        yield row | {'artifact': path.name, 'available_regions': normalized}


def validate(record, *, root: Path, compiler_version: str) -> dict:
    """Check receipt consistency using only selected source files and retained metadata."""
    lean = checked_lean_toolchain(root, compiler_version)
    require(f"leanprover/lean4:{lean['release']}" == lean.get('toolchain') == public_consumer.TOOLCHAIN,
            'client artifact policy toolchain')
    package = root / 'lean'
    public_consumer.require_package(package)
    package = package.resolve()
    example = root / 'examples/public'
    expected = public_consumer._scan(example / f'{_CLIENT}.lean', package, client_module=_CLIENT)
    for name, node in expected.items():
        node['source'] = (f'{_CLIENT}.lean' if name == _CLIENT else
                          Path(node['source']).relative_to(package).as_posix())
    return _validate_retained(record, expected, public_consumer._input_hashes(package),
                              public_consumer._hash(example / 'lean-toolchain'), compiler_version)


def _validate_retained(record, expected, package_hashes, client_toolchain_hash, compiler_version):
    """Pure check of retained metadata against the independently selected identities."""
    require(isinstance(record, dict) and record.get('schema') == public_consumer.CLOSURE_SCHEMA, 'client schema')
    require(tuple(record.get(field) for field in ('client', 'target', 'toolchain', 'toolchain_version'))
            == (_CLIENT, _TARGET, public_consumer.TOOLCHAIN, compiler_version), 'wrong client')
    require(not any(m.startswith(('Zcash.Validation.', 'Zcash.Chain.', 'Ironwood.', 'Clean.')) for m in expected),
            'unexpected client orchestration dependency')

    executable = _absolute(record.get('executable'), 'client executable path')
    require(executable.parts[-5:] == ('client', '.lake', 'build', 'bin', _TARGET), 'client executable path')
    client_dir = executable.parents[3]
    package_dir = client_dir.with_name('dependency')
    require(record.get('package') == str(package_dir), 'foreign client dependency')
    _retained_inputs(record, client_dir, package_dir, package_hashes, client_toolchain_hash)

    sources = record.get('sources')
    require(isinstance(sources, dict) and sources.keys() == expected.keys(), 'public source/import mismatch')
    for name, node in expected.items():
        source = sources[name]
        where = (client_dir if name == _CLIENT else package_dir) / node['source']
        require(isinstance(source, dict) and source.keys() == node.keys() and source.get('source') == str(where)
                and all(type(source[k]) is type(v) and source[k] == v for k, v in node.items() if k != 'source'),
                'public source/import mismatch')

    # Pinned Lake split output policy: modules have four companions, legacy
    # sources have just the base olean. For package modules the selected source
    # headers, not any receipt flag, determine which applies. Other external
    # build modes are outside the coverage claim until independently selected.
    imported = {edge['module'] for node in expected.values() for edge in node['imports']}
    modes = {name: expected[name]['module_header'] for name in imported & expected.keys()}
    modes.update((name, True) for name in imported - expected.keys() if name.partition('.')[0] in _EXTERNAL_SPLIT)
    unscoped = sorted(imported - modes.keys())
    roots = {name: client_dir / '.lake/packages' / name / _BUILD for name in set(PACKAGE_MODULES.values())}
    roots['package'] = package_dir / _BUILD
    groups = client_artifacts.check(_binding_rows(record.get('bindings'), expected, roots), module_modes=modes)
    require(client_artifacts.valid_digest(record.get('executable_sha256')), 'external client binary identity')
    return {'modules': len(expected), 'artifactGroups': groups, 'executable': record['executable_sha256'],
            'artifactCoverage': 'partial recorded availability' if unscoped else 'complete recorded availability',
            'unscopedArtifactModules': unscoped,
            'artifactLoading': 'not verified',
            'inputHashes': {'package': 'checked', 'client': {'lean-toolchain': 'checked', 'lakefile.toml': 'checked',
                            'lake-manifest.json': 'unverified: raw bytes not retained'}},
            'manifestSelection': 'checked'}
