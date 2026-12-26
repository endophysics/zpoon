#!/usr/bin/env python3
"""Challenge the portable client reader in memory or through resealed archives."""

import argparse
from functools import partial
import json
from pathlib import Path
import subprocess
import sys
import tempfile

_CLIENT = 'RedPallasClient'
_CLIENT_FILE = 'client-portable.json'
_ROOTS = (_CLIENT, 'Zcash.Primitives.RedPallas', 'Zcash.Primitives.RedPallas.Proofs')


def _omit_transitive(obs):
    obs['sources'] = {name: {**obs['sources'][name], 'imports': []} for name in _ROOTS}
    obs['bindings'] = []


def _invent_source(obs):
    obs['sources'] = {**obs['sources'], 'Zcash.Primitives.RedPallas.Invented': obs['sources'][_CLIENT]}


def _explicit_imports(obs):
    return (i for i, edge in enumerate(obs['sources'][_CLIENT]['imports']) if not edge['implicit'])


def _explicit_bindings(obs):
    return (i for i, edge in enumerate(obs['bindings']) if edge['importer'] == _CLIENT and not edge['implicit'])


def _set_imports(obs, imports):
    sources = obs['sources']
    obs['sources'] = {**sources, _CLIENT: {**sources[_CLIENT], 'imports': imports}}


def _set_bindings(obs, *updates):
    bindings = obs['bindings'].copy()
    for index, fields in updates:
        bindings[index] = {**bindings[index], **fields}
    obs['bindings'] = bindings


def _flip_import_all(obs):
    i = next(_explicit_imports(obs))
    imports = obs['sources'][_CLIENT]['imports'].copy()
    fields = {'import_all': not imports[i]['import_all']}
    imports[i] = {**imports[i], **fields}
    _set_imports(obs, imports)
    _set_bindings(obs, (next(_explicit_bindings(obs)), fields))


def _swap(items, indices):
    i, j = next(indices), next(indices)
    result = items.copy()
    result[i], result[j] = result[j], result[i]
    return result


def _reorder(obs, *, coupled):
    obs['bindings'] = _swap(obs['bindings'], _explicit_bindings(obs))
    if coupled:
        _set_imports(obs, _swap(obs['sources'][_CLIENT]['imports'], _explicit_imports(obs)))


def _init_bindings(obs):
    return (i for i, edge in enumerate(obs['bindings']) if edge['module'] == 'Init')


def _edit_init(obs, **fields):
    _set_bindings(obs, (next(_init_bindings(obs)), fields))


def _region_inventory(obs, *, conflict):
    indices = _init_bindings(obs)
    i = next(indices)
    edge = obs['bindings'][i]
    regions = edge['available_regions']
    if not regions:
        # A build may omit every companion region. Introduce a compatible name
        # in one record (or conflicting hashes in two), not a minimum count.
        region = {'path': edge['artifact'] + '.server', 'sha256': '0' * 64}
        updates = [(i, {'available_regions': [region]})]
        if conflict:
            updates.append((next(indices), {'available_regions': [{**region, 'sha256': '1' * 64}]}))
        _set_bindings(obs, *updates)
    elif conflict:
        replacement = regions.copy()
        first = regions[0]
        digest = first['sha256']
        replacement[0] = {**first, 'sha256': ('1' if digest[0] == '0' else '0') + digest[1:]}
        _set_bindings(obs, (i, {'available_regions': replacement}))
    else:
        _set_bindings(obs, (i, {'available_regions': []}))


def _omit_package(obs):
    inputs = obs['package_inputs'].copy()
    del inputs['lake-manifest.json']
    obs['package_inputs'] = inputs


def _bad_source_hash(obs):
    node = {**obs['sources'][_CLIENT], 'source_sha256': '0' * 64}
    obs['sources'] = {**obs['sources'], _CLIENT: node}


def _bad_consumer_hash(obs):
    obs['inputs'] = {**obs['inputs'], 'lake-manifest.json': 'not-a-digest'}


_IMPORT_ALL = ('repaired-import-all', 'client source header', _flip_import_all)
_ARTIFACT = ('init-artifact-identity', 'client artifact identity', partial(_edit_init, artifact_sha256='0' * 64))
_CASES = (
    ('omitted-transitive-sources', 'client source closure', _omit_transitive),
    ('invented-source', 'client source closure', _invent_source),
    ('stale-client-source', 'client source header', _bad_source_hash),
    _IMPORT_ALL,
    ('repaired-import-order', 'client source header', partial(_reorder, coupled=True)),
    ('binding-order', 'client import bindings', partial(_reorder, coupled=False)),
    ('numeric-implicit-flag', 'client import bindings', partial(_edit_init, implicit=1)),
    _ARTIFACT,
    ('foreign-artifact-owner', 'client artifact owner', partial(_edit_init, artifact_root='foreign-runtime')),
    ('omitted-region-inventory', 'client region inventory', partial(_region_inventory, conflict=False)),
    ('conflicting-region-hash', 'client region inventory', partial(_region_inventory, conflict=True)),
    ('missing-package-input', 'client package inputs', _omit_package),
    ('malformed-schema', 'client selection', lambda obs: obs.update(schema=True)),
    ('wrong-toolchain', 'client selection', lambda obs: obs.update(toolchain='leanprover/lean4:stable')),
    ('boolean-build-duration', 'public client startup', lambda obs: obs.update(build_ms=False)),
    ('malformed-executable-hash', 'client executable digest', lambda obs: obs.update(executable_sha256=0)),
    ('malformed-consumer-hash', 'client consumer inputs', _bad_consumer_hash),
)


def _mutate(report, change):
    observation = report['observation'].copy()
    change(observation)
    return {**report, 'observation': observation}


def run(report, check):
    """Require the actual semantic refusals of an already accepted report's variants."""
    results = []
    for case, expected, change in _CASES:
        candidate = _mutate(report, change)
        try:
            check(candidate)
        except ValueError as error:
            refusal = str(error)
            if refusal != expected:
                raise ValueError(f'client control {case}: expected {expected!r}, got {refusal!r}') from error
        else:
            raise ValueError(f'client control {case}: accepted contradictory evidence')
        results.append({'case': case, 'refusal': refusal})
    return results


def _verify_archive(args, verify, archive, destination, pin, case, expected, kinds):
    result = subprocess.run(
        [sys.executable, '-B', str(verify), 'verify', '--data', str(destination),
         '--archive', str(archive), '--source-inventory', str(args.source_inventory),
         '--revision', args.revision, '--manifest-sha256', pin],
        capture_output=True, text=True,
    )
    lines = result.stderr.splitlines()
    kind, _, refusal = lines[-1].partition(': ') if lines else ('', '', '')
    if (result.returncode != 1 or result.stdout or not lines
            or lines[0] != 'Traceback (most recent call last):' or kind not in kinds or refusal != expected):
        raise ValueError(f'{case} with manifest {pin}: expected {expected!r}, '
                         f'got exit {result.returncode}\n{result.stderr}')
    return {'selectedManifestSha256': pin, 'status': result.returncode, 'exception': kind, 'refusal': refusal}


def _main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, required=True)
    parser.add_argument('--source-inventory', type=Path, required=True)
    parser.add_argument('--manifest-sha256', required=True)
    parser.add_argument('--revision', required=True)
    args = parser.parse_args()

    # Import the normal reader only on the CLI path; it imports run above.
    import review
    import review_transport as transport
    from history_source import identity, same, wire

    data = args.data.resolve()
    transport.require(transport.digest(data / review.MANIFEST) == args.manifest_sha256, 'original manifest pin')
    manifest = transport.load(data / review.MANIFEST)
    transport.require(transport.archive_files(data) == review.expected_files() | {review.MANIFEST},
                      'original evidence inventory')
    same(manifest, review.seal(data, args.source_inventory, args.revision), 'original evidence selection')
    review.check_client(data, transport.load(data / 'audit/inventory.json')['compiler'])
    original_files = manifest['files']
    files = {name: data / name for name in original_files}
    report = transport.load(files[_CLIENT_FILE])
    verify = Path(review.__file__).resolve()
    results = []
    with tempfile.TemporaryDirectory() as temporary:
        scratch = Path(temporary).resolve()
        changed = scratch / _CLIENT_FILE
        files[_CLIENT_FILE] = changed
        for case, refusal, change in (_IMPORT_ALL, _ARTIFACT):
            candidate = _mutate(report, change)
            transport.require(all(len(candidate['observation'][key]) == len(report['observation'][key])
                                  for key in ('sources', 'bindings')), f'{case}: changed summary counts')
            changed.write_bytes(wire(candidate))
            resealed = {**manifest, 'files': {**original_files, _CLIENT_FILE: identity(changed)}}
            archive = scratch / f'{case}.tar.xz'
            pin = transport.pack(archive, files, review.MANIFEST, wire(resealed))
            record = {'case': case, 'archive': identity(archive), 'manifestSha256': pin}
            if case == _ARTIFACT[0]:
                results.append({**record, **_verify_archive(
                    args, verify, archive, scratch / 'original-pin', args.manifest_sha256, case,
                    f'bad dependency: {review.MANIFEST}', ('ValueError',),
                )})
            results.append({**record, **_verify_archive(
                args, verify, archive, scratch / case, pin, case, refusal,
                ('ValueError', 'history_cases.CampaignError'),
            )})
    print(json.dumps(results, sort_keys=True))


if __name__ == '__main__':
    _main()
