#!/usr/bin/env python3
"""Issue or reconsume NU8 individual RedPallas observations, never execute a delivered binary."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import integrity
import public_consumer
import review_transport as transport
import source_inventory
from lean_owners import locked_vendor_files
from pallas import inventory
import client_artifacts
from nu8_inputs import FIRST, CHILDREN
from nu8_inputs_native import LOCKS, PINS
import nu8_primitive
import nu8_route
from nu8_route_compare import digest, require, wire
from nu8_route_inputs import PREFIX, PRODUCER, RETAINED, capsule, file_info, new_cases
import primitive
import review as historical

BASE = 'd8f0e6ec3e3aee4ac98d920cffea721398abcea3'
PORT = '80523d1b2e01042d2e5f8cf10d6fa922ed9401ef'
SCHEMA = 'nu8-redpallas-review-v1'
MANIFEST = 'manifest-sha256.json'
ROLES = ('proofs', 'witnesses', 'routes')
INDEX = 'index.json'
COMPOSITION = 'NU8RedPallasComposition'
LANES = tuple(f'{route}-{mode}' for route in ('acceptance', 'selection') for mode in ('default', 'serial', '1', '4'))
ACCEPT = 'Zcash.Experimental.NU8.Acceptance.RedPallas.'
CLAIMS = {'claim:nu8-acceptance:redpallas-pure': ACCEPT + 'validate_recorded',
          'claim:nu8-acceptance:redpallas-staged': ACCEPT + 'validateM_recorded',
          'claim:nu8-selection:redpallas-publication': ACCEPT + 'publication'}


def selected_frames(session):
    """Preserve complete wire lines from genuine provider runs, not fault-injected comparisons."""
    steps = transport.load(session / 'readback.json')['steps']
    keep = ('mixed', 'replacement', 'shielded-only', 'action-invalid', 'binding-invalid', 'action-repeated', 'proof-invalid')
    expected = {steps[k]['request'] for k in keep}
    require(len(expected) == len(keep), 'ambiguous selected requests')
    with (session / 'requests.jsonl').open('rb') as qs, (session / 'stdout.jsonl').open('rb') as rs:
        next(rs)  # initialization
        for q, r in zip(qs, rs, strict=True):
            fingerprint = sha256(q).hexdigest()
            if fingerprint in expected:
                expected.remove(fingerprint)
                yield r
    require(not expected, 'missing original worker response')


def project_clients(path, dest):
    """Keep every source/import edge and artifact digest, not a local staging path."""
    reports = transport.load(path)
    require([r['target'] for r in reports] == ['redpallas_client', COMPOSITION], 'wrong client selection')
    for r in reports:
        data = {k: r[k] for k in historical.CLIENT_FIELDS if k in r}
        if r['target'] == COMPOSITION:
            data['olean_sha256'] = r['olean_sha256']
        for source in data['sources'].values():
            del source['source']
        for edge in data['bindings']:
            edge['artifact'] = Path(edge['artifact']).name
            for region in edge['available_regions']:
                region['path'] = Path(region['path']).name
        name = 'client-portable.json' if r['target'] == 'redpallas_client' else 'composition.json'
        (dest / name).write_bytes(wire({'original': file_info(path), 'observation': data}))


def clients(proofs, compiler):
    raw = historical.check_client(proofs, compiler, challenge=True)
    report = transport.load(proofs / 'composition.json')
    require(report['original'] == transport.load(proofs / 'client-portable.json')['original'], 'mixed client observations')
    client = report['observation']
    require(client['target'] == client['client'] == COMPOSITION and client['toolchain_version'] == compiler['version']
            and client['toolchain'] == public_consumer.TOOLCHAIN and client_artifacts.valid_digest(client['olean_sha256']),
            'composition client identity')
    linked = transport.load(proofs / 'client-portable.json')['observation']
    require(all(client[k] == linked[k] for k in ('inputs', 'package_inputs', 'schema')), 'foreign client package')
    source = ROOT / 'examples/downstream' / (COMPOSITION + '.lean')
    nodes = public_consumer._scan(source, ROOT / 'lean', client_module=COMPOSITION)
    for node in nodes.values():
        del node['source']
    require(digest(nodes) == digest(client['sources']), 'composition client source edges')
    bindings = client['bindings']
    expected = [dict(importer=n, **edge) for n in sorted(nodes) for edge in nodes[n]['imports']]
    actual = [{k: v for k, v in edge.items() if k not in historical.ARTIFACT_FIELDS} for edge in bindings]
    require(digest(actual) == digest(expected), 'composition client import substitution')
    return {'primitive': raw['artifactGroups'], 'controls': len(raw['controls']),
            'composition': client_artifacts.check(bindings)}


def selection(root):
    contract = integrity.read_contract(root / 'requirements/current-contract.json')
    require(not contract['integrity']['violations'], 'invalid selected contract')
    require({c['id']: c['declaration'] for c in contract['claims'] if c['id'] in CLAIMS} == CLAIMS,
            'missing acceptance or publication endpoint')
    return contract['digest']


def manifest(folder):
    files = transport.archive_files(folder) - {MANIFEST}
    return {'files': {name: file_info(folder / name) for name in sorted(files)},
            'empty': sorted(d.relative_to(folder).as_posix() for d in folder.rglob('*')
                            if d.is_dir() and not any(d.iterdir()))}


def source_slice(archive, inventory_path):
    """Keep the entire qualification closure; withhold unrelated host-path timing data."""
    source_inventory.selected_modules(ROOT)
    locked_vendor_files(ROOT, required=True)
    record = source_inventory.inventory(ROOT)
    name = 'maintenance/turnaround.json'
    omitted = {name: record['files'].pop(name)}
    source_inventory.validate_inventory(record)
    data = source_inventory.encoded(record)
    files = {path: ROOT / record['materialized_links'].get(path, path) for path in record['files']}
    transport.pack(archive, files, source_inventory.INVENTORY, data, preserve_executable=True)
    inventory_path.write_bytes(data)
    return omitted


def pack(evidence, out, revision):
    require(re.fullmatch('[a-f0-9]{40}', revision) is not None, 'expected full revision')
    out.mkdir()
    record = {'schema': SCHEMA, 'base': BASE, 'main': PORT, 'revision': revision, 'contract': selection(ROOT),
              'status': 'retained observations; binaries, native build caches and Lake artifacts excluded',
              'archives': {}}
    source = out / 'source.tar.xz'
    record['withheld'] = source_slice(source, out / source_inventory.INVENTORY)
    record['inventory'] = file_info(out / source_inventory.INVENTORY)
    record['archives']['source'] = file_info(source)
    for role in ROLES:
        folder = evidence / role
        seal = manifest(folder)
        files = {name: folder / name for name in seal['files']}
        for path in files.values():
            require(not (path.stat().st_mode & 0o111), f'executable evidence: {path.name}')
        archive = out / (role + '.tar.xz')
        pin = transport.pack(archive, files, MANIFEST, wire(seal))
        record['archives'][role] = dict(file_info(archive), manifest=pin)
    require(all(v['bytes'] <= historical.LIMIT for v in record['archives'].values()), 'oversized archive')
    (out / INDEX).write_bytes(wire(record))
    return file_info(out / INDEX)


def extract(delivery, pin, out):
    require(transport.digest(delivery / INDEX) == pin, 'unselected index')
    record = transport.load(delivery / INDEX)
    require((record['schema'], record['base'], record['main']) == (SCHEMA, BASE, PORT), 'wrong review lineage')
    require(set(record['archives']) == {'source', *ROLES}, 'review role inventory')
    require(set(record['withheld']) == {'maintenance/turnaround.json'}, 'unexpected withheld member')
    inventory_path = delivery / source_inventory.INVENTORY
    require(file_info(inventory_path) == record['inventory'], 'source inventory identity')
    out.mkdir()
    for role in ('source', *ROLES):
        archive = delivery / (role + '.tar.xz')
        entry = record['archives'][role]
        require(entry['bytes'] <= historical.LIMIT and file_info(archive) == {k: entry[k] for k in ('sha256', 'bytes')},
                f'{role} archive identity')
        if role == 'source':
            source_inventory.relocate(archive, out / 'nu8', inventory_path)
        else:
            folder = out / role
            transport.unpack(archive, folder, MANIFEST, entry['manifest'])
            seal = transport.load(folder / MANIFEST)
            for name in seal['empty']:
                (folder / transport.relative(name)).mkdir(parents=True)
            require(digest(manifest(folder)) == digest(seal), f'{role} detached inventory')
    return record


def native_witnesses(source, products, shielded, typed):
    """Tie each sidecar to the actual issued provider streams, including negatives."""
    metadata = transport.load(products / 'programs.json')
    programs = metadata['programs']
    require(metadata['locks'] == LOCKS and all(transport.digest(source / k) == v for k, v in LOCKS.items()),
            'different fixture dependency closure')
    require(programs.keys() == PINS.keys() | {'typed'} and all(programs[k]['sha256'] == v for k, v in PINS.items()),
            'different witness producer')
    for role, pin in [('typed', typed), ('shielded', shielded)]:
        require(all(programs[role][k] == pin[k] for k in ('sha256', 'bytes')), 'different comparator: ' + role)
    with (products / 'shielded.requests.jsonl').open('rb') as qs, (products / 'shielded.replies.jsonl').open('rb') as rs:
        for case in (*FIRST, *CHILDREN, 'shielded-only'):
            for row in transport.load(products / (case + '.native.json'))['shielded']:
                require(digest(json.loads(qs.readline())) == digest(row['request']) and
                        digest(json.loads(rs.readline())) == digest(row), 'different original provider exchange: ' + case)
        require(not qs.read(1) and not rs.read(1), 'surplus provider exchange')


def verify(delivery, pin, out):
    record = extract(delivery, pin, out)
    source, proofs, routes, witnesses = (out / k for k in ('nu8', 'proofs', 'routes', 'witnesses'))
    # Use this independently selected checkout for the readers, never an
    # imported Python file or native artifact from the archive.
    for name, item in transport.load(source / source_inventory.INVENTORY)['files'].items():
        if name.startswith(('tools/', 'lean/', 'examples/', 'crates/', 'requirements/')):
            require(file_info(ROOT / name) == {k: item[k] for k in ('sha256', 'bytes')}, 'different selected source: ' + name)
    locked_vendor_files(source, required=True)
    source_inventory.selected_modules(source)
    require(selection(source) == record['contract'], 'logical contract digest')
    compiler = transport.load(proofs / 'nu8-redpallas/inventory.json')['compiler']
    audits = {k: inventory.verify_audit(k, proofs / folder, out, compiler)
              for k, folder in [('nu8-redpallas', 'nu8-redpallas'), ('nu8-historical', 'redpallas')]}
    api = clients(proofs, compiler)
    products = witnesses / 'products'
    subprocess.run([sys.executable, '-B', str(ROOT / 'tools/redpallas/nu8_inputs.py'), 'read', '--portable-tree',
                    '--inputs', str(witnesses / 'inputs'), '--output', str(products)], check=True, stdout=subprocess.PIPE)
    path = routes / 'route-inputs.json'
    cases, providers, fixtures = capsule(path, transport.digest(path))
    require(providers['producer'] == PRODUCER, 'reference producer identity')
    for role, (root, name, pin) in PREFIX.items():
        location = source if root == 'source' else witnesses / 'inputs'
        require(providers[role] == pin == transport.digest(location / name), 'worker prefix identity: ' + role)
    for name, (_, _, q, r) in RETAINED.items():
        previous = providers['observations'][name]
        require((previous['request'], previous['response']) == (q, r), 'reference observation identity: ' + name)
    for name, item in providers['dependencies'].items():
        require(file_info(source / transport.relative(name)) == item, 'different native dependency: ' + name)
    fresh, ids = new_cases(products, {k: case for k, case in cases.items() if k not in fixtures['cases']},
                           fixtures['manifest']['sha256'])
    require(ids == fixtures and fresh == cases, 'worker and independent input products disagree')
    sessions = [routes / name for name in LANES]
    anchor = proofs / 'compiled-identities.json'
    require(anchor.is_file(), 'compiled worker record')
    compiled = transport.load(anchor)
    require(isinstance(compiled, dict), 'compiled worker record')
    ledgers, versions, workers = {}, {}, {}
    for session in sessions:
        result = nu8_route.verify(session, cases, providers, fixtures, compiled=compiled)
        require(session.name == result['entrypoint'] + '-' + result['mode'], 'substituted worker lane')
        identity = transport.load(session / 'identity.json')
        require(identity['tools']['lean'] == compiler['version'] and
                identity['tools']['dependencies'] == file_info(source / 'lean/lake-manifest.json'), 'worker toolchain')
        require(identity['relaySource'] == file_info(ROOT / 'tools/redpallas/nu8_route_proxy.py'), 'relay mismatch')
        ledgers[session.name] = result['ledger']
        versions[session.name] = result['versions']
        workers[result['entrypoint']] = result['worker']
    summary = nu8_route.matrix(sessions, compiled=compiled)
    require(digest(summary) == digest(transport.load(routes / 'comparison.json')), 'mode comparison mismatch')
    primitive_dir = witnesses / 'primitive'
    controls = primitive.controls(primitive_dir / 'raw')
    traces = primitive_dir / 'originals.jsonl'
    require(traces.read_bytes() == b''.join(selected_frames(routes / 'acceptance-serial')), 'foreign signature replay')
    programs = transport.load(primitive_dir / 'raw/report.json')['programs']
    native = providers['programs']['shielded']
    native_witnesses(source, products, native, programs['typed'])
    v7 = nu8_primitive.readback(primitive_dir / 'v7', [traces], programs, {k: native[k] for k in ('sha256', 'bytes')})
    return {'revision': record['revision'], 'contract': record['contract'], 'scope': record['status'],
            'audits': audits, 'clients': api, 'raw': controls['pristine'], 'rawControls': len(controls['controls']),
            'v7': v7, 'routes': summary['lanes'], 'published': summary['published'],
            'ledgers': ledgers, 'signatureVersions': versions, 'workers': workers, 'compiledIdentities': file_info(anchor)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='operation', required=True)
    for name in ('pack', 'verify'):
        cmd = modes.add_parser(name)
        cmd.add_argument('directory', type=Path)
        cmd.add_argument('--out', type=Path, required=True, help='fresh directory')
        cmd.add_argument('--revision' if name == 'pack' else '--index-sha256', required=True)
    args = parser.parse_args()
    folder = args.directory.resolve(strict=True)
    out = args.out.absolute()
    result = pack(folder, out, args.revision) if args.operation == 'pack' else verify(folder, args.index_sha256, out)
    sys.stdout.buffer.write(wire(result))


if __name__ == '__main__':
    main()
