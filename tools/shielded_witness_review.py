"""Issue or reconsume retained-witness evidence. No archive program is run.

Use a separately trusted copy of this reader and the independently supplied
SHA-256 of index.json. Verification checks the recorded observations, not the
omitted executables or a new proof elaboration / native campaign.
"""
from argparse import ArgumentParser, Namespace
from pathlib import Path
import json
import re
import shutil
import subprocess
import tempfile
import tomllib

import integrity
import public_consumer
import review_transport as transport
import shielded_witness_controls as bounded
import shielded_witness_history as history
import shielded_witness_reference as reference
import source_inventory as source
from lean_artifacts import checked_lean_toolchain
from lean_owners import locked_vendor_files
from review_transport import digest, load, require

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = 'zpoon.shielded-witness.review.v1'
ROLES = ('source', 'history', 'witnesses', 'controls')
LIMIT = 200_000_000
MANIFEST = 'role-inventory.json'
CONTROL_FILES = {'bounded.jsonl', 'merges.log', 'public.json', 'mutations.json', 'execution.json'}
EXCLUDED = {'sha', 'blake', 'branch', 'native', 'sdk'}
TIMINGS = 'maintenance/turnaround.json'


def write(path, data):
    with path.open('xb') as stream:
        stream.write(source.encoded(data))


def hex_digest(value):
    return isinstance(value, str) and re.fullmatch('[0-9a-f]{64}', value) is not None


def files(root):
    return {name: root/name for name in transport.archive_files(root)}


def record(path):
    return {'bytes': path.stat().st_size, 'sha256': digest(path)}


def inventory(paths):
    return {name: record(file) for name, file in paths.items()}


def source_slice(archive):
    # Not a build input. This historical timing report embeds the absolute
    # paths of other worktrees. Never rewrite its bytes under its old identity.
    source.selected_modules(ROOT)
    locked_vendor_files(ROOT, required=True)
    data = source.inventory(ROOT)
    withheld = {}
    if TIMINGS in data['files']:
        withheld[TIMINGS] = data['files'].pop(TIMINGS)
    entries = source.validate_inventory(data)
    paths = {name: ROOT/data['materialized_links'].get(name, name) for name in entries}
    manifest = transport.pack(archive, paths, source.INVENTORY, source.encoded(data), preserve_executable=True)
    return manifest, withheld


def public_record(report):
    """Keep the consumer's import/region identities, not workstation paths."""
    row, = load(report)
    for node in row['sources'].values():
        del node['source']
    for edge in row['bindings']:
        edge['artifact'] = Path(edge['artifact']).name
        for region in edge['available_regions']:
            region['path'] = Path(region['path']).name
    for name in ('executable', 'package', 'manifest'):
        del row[name]
    return row


def check_public(root, observed, *, target='witness_client', client='WitnessClient'):
    require(observed['schema'] == 'zpoon.public-consumer.closure.v3' and observed['target'] == target
            and observed['client'] == client and hex_digest(observed['executable_sha256']), 'public client')
    checked_lean_toolchain(root, observed['toolchain_version'])
    require(observed['toolchain'] == (root/'lean/lean-toolchain').read_text().strip(), 'consumer toolchain')
    require(observed['package_inputs'] == {n: digest(root/'lean'/n) for n in
            ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')}, 'dependency pins')
    nodes = public_consumer._scan(root/'examples/public'/f'{client}.lean', root/'lean', client_module=client)
    for node in nodes.values():
        del node['source']
    require(nodes == observed['sources'], 'consumer transitive source or import mismatch')
    edges = [{'importer': name, **edge} for name, node in sorted(nodes.items()) for edge in node['imports']]
    resolved = {}
    for edge, binding in zip(edges, observed['bindings'], strict=True):
        require(edge == {k: binding[k] for k in edge}, 'import order or phase mismatch')
        base = edge['module'].split('.')[-1]
        require(binding['artifact'] == base + '.olean' and hex_digest(binding['artifact_sha256']), 'resolved import')
        if edge['module'] in nodes:
            require(binding['artifact_root'] == 'package', 'foreign project artifact')
        for region in binding['available_regions']:
            require(region['path'] in {base + s for s in ('.olean.server', '.olean.private', '.ir', '.ir.sig')}
                    and hex_digest(region['sha256']), 'bad artifact region')
        artifacts = [binding[key] for key in ('artifact_root', 'artifact_sha256', 'available_regions')]
        require(resolved.setdefault(edge['module'], artifacts) == artifacts, 'inconsistent resolutions')
    require(0 <= observed['linked']['elapsed_ms'] <= observed['linked']['timeout_seconds'] * 1000,
            'missing linked consumer observation')
    return {'sources': len(nodes), 'resolvedEdges': len(edges)}


def proof_record(root):
    contract = integrity.read_contract(root/'requirements/current-contract.json')
    require(not contract['integrity']['violations'], 'contract reports violations')
    scope = 'Zcash.Chain.Historical.Witness.'
    names = {scope + name for name in (
        'Accepted.inclusion', 'Accepted.historicalAnchor', 'Accepted.track_iff', 'action_path', 'recheck_iff',
        'update_checked', 'added_eq_track', 'update_split', 'update_no_events', 'query_absent_iff',
        'query_present_iff', 'Counterexample.sourceReadback', 'Absent.adjacent', 'Absent.extend_iff',
        'candidateFreshFromHistory', 'retain_available', 'view_at_cut', 'follow_published', 'shared_after_switch',
        'Observer.select_live_after_attempt', 'Observer.select_common_cut', 'Observer.follow_switch')}
    names.update('Zcash.Pools.Orchard.NoteTree.Witness.' + name for name in
                 ('lookup_iff', 'append_split', 'append_failure_iff', 'Inclusion.root_equation'))
    entries = {row['name_text']: row for row in contract['declarations'] if row['name_text'] in names}
    require(entries.keys() == names, f'missing proof entries: {names - entries.keys()}')
    require(all(row['exported'] and row['kind'] == 'thm' and hex_digest(row['type_digest'])
                for row in entries.values()), 'not an exported theorem')
    return {'contract': contract['digest'], 'theorems': {name: {'typeSha256': row['type_digest'],
            'axioms': row['axioms']} for name, row in entries.items()}}


def excluded(inputs, run, public, lean):
    launch, provenance = load(run/'launch.json'), load(inputs/'provenance.json')
    binaries = launch['executables']
    require(binaries.keys() == EXCLUDED and launch['architecture'] == provenance['architecture'], 'actor inventory')
    names = {name: row['path'] for name, row in binaries.items()}
    require(launch['commands'] == {'branch': [names[n] for n in ('branch', 'sha', 'blake', 'native')] +
            ['initialize.jsonl', 'native'], 'native': [names['native'], '--primitives', '--profile', 'profile.json',
            '--prefix-index', 'prefix.index.jsonl'], 'sdk': [names['sdk']]}, 'actor command mismatch')
    prior = provenance['priorToolchains']
    host = re.search(r'^host: (\S+)$', prior['rustc'], re.M).group(1)
    require(host in prior['lean'], 'retained compiler targets disagree')
    binaries = dict(binaries, miner=provenance['miner'], lean=lean)
    rows = {name: {**row, 'architecture': launch['architecture']} for name, row in binaries.items()}
    rows.update({'retained/' + name: {**row, 'architecture': host.split('-')[0]}
                 for name, row in provenance['prior']['binaries'].items()})
    rows['witness_client'] = {'sha256': public['executable_sha256'],
                              'architecture': public['toolchain_version'].split(', ')[1].split('-')[0]}
    for name, row in rows.items():
        require(hex_digest(row['sha256']) and row['architecture'] and row.get('bytes', 1) > 0
                and Path(row.get('path', name)).name == row.get('path', Path(name).name), 'missing executable identity')
    return rows


def check_run(root, inputs, run, controls, *, issuing=False):
    readers = {}
    for module in (bounded, history, reference):
        script = Path(module.__file__)
        readers[script.name] = digest(script)
        require(digest(root/'tools'/script.name) == readers[script.name], f'wrong witness checker: {script.name}')
    deps = tomllib.loads((root/'crates/offline-native/Cargo.lock').read_text())['package']
    versions = {k: [pkg['version'] for pkg in deps if pkg['name'] == k] for k in ('orchard', 'incrementalmerkletree')}
    require(versions == {'orchard': ['0.16.0'], 'incrementalmerkletree': ['0.9.0']}, 'comparison lock')
    require(digest(inputs/'profile.json') == digest(root/'profiles/configured-regtest-nu63.json'), 'profile binding')
    public = load(controls/'public.json')
    execution = load(controls/'execution.json')
    checked_lean_toolchain(root, execution['version'])
    require(execution['driver'] == digest(root/'lean/Tests/ShieldedWitness.lean'), 'bounded driver identity')
    require(execution['sdkSource'] == digest(root/'crates/offline-native/examples/shielded_witness.rs'), 'SDK source')
    for name in ('stderr.log', 'native.stderr.log', 'sdk.stderr.log'):
        require((run/name).read_bytes() == b'', 'actor diagnostics')
    history.verify(Namespace(inputs=inputs, output=run))
    mutations = controls/'mutations.json'
    with tempfile.TemporaryDirectory() as tmp:
        report = mutations if issuing else Path(tmp)/'rebound.json'
        history.challenge(Namespace(inputs=inputs, output=run, report=report))
        if not issuing:
            require(report.read_bytes() == mutations.read_bytes(), 'rebound mutation results differ')
    require(transport.archive_files(controls) - {MANIFEST} == CONTROL_FILES, 'control inventory')
    return {'readers': readers, 'sdk': versions, 'history': load(run/'launch.json')['counts'],
            'bounded': bounded.verify(controls/'bounded.jsonl', controls/'merges.log'),
            'public': check_public(root, public), 'proofs': proof_record(root),
            'excludedExecutables': excluded(inputs, run, public, execution['lean'])}


def issue(args):
    out = args.destination.absolute()
    require(not out.exists() and not out.is_symlink(), 'use a fresh review directory')
    inputs, run = args.inputs.resolve(), args.run.resolve()
    with tempfile.TemporaryDirectory(dir=out.parent) as temp:
        work = Path(temp).resolve()
        review = work/'issued'
        review.mkdir()
        controls = work/'controls'
        controls.mkdir()
        shutil.copyfile(args.bounded, controls/'bounded.jsonl')
        shutil.copyfile(args.trace, controls/'merges.log')
        write(controls/'public.json', public_record(args.public))

        def lean(option):
            return subprocess.check_output(['lean', option], cwd=ROOT/'lean', text=True).strip()
        write(controls/'execution.json', {'lean': history.binary_identity(Path(lean('--print-prefix'))/'bin/lean'),
              'version': lean('--version'), 'driver': digest(ROOT/'lean/Tests/ShieldedWitness.lean'),
              'sdkSource': digest(ROOT/'crates/offline-native/examples/shielded_witness.rs')})
        checks = check_run(ROOT, inputs, run, controls, issuing=True)
        roles = {}
        for role, folder in zip(ROLES, (ROOT, inputs, run, controls), strict=True):
            archive = review/f'{role}.tar.xz'
            if role == 'source':
                manifest, withheld = source_slice(archive)
            else:
                paths = files(folder)
                data = source.encoded({'schema': SCHEMA, 'role': role, 'files': inventory(paths)})
                manifest = transport.pack(archive, paths, MANIFEST, data)
            require(archive.stat().st_size <= LIMIT, f'oversize {role}')
            roles[role] = {**record(archive), 'inventorySha256': manifest}
        write(review/'index.json', {'schema': SCHEMA, 'roles': roles, 'checks': checks,
              'withheldMetadata': withheld,
              'reader': 'tools/shielded_witness_review.py', 'readerSha256': digest(Path(__file__))})
        review.rename(out)
    print('index.json', digest(out/'index.json'))


def verify(args):
    folder = args.directory.resolve()
    require(transport.archive_files(folder) == {'index.json', *(f'{role}.tar.xz' for role in ROLES)}, 'review inventory')
    require(digest(folder/'index.json') == args.index_sha256, 'untrusted index')
    index = load(folder/'index.json')
    require(index['schema'] == SCHEMA and set(index['roles']) == set(ROLES), 'wrong review roles')
    require(index['reader'] == 'tools/shielded_witness_review.py' and index['readerSha256'] == digest(Path(__file__)),
            'use the selected review reader')
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp).resolve()
        for role in ROLES:
            archive = folder/f'{role}.tar.xz'
            out = base/role
            item = index['roles'][role]
            require(archive.stat().st_size <= LIMIT and item == {**record(archive), 'inventorySha256': item['inventorySha256']},
                    f'bad archive identity: {role}')
            is_source = role == 'source'
            name = source.INVENTORY if is_source else MANIFEST
            transport.unpack(archive, out, name, item['inventorySha256'], preserve_executable=is_source)
            if is_source:
                manifest = source.verify(out, out/name)
                require(manifest['external'] == {'vendor/zebra': history.PIN}, 'source reference revision')
                require(TIMINGS not in manifest['files'] and set(index['withheldMetadata']) <= {TIMINGS}
                        and all(hex_digest(row['sha256']) for row in index['withheldMetadata'].values()),
                        'unexpected source omission')
                require(digest(out/index['reader']) == index['readerSha256'], 'issued reader differs')
            else:
                members = files(out)
                del members[name]
                require(load(out/name) == {'schema': SCHEMA, 'role': role, 'files': inventory(members)},
                        f'incomplete {role} role')
            for path in out.rglob('*'):
                if path.is_file():
                    with path.open('rb') as stream:
                        require(stream.read(4) not in (b'\x7fELF', b'\xcf\xfa\xed\xfe', b'\xfe\xed\xfa\xcf',
                                b'\xca\xfe\xba\xbe', b'\xca\xfe\xba\xbf'), f'executable content: {path.name}')
        checks = check_run(*(base/role for role in ROLES))
        require(source.encoded(checks) == source.encoded(index['checks']), 'review claim identity or coverage drift')
        print(json.dumps({k: checks[k] for k in ('bounded', 'public', 'history')}, sort_keys=True))
        print('checked review', args.index_sha256)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    build = commands.add_parser('issue')
    for name in ('inputs', 'run', 'bounded', 'trace', 'public', 'destination'):
        build.add_argument(name, type=Path)
    build.set_defaults(action=issue)
    read = commands.add_parser('verify')
    read.add_argument('directory', type=Path)
    read.add_argument('--index-sha256', required=True)
    read.set_defaults(action=verify)
    args = parser.parse_args()
    args.action(args)
