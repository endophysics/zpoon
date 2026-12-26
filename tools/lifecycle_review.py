"""Issue or reconsume a configured lifecycle slice with the retained-witness transport.

Use a trusted copy of this reader and an independently supplied index digest.
No code or binary from the archive runs. Proof and executable identities are
records; the original Lean, SDK and proof executions are not repeated.
"""
from argparse import ArgumentParser, Namespace
from pathlib import Path
import json
import shutil
import subprocess
import tempfile

import integrity
import lifecycle_controls as controls
import lifecycle_history as route
import lifecycle_notes as notes
import observations
import review_transport as transport
import shielded_witness_controls as bounded
import shielded_witness_review as review
import source_inventory as source
from lean_artifacts import module_files
from review_transport import digest, load, require

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = 'zpoon.lifecycle.review.v1'
ROLES = ('source', 'history', 'openings', 'route', 'proofs')
READER = 'tools/lifecycle_review.py'
PACKAGE = 'Zcash.Chain.Historical.Lifecycle'


def check_proofs(root, folder):
    contract = integrity.read_contract(root/'requirements/current-contract.json')
    audit = load(folder/'audit.json')
    require(not contract['integrity']['violations'] and contract['digest'] == audit['contract'], 'audit selection')
    entries = {row['name_text']: row for row in contract['declarations']}
    public = {name for name, row in entries.items() if row['home_module'].startswith(PACKAGE)
              and row['kind'] == 'thm' and row['exported']}
    require(public and public == audit['selected'].keys(), 'public theorem inventory')
    for name in public:
        row = audit['selected'][name]
        require(entries[name]['type_digest'] == row['typeDigest'] == integrity.digest(row['type'])
                and sorted(entries[name]['axioms']) == row['axioms']
                and set(row['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}, name)
    closure = {n for row in audit['selected'].values() for n in row['closure']}
    require(closure == audit['owned'].keys(), 'private proof closure')
    for name, row in audit['owned'].items():
        require(row['type'] == entries[name]['type_digest'] and row['home'] == entries[name]['home_module']
                and set(row['dependencies']) <= closure, 'owned dependency mismatch: ' + name)
    modules = {r['home_module'] for r in entries.values() if r['home_module'].startswith(PACKAGE)}
    require(modules | {'Tests.Lifecycle', 'Tests.LifecyclePath'} == audit['companionGroups'].keys(),
            'audited module inventory')
    kinds = set(module_files(Path('module.olean'))) | {'.ilean', '.trace'}
    for group in audit['companionGroups'].values():
        require(group.keys() == kinds and all(review.hex_digest(r['sha256']) and r['bytes'] > 0
                                              for r in group.values()), 'artifact group')
    for name in ('check', 'audit', 'endpoints', 'installed', 'controls', 'docs-check', 'config-check'):
        require((folder/f'{name}.exit').read_text().strip() == '0', 'unsuccessful ' + name)
        for suffix in ('command', 'stdout', 'stderr'):
            transport.regular(folder/f'{name}.{suffix}')
    require(contract['digest'] in (folder/'check.stdout').read_text(), 'missing check receipt')
    client = review.public_record(folder/'installed.json')
    checked = review.check_public(root, client, target='lifecycle_client', client='LifecycleClient')
    checked['executableSha256'] = client['executable_sha256']
    return dict(selected=contract['digest'], public=checked, audited=sorted(public),
                bounded=bounded.verify(folder/'bounded/bounded.jsonl', folder/'bounded/merges.log'))


def check_notes(root, inputs, folder):
    capture = load(folder/'evidence.json')
    report = load(folder/'notes.json')
    require(capture['scope'] == notes.ROLE and report == load(folder/'run.stdout')
            and digest(folder/'notes.json') == digest(inputs/'controlled-notes.json'), 'controlled input mismatch')
    for path, identity in capture['sources'].items():
        require(review.record(root/transport.relative(path)) == identity, 'controlled source: ' + path)
    for transcript in [*capture['transcripts'].values(), capture['outputs']]:
        for name, identity in transcript.items():
            require(review.record(folder/transport.relative(name)) == identity, 'controlled output: ' + name)
    blocks, events, counts, retained = notes.read_corpus(inputs)
    record = load(folder/'inputs.json')
    require(record['blocks'] == blocks, 'controlled raw inputs')
    for name, identity in record['supporting'].items():
        require(review.record(inputs/transport.relative(name)) == identity, 'controlled support: ' + name)
    require(notes.check_retained_exchanges(inputs, blocks) == capture['exchanges'], 'retained original projection')
    roots = notes.check_cuts(report['treeCuts'], counts, retained)
    notes.check_notes(report, events, roots)
    require(notes.challenge(report, events, roots) == capture['comparisonControls'], 'controlled refusals')
    return report, events, capture


def readback(root, history, openings, run, proofs):
    require(digest(history/'profile.json') == digest(root/'profiles/configured-regtest-nu63.json'), 'profile')
    for line in (run/'source-identities.stdout.log').read_text().splitlines():
        sha, file = line.split()
        require(digest(root/transport.relative(file)) == sha, 'route source: ' + file)
    report, events, capture = check_notes(root, history, openings)
    observed = run/'observed'
    with tempfile.TemporaryDirectory() as tmp:
        results = Path(tmp)/'rebound.json'
        # Includes the unchanged comparison before replaying each substitution.
        route.challenge(Namespace(inputs=history, output=observed, report=results))
        require(load(results) == load(run/'controls.json'), 'route control coverage')
    journal = {r['step']: r['evidence'] for r in route.read_rows(observed/'lifecycle.jsonl')}
    checks = controls.challenge(report, journal, events, load(history/'profile.json')['consensus']['activations'])
    require(checks == load(proofs/'join.stdout'), 'assignment or activation coverage')
    launch = load(observed/'launch.json')
    for actor in launch['executables'].values():
        require(actor['sha256'] in (run/'identities.log').read_text(), 'unbound native actor')
    return dict(proofs=check_proofs(root, proofs), history=launch['counts'], architecture=launch['architecture'],
                controlled=len(report['notes']), assignment=checks, native=capture['native'],
                executables=launch['executables'], controlledChecks=capture['comparisonControls'])


def members(base, role):
    if role == 'history':
        return review.files(base/'route/inputs')
    if role == 'route':
        result = {'observed/'+name: path for name, path in review.files(base/'route/observed').items()}
        result.update({p.name: p for p in (base/'route').iterdir() if p.suffix in ('.log', '.json')
                       and not p.name.startswith(('first-', 'second-'))})
        return result
    if role == 'openings':
        return {name: p for name, p in review.files(base/'notes').items()
                if '.first.' not in name and '.second.' not in name}
    return review.files(base/'proof')


def issue(args):
    base, out = args.evidence.resolve(), args.destination.absolute()
    require(not out.exists() and not out.is_symlink(), 'use a fresh destination')
    closure = observations.source_inventory(ROOT)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        review_dir = Path(tmp).resolve()/'issued'
        review_dir.mkdir()
        roles = {}
        for role in ROLES:
            archive = review_dir/f'{role}.tar.xz'
            if role == 'source':
                manifest, withheld = review.source_slice(archive)
            else:
                paths = members(base, role)
                data = source.encoded(dict(schema=SCHEMA, role=role, files=review.inventory(paths)))
                manifest = transport.pack(archive, paths, review.MANIFEST, data)
            require(archive.stat().st_size <= review.LIMIT, 'oversize role: ' + role)
            roles[role] = dict(**review.record(archive), inventorySha256=manifest)
        account = review_dir/'HANDOFF.md'
        shutil.copyfile(base/'HANDOFF.md', account)
        revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
        launch = load(base/'route/observed/launch.json')
        review.write(review_dir/'index.json', dict(schema=SCHEMA, roles=roles, reader=READER,
            readerSha256=digest(Path(__file__)), account=review.record(account), revision=revision,
            base=load(base/'route/qualification.json')['sourceBase'], contract=load(base/'proof/audit.json')['contract'],
            sourcePolicy=observations.SOURCE_POLICY, sourceClosure=observations.source_digest(closure),
            zebraContent=dict(closure)['vendor/zebra'], withheldMetadata=withheld,
            architecture=launch['architecture'], observations=launch['counts']))
        review_dir.rename(out)
    print(digest(out/'index.json'))


def verify(args):
    folder = args.directory.resolve()
    require(transport.archive_files(folder) == {'index.json', 'HANDOFF.md', *(f'{role}.tar.xz' for role in ROLES)},
            'review inventory')
    require(digest(folder/'index.json') == args.index_sha256, 'untrusted index')
    index = load(folder/'index.json')
    require(index['schema'] == SCHEMA and set(index['roles']) == set(ROLES) and index['reader'] == READER
            and digest(Path(__file__)) == index['readerSha256'] and review.record(folder/'HANDOFF.md') == index['account'],
            'reader or account identity')
    for role, record in index['roles'].items():
        archive = folder/f'{role}.tar.xz'
        require(archive.stat().st_size <= review.LIMIT and record == dict(**review.record(archive),
                inventorySha256=record['inventorySha256']), 'bad archive identity: ' + role)
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp).resolve()
        for role in ROLES:
            dest = base/role
            name = source.INVENTORY if role == 'source' else review.MANIFEST
            transport.unpack(folder/f'{role}.tar.xz', dest, name, index['roles'][role]['inventorySha256'],
                             preserve_executable=role == 'source')
            paths = review.files(dest)
            del paths[name]
            if role == 'source':
                manifest = source.verify(dest, dest/name)
                require(manifest['external'] == {'vendor/zebra': route.PIN} and review.TIMINGS not in paths
                        and set(index['withheldMetadata']) <= {review.TIMINGS}, 'unexpected external source')
                require(digest(dest/READER) == index['readerSha256'], 'issued reader differs')
                for script in (dest/'tools').rglob('*.py'):
                    require(digest(script) == digest(ROOT/script.relative_to(dest)),
                            'different trusted checker: ' + script.name)
                # The vendor identity is declared, not checked out by this reader.
                rows = [(p.relative_to(dest).as_posix(), digest(p)) for p in source.qualification_files(dest)]
                rows.extend((p, digest(dest/p)) for p in ('Cargo.toml', 'Cargo.lock', 'toolchains.lock.toml',
                                                          'rust-toolchain.toml', '.cargo/config.toml'))
                rows.append(('vendor/zebra', index['zebraContent']))
                require(index['sourcePolicy'] == observations.SOURCE_POLICY and
                        observations.source_digest(sorted(rows)) == index['sourceClosure'], 'source closure')
            else:
                require(load(dest/name) == dict(schema=SCHEMA, role=role, files=review.inventory(paths)),
                        'member inventory: ' + role)
            for path in paths.values():
                with path.open('rb') as stream:
                    require(not path.name.startswith('._') and stream.read(4) not in
                            (b'\x7fELF', b'\xcf\xfa\xed\xfe', b'\xfe\xed\xfa\xcf', b'\xca\xfe\xba\xbe', b'\xca\xfe\xba\xbf'),
                            'unexpected binary or metadata: ' + path.name)
        result = readback(*(base/role for role in ROLES))
        require(result['proofs']['selected'] == index['contract'] and result['history'] == index['observations']
                and result['architecture'] == index['architecture'], 'index claim mismatch')
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    build = commands.add_parser('issue')
    build.add_argument('evidence', type=Path)
    build.add_argument('destination', type=Path)
    build.set_defaults(action=issue)
    read = commands.add_parser('verify')
    read.add_argument('directory', type=Path)
    read.add_argument('--index-sha256', required=True)
    read.set_defaults(action=verify)
    args = parser.parse_args()
    args.action(args)
