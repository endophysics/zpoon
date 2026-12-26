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
from lifecycle_actors import check_actors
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
# Approved v1 capture program, before the detached comparators were repaired.
CAPTURE_V1 = 'e0858725b493d1c1b41821e91c667beebc3dfc0903a4c019df14ea21b66870c2'


class AuditError(ValueError):
    def __init__(self, stage, message):
        super().__init__(f'{stage}: {message}')
        self.stage = stage


def _audit_require(ok, stage, message):
    if not ok:
        raise AuditError(stage, message)


def _audit_names(values, name, field):
    _audit_require(isinstance(values, list) and all(isinstance(n, str) and n for n in values),
                   'closure', f'{name}: invalid {field}')
    names = set(values)
    _audit_require(len(names) == len(values), 'closure', f'{name}: repeated names in {field}')
    return names


def _audit_focused_modules(contract):
    imports = {row['module']: row['imports'] for row in contract['import_graph']}
    todo = [PACKAGE + '.Adapters']
    seen = set()
    while todo:
        module = todo.pop()
        if module not in seen:
            seen.add(module)
            todo.extend(row['module'] for row in imports.get(module, ()))
    return seen


def _audit_owned_edges(entries, owned, focused_modules):
    edges = {}
    for name, row in owned.items():
        entry = entries.get(name)
        _audit_require(isinstance(row, dict) and entry is not None, 'metadata',
                       f'{name}: unselected or malformed owned declaration')
        _audit_require(row.get('kind') == entry['kind'] and row.get('home') == entry['home_module']
                       and row.get('type') == entry['type_digest']
                       and 'exported' in row and row['exported'] is entry.get('exported'),
                       'metadata', f'{name}: owned declaration metadata differs')
        focused = row.get('focusedHome')
        has_proof = entry['kind'] == 'thm' and 'exported' in entry
        # The producer re-exports a theorem under its selected owner when
        # elaboration generated the same proof in another module.
        _audit_require(isinstance(focused, str) and focused in focused_modules
                       and (focused == row['home'] or has_proof),
                       'metadata', f'{name}: invalid focused owner')
        proof = row.get('proof')
        _audit_require('proof' in row and
                       (isinstance(proof, str) and proof.isascii() and proof.isdecimal()
                        if has_proof else proof is None),
                       'proof', f'{name}: invalid owned proof identifier')

        dependencies = _audit_names(row.get('dependencies'), name, 'dependencies')
        proof_uses = _audit_names(row.get('proofUses'), name, 'proofUses')
        _audit_require(has_proof or not proof_uses, 'proof', f'{name}: unexpected proof uses')
        # A selected declaration cannot be treated as external just because
        # the receipt omitted it. Other proof constants need not be owned.
        dependencies.update(n for n in proof_uses if n in entries)
        _audit_require(dependencies <= owned.keys(), 'closure', f'{name}: missing owned dependency')
        edges[name] = dependencies
    return edges


def _audit_compiler(entries, owned, compiler):
    substitutions = {name: entries[name]['compiler'] for name in owned
                     if any(entries[name]['compiler'][key] for key in
                            ('partial', 'unsafe', 'extern', 'implemented_by', 'compiler_lowering_of'))}
    _audit_require(isinstance(compiler, dict) and compiler.keys() == substitutions.keys(),
                   'compiler', 'compiler substitution inventory differs')
    for name, expected in substitutions.items():
        observed = compiler[name]
        _audit_require(isinstance(observed, dict) and observed == expected
                       and all(type(observed[k]) is type(v) for k, v in expected.items()),
                       'compiler', f'{name}: compiler metadata differs')
        parent, _, suffix = name.rpartition('.')
        target = name + '._impl'
        source_row, parent_row, impl_row = entries[name], entries.get(parent), entries.get(target)
        # Bind the actual selected forward and reverse mappings. The native
        # implementation itself need not occur in the kernel proof closure.
        _audit_require(suffix == 'ctorIdx' and source_row['kind'] == 'defn'
                       and expected == dict(unsafe=False, partial=False, extern=False, safety='safe',
                                            implemented_by=target, compiler_lowering_of=None)
                       and parent_row is not None and parent_row['kind'] == 'induct'
                       and impl_row is not None and impl_row['kind'] == 'defn'
                       and parent_row['home_module'] == source_row['home_module'] == impl_row['home_module']
                       and source_row['type_digest'] == impl_row['type_digest']
                       and impl_row['compiler'] == dict(unsafe=True, partial=False, extern=False, safety='unsafe',
                                                        implemented_by=None, compiler_lowering_of=name),
                       'compiler', f'{name}: unreviewed runtime substitution')


def _check_audit(contract, audit):
    _audit_require(isinstance(audit, dict) and not contract['integrity']['violations']
                   and contract['digest'] == audit.get('contract'), 'metadata', 'audit selection')
    entries = {row['name_text']: row for row in contract['declarations']}
    modules = {r['home_module'] for r in entries.values()
               if r['home_module'] == PACKAGE or r['home_module'].startswith(PACKAGE + '.')}
    public = {name for name, row in entries.items() if row['home_module'] in modules
              and row['kind'] == 'thm' and row['exported']}
    selected, owned = audit.get('selected'), audit.get('owned')
    _audit_require(isinstance(selected, dict) and public and public == selected.keys(),
                   'metadata', 'public theorem inventory')
    _audit_require(isinstance(owned, dict) and public <= owned.keys(), 'closure', 'missing owned theorem root')
    edges = _audit_owned_edges(entries, owned, _audit_focused_modules(contract))
    for claim in contract['claims']:
        name = claim['declaration']
        if name in selected:
            row = selected[name]
            _audit_require(isinstance(row, dict) and claim['premises'] == row.get('premises'),
                           'metadata', f'{name}: selected claim premises differ')
            _audit_require(entries.keys() & claim['statement_dependencies'] == set(owned[name]['dependencies']),
                           'closure', f'{name}: selected statement dependencies differ')
    closure = set()
    for name, row in selected.items():
        _audit_require(isinstance(row, dict) and 'type' in row
                       and entries[name]['type_digest'] == row.get('typeDigest') == integrity.digest(row['type'])
                       and sorted(entries[name]['axioms']) == row.get('axioms')
                       and all(a in {'propext', 'Classical.choice', 'Quot.sound'} for a in row['axioms'])
                       and owned[name]['focusedHome'] in modules,
                       'metadata', f'{name}: selected theorem metadata differs')
        _audit_require(owned[name]['proof'] == row.get('proofTermHash'),
                       'proof', f'{name}: selected proof identifier differs')
        recorded = _audit_names(row.get('closure'), name, 'closure')
        _audit_require(name in recorded, 'closure', f'{name}: theorem absent from its own closure')
        seen, todo = {name}, [name]
        while todo:
            for dep in edges[todo.pop()]:
                if dep not in seen:
                    seen.add(dep)
                    todo.append(dep)
        _audit_require(recorded == seen, 'closure', f'{name}: rooted proof closure differs')
        closure.update(seen)
    _audit_require(closure == owned.keys(), 'closure', 'unreachable owned declarations')
    _audit_compiler(entries, owned, audit.get('compiler'))
    return public, modules


def check_proofs(root, folder):
    contract = integrity.read_contract(root/'requirements/current-contract.json')
    audit = load(folder/'audit.json')
    public, modules = _check_audit(contract, audit)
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


def check_route_sources(root, run):
    # Capture and comparison shared a file in v1. Keep the actual producer
    # bytes under their original hash, never label the repaired checker as
    # having launched the historical actors.
    script = 'tools/lifecycle_history.py'
    captured = run/'capture/lifecycle_history.py'
    seen = set()
    for line in (run/'source-identities.stdout.log').read_text().splitlines():
        sha, file = line.split()
        require(file not in seen, 'duplicate route source: ' + file)
        seen.add(file)
        path = root/transport.relative(file)
        if file == script and captured.is_file():
            require(sha == CAPTURE_V1, 'unreviewed historical capture program')
            path = captured
        require(digest(path) == sha, 'route source: ' + file)
    command = (run/'source-identities-command.log').read_text().split()
    require(command[:3] == ['shasum', '-a', '256'] and script in seen and set(command[3:]) == seen,
            'route source inventory')


def readback(root, history, openings, run, proofs):
    require(digest(history/'profile.json') == digest(root/'profiles/configured-regtest-nu63.json'), 'profile')
    observed = run/'observed'
    launch = load(observed/'launch.json')
    check_actors(launch, run)
    check_route_sources(root, run)
    report, events, capture = check_notes(root, history, openings)
    with tempfile.TemporaryDirectory() as tmp:
        results = Path(tmp)/'rebound.json'
        # Includes the unchanged comparison before replaying each substitution.
        comparison = route.challenge(Namespace(inputs=history, output=observed, report=results))
        require(load(results) == load(run/'controls.json'), 'route control coverage')
    journal = {r['step']: r['evidence'] for r in route.read_rows(observed/'lifecycle.jsonl')}
    checks = controls.challenge(report, journal, events, load(history/'profile.json')['consensus']['activations'])
    require(checks == load(proofs/'join.stdout'), 'assignment or activation coverage')
    return dict(proofs=check_proofs(root, proofs), history=launch['counts'], architecture=launch['architecture'],
                compressionCoverage=comparison['compressionCoverage'],
                controlled=len(report['notes']), assignment=checks, native=capture['native'],
                executables=launch['executables'], controlledChecks=capture['comparisonControls'])


def members(base, role):
    if role == 'history':
        return review.files(base/'route/inputs')
    if role == 'route':
        result = {'observed/'+name: path for name, path in review.files(base/'route/observed').items()}
        captured = base/'route/capture/lifecycle_history.py'
        if captured.is_file():
            result['capture/lifecycle_history.py'] = captured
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
