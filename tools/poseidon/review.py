#!/usr/bin/env python3
"""Issue or reconsume retained Poseidon data with the normal capsule transport."""

import argparse
import json
from pathlib import Path
import re
from shutil import copyfileobj
import subprocess
import sys
import tarfile
import tempfile

# audit.py is also a standalone script and imports its same-directory check.py.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'ironwood'))
from ironwood.audit import ORDINARY, inventory
from lean_artifacts import PACKAGE_MODULES, PROJECT_MODULES
from lean_owners import module_source
from poseidon import controls, evidence, lifecycle
from public_consumer import CLOSURE_SCHEMA, _CONFIG_INPUTS, _scan
from review_transport import archive_files, digest, load, pack, regular, unpack

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = 'manifest.json'
LIMIT = 200_000_000
AUDITS = ('Poseidon', 'PoseidonBridge')
EXECUTION = '67fe160f5cae41c7fab6d1daba54b0fe12e934e7'
SCHEMA = 'zpoon.poseidon.qualification.v3'
RETAINED_MANIFEST = 'retained-manifest.json'
RETAINED_SHA = '5b2aa3f756fe5d0eb2e0315c13a96a0ae32088a280a78ff9f1e623bb247d1747'
REVISED = {'tools/poseidon/controls.py', 'tools/poseidon/evidence.py',
           'tools/poseidon/review.py', 'tools/poseidon/review_controls.py'}
POSITIONAL_READER = ('tools/sprout_cases.py', 'tools/v5_cases.py', 'tools/v6_reference.py')
HEX = re.compile(r'[0-9a-f]{64}')
REVISION = re.compile(r'[0-9a-f]{40}')
CLIENT = 'PoseidonClient'
TARGET = 'poseidon_client'
CLIENT_SOURCE = 'examples/public/PoseidonClient.lean'
SUCCESS = 'ok: Orchard Poseidon, base-field wrap, and canonical byte rejection'
SANDBOX = 'network sandbox: verified; original checkout and sibling reads denied'
CONSUMER = 'consumer-observation.json'
CONSUMER_LOG = 'client-detached-standard.log'
MEMBERS = (
    RETAINED_MANIFEST, *lifecycle.BLOCK_MEMBERS, 'lifecycle-state.json', 'lifecycle-slice.json', 'producer.json',
    'proof-input.json', 'opening-input.json', 'sdk-verified.json', 'sdk-openings.json',
    'sdk-parameters.json', 'sdk-arithmetic.json', 'arithmetic-input.json', 'lean-interpreted.json',
    'lean-compiled.json', 'lean-rounds.json', 'lean-rounds-compiled.json', 'controls.json', 'readback.json',
    'public-client.log', CONSUMER, CONSUMER_LOG, 'poseidonperm_x5_pallas_3.sage', 'pasta-hadeshash.LICENSE',
    'sdk-fp.rs', 'Constants.lean', 'controls-checked/controls.json', 'controls-checked/altered-arithmetic.json',
    *(f'controls-checked/{f}.diagnostics.json' for f in ('unchanged-arithmetic', 'unchanged-bridge', 'closed-client', 'poseidonCompatible')),
    *(f'controls-checked/{f}.lean' for f in ('Swapped', 'closed-client', 'poseidonCompatible')),
    *(f'audit/{name}.{suffix}' for name in AUDITS for suffix in ('log', 'sources.json', 'candidate.json')),
)
READER = (
    'tools/poseidon/review.py', 'tools/poseidon/review_controls.py', 'tools/poseidon/evidence.py',
    'tools/poseidon/lifecycle.py',
    'tools/poseidon/controls.py', 'tools/poseidon/reference.py', 'tools/review_transport.py',
    'tools/lean_artifacts.py', 'tools/lean_header.py', 'tools/lean_owners.py', 'tools/offline_config.py',
    'tools/source_identity.py', 'tools/upgrade_identities.py', 'tools/ironwood/audit.py', 'tools/ironwood/check.py',
    'tools/grouphash/reference.py', 'tools/mixed_block_reference.py', 'tools/utxo_provenance_reference.py',
    'tools/zip229_reference.py', 'tools/zip244_reference.py', 'tools/public_consumer.py', *POSITIONAL_READER,
)
SOURCES = (
    *READER, 'requirements/model.json', 'lean/lean-toolchain', 'lean/lakefile.toml', 'lean/lake-manifest.json',
    'toolchains.lock.toml', 'lean/vendor/NOTICE', 'lean/vendor/Ironwood/LICENSE-MIT', CLIENT_SOURCE,
    'lean/Tests/PoseidonProbe.lean', 'lean/Zcash/Meta/IronwoodAudit.lean',
    *(f'tools/ironwood/clients/{name}.lean' for name in AUDITS),
    *(f'tools/ironwood/locks/{name}.json' for name in AUDITS),
    'tools/ironwood/locks/first-party-axioms.json', 'tools/ironwood/locks/ironwood.json',
    'tools/poseidon/MutationValues.lean', 'tools/poseidon/native/Cargo.toml', 'tools/poseidon/native/Cargo.lock',
    'tools/poseidon/native/src/main.rs',
)


def identity(path):
    return {'sha256': digest(path), 'bytes': path.stat().st_size}


def member_identity(data):
    return {name: identity(path) for name, path in data.items()}


def owned_paths(base, modules):
    lean = base / 'lean'
    for module in modules:
        evidence.need(module.partition('.')[0] in PROJECT_MODULES, 'unknown owned source module: ' + module)
        yield module_source(lean, module).relative_to(base).as_posix()


def audit_readback(root):
    source = root / 'source'
    reports, paths = {}, set()
    for name in AUDITS:
        lock = load(source / f'tools/ironwood/locks/{name}.json')
        log = (root / f'audit/{name}.log').read_text(encoding='utf-8')
        report, sources = inventory(log, source, name, None)
        evidence.need(report == lock == load(root / f'audit/{name}.candidate.json'),
                      name + ': full audit inventory differs from lock or retained candidate')
        evidence.need(sources == load(root / f'audit/{name}.sources.json'), name + ': exact audit source map differs')
        endpoints = report['endpoints']
        native = sorted({axiom for row in endpoints for axiom in row[3] if axiom not in ORDINARY})
        if name == 'Poseidon':
            evidence.need(not native and not any(m.startswith(('Zcash.Primitives.Ironwood', 'Ironwood.Snark',
                          'Ironwood.Circuits.Action')) for m in sources), 'arithmetic isolated closure')
        paths.update(owned_paths(source, sources))
        reports[name] = {'endpoints': len(endpoints), 'nativeRoots': native, 'ownedSources': len(sources),
                         'runtimeRows': report['runtime']['count'], 'statementRows': report['statements']['count'],
                         'loweringRows': len(report['lowerings'])}
    return reports, paths


def graph(sources):
    return {name: {k: v for k, v in node.items() if k != 'source'} for name, node in sources.items()}


def delivery_manifest(retained, revision, members):
    return retained | {'schema': SCHEMA, 'source': retained['source'] | {
        'revision': revision, 'retainedReviewManifestSha256': RETAINED_SHA}, 'members': members}


def retained_provenance(root, manifest):
    path = root / RETAINED_MANIFEST
    evidence.need(digest(path) == RETAINED_SHA, 'immutable retained provenance manifest')
    retained = load(path)
    evidence.need(manifest == delivery_manifest(retained, manifest['source']['revision'], manifest['members']),
                  'complete original execution provenance')
    evidence.need(manifest['members']['producer.json'] == retained['members']['producer.json'],
                  'complete original lifecycle producer provenance')
    return retained


def retained_members(retained, members):
    # The pinned v2 ledger binds every receipt and source except the four
    # changed reader sources; semantics are checked separately before this join.
    for path, expected in retained['members'].items():
        if not (path.startswith('source/') and path[7:] in REVISED):
            evidence.need(members.get(path) == expected, 'immutable retained member identity: ' + path)


def consumer_readback(root, manifest):
    source = root / 'source'
    observed = load(root / CONSUMER)
    witness = manifest['consumerExecution']
    log = (root / CONSUMER_LOG).read_text(encoding='utf-8').splitlines()
    evidence.need(observed['interpreted'] == observed['compiled'] == 'passed', 'detached consumer outcome')
    evidence.need(log[0] == SANDBOX and log[-2:] == [SUCCESS, SUCCESS] and log.count(SUCCESS) == 2 and
                  log[-3].startswith('Build completed successfully (') and (root / 'public-client.log').read_text().splitlines() == [SUCCESS],
                  'detached consumer diagnostics or paired outcomes')
    evidence.need(observed['originalReport'] == witness['originalReport'] and
                  observed['executionLog'] == witness['executionLog'] == identity(root / CONSUMER_LOG) and
                  observed['executable_sha256'] == witness['executableSha256'] and
                  HEX.fullmatch(observed['executable_sha256']) is not None, 'detached consumer execution identities')
    evidence.need(observed['schema'] == CLOSURE_SCHEMA and observed['client'] == CLIENT and observed['target'] == TARGET and
                  observed['toolchain'] == (source / 'lean/lean-toolchain').read_text().strip() and
                  observed['toolchain_version'] == manifest['toolchain']['lean'] and
                  observed['package_inputs'] == {n: digest(source / 'lean' / n) for n in _CONFIG_INPUTS} and
                  set(observed['inputs']) == set(_CONFIG_INPUTS) and
                  all(HEX.fullmatch(v) for v in observed['inputs'].values()) and
                  observed['inputs']['lean-toolchain'] == observed['package_inputs']['lean-toolchain'] and
                  all(type(observed[k]) is int and observed[k] > 0 for k in ('build_ms', 'dependency_stage_ms', 'lake_update_ms')),
                  'detached consumer inputs or toolchain')
    linked = observed['linked']
    evidence.need(set(linked) == {'elapsed_ms', 'timeout_seconds'} and type(linked['elapsed_ms']) is int and
                  linked['timeout_seconds'] == 30 and 0 <= linked['elapsed_ms'] <= 1000*linked['timeout_seconds'],
                  'detached consumer linked execution receipt')
    actual = graph(_scan(source / CLIENT_SOURCE, source / 'lean', client_module=CLIENT))
    evidence.need(actual == observed['sources'], 'detached consumer exact source graph')
    keys = ('module', 'phase', 'exported', 'import_all', 'implicit')
    expected = {(importer, *(edge[k] for k in keys)) for importer, node in actual.items() for edge in node['imports']}
    bindings = observed['bindings']
    actual_edges = {(row['importer'], *(row[k] for k in keys)) for row in bindings}
    def owner(module):
        namespace = module.partition('.')[0]
        if namespace in PROJECT_MODULES:
            return 'package'
        return PACKAGE_MODULES.get(namespace, 'toolchain')
    evidence.need(actual_edges == expected and len(bindings) == len(expected) and all(
        row['artifact_root'] == owner(row['module']) and HEX.fullmatch(row['artifact_sha256']) and
        set(row['regions']) <= {'.ir', '.private', '.server', '.sig'} and
        all(HEX.fullmatch(v) for v in row['regions'].values())
        for row in bindings), 'detached consumer resolved artifact edge inventory')
    artifacts = {}
    for row in bindings:
        module = row['module']
        artifact = (row['artifact_root'], row['artifact_sha256'], row['regions'])
        evidence.need(artifacts.setdefault(module, artifact) == artifact,
                      'inconsistent resolved artifact and companions: ' + module)
    paths = set(owned_paths(source, (m for m in actual if m != CLIENT)))
    return {'client': CLIENT, 'interpreted': 'passed', 'compiled': 'passed', 'ownedSources': len(actual),
            'resolvedEdges': len(bindings), 'resolvedArtifacts': len(artifacts),
            'executableSha256': observed['executable_sha256']}, paths


def readback(root, manifest):
    retained = retained_provenance(root, manifest)
    actual = evidence.check(root)
    evidence.need(actual == load(root / 'readback.json'), 'readback differs')
    adversarial = load(root / 'controls-checked/controls.json')
    contexts, _, openings = evidence.source_material(root)
    observed = load(root / 'sdk-openings.json')
    evidence.need(len(contexts) == 4 and len(openings) == len(observed) == 2, 'genuine source case families')
    source_controls = controls.source_controls(root, contexts, openings, observed)
    evidence.need(source_controls.keys() == adversarial['source'].keys(), 'retained source control census')
    actual_rows = {r['case']: r['value'] for r in load(root / 'lean-compiled.json')}
    profile = controls.profile_controls(load(root / 'controls-checked/altered-arithmetic.json'),
                                       actual_rows, load(root / 'controls.json'))
    original, swapped = actual_rows['key-first'], actual_rows['swapped']
    evidence.need(original != swapped and adversarial['implementation'] == profile | {
        'swapped-key-input': {'result': 'behavioral mismatch', 'original': original, 'swapped': swapped}},
        'executed behavior controls and their unchanged cases')
    bridge = (root / 'source/lean/Zcash/Pools/Orchard/Statement/Ironwood/Poseidon.lean').read_text()
    closed, unagreed = controls.compatibility_clients(bridge)
    for label, expected in [('closed-client', closed), ('poseidonCompatible', unagreed)]:
        evidence.need((root / f'controls-checked/{label}.lean').read_text() == expected,
                      'exact compatibility control source: ' + label)
    diagnostic = controls.compatibility_diagnostic(unagreed)
    messages = load(root / 'controls-checked/poseidonCompatible.diagnostics.json')
    proof_outcomes = {name: {'result': 'elaborated'} for name in ('arithmetic', 'bridge', 'closed-client')}
    proof_outcomes['reintroduced-agreement-premise'] = {
        'result': 'proof rejection', 'theorem': 'poseidonCompatible', 'line': diagnostic['pos']['line']}
    evidence.need(messages == [diagnostic] and adversarial['proofs'] == proof_outcomes,
                  'missing-compatibility premise diagnostic')
    for key in ('unchanged-arithmetic', 'unchanged-bridge', 'closed-client'):
        diagnostics = load(root / f'controls-checked/{key}.diagnostics.json')
        evidence.need(all(msg['severity'] not in ('error', 'warning') for msg in diagnostics),
                      'clean elaboration / closed client diagnostics: ' + key)
    audits, audit_paths = audit_readback(root)
    consumer, consumer_paths = consumer_readback(root, manifest)
    files = set(MEMBERS) | {f'source/{name}' for name in set(SOURCES) | audit_paths | consumer_paths}
    evidence.need(set(manifest['members']) == files, 'exact review capsule member inventory')
    retained_members(retained, manifest['members'])
    producer = load(root / 'producer.json')
    return {'review': actual, 'proofAudit': audits, 'consumer': consumer, 'sourceControlReadback': source_controls,
            'executedAlteredProfiles': sorted(profile), 'compatibilityPremiseRejected': True,
            'executionProvenance': {'excludedExecutables': len(manifest['executablesExcluded']),
                                    'excludedModules': len(manifest['moduleArtifactsExcluded']),
                                    'lifecycleSourcePin': producer['sourcePin'],
                                    'lifecycleArchitecture': producer['architecture'],
                                    'lifecycleExecutables': len(producer['executables']),
                                    'retainedReviewManifestSha256': RETAINED_SHA},
            'executionRevision': manifest['source']['executionRevision'], 'deliveryRevision': manifest['source']['revision'],
            'scope': 'reconsumed present data and retained execution records; did not rerun Lean or SDK'}


def verify(archive, sha, scratch):
    with tempfile.TemporaryDirectory(dir=scratch) as name:
        root = Path(name) / 'relocated'
        unpack(archive, root, MANIFEST, sha)
        manifest = load(root / MANIFEST)
        evidence.need(manifest['schema'] == SCHEMA and manifest['source']['executionRevision'] == EXECUTION and
                      REVISION.fullmatch(manifest['source']['revision']), 'review delivery and execution identities')
        fixed = set(MEMBERS) | {f'source/{name}' for name in SOURCES}
        found = set(manifest['members'])
        evidence.need(fixed <= found and archive_files(root) == found | {MANIFEST}, 'missing or unexpected review member')
        for key, expected in manifest['members'].items():
            member = root / key
            regular(member)
            evidence.need(identity(member) == expected, 'review capsule identity: ' + key)
        return readback(root, manifest)


def extract_revision(revision, names, out):
    with subprocess.Popen(['git', 'archive', revision, '--', *sorted(names)], cwd=ROOT, stdout=subprocess.PIPE) as git:
        with tarfile.open(fileobj=git.stdout, mode='r|') as t:
            for member in t:
                if member.isdir():
                    continue
                evidence.need(member.name in names and member.isfile(), 'unexpected tracked source: ' + member.name)
                dst = out / member.name
                dst.parent.mkdir(parents=True, exist_ok=True)
                with t.extractfile(member) as f, dst.open('xb') as g:
                    copyfileobj(f, g)
        evidence.need(git.wait() == 0, 'tracked source revision extraction')
    evidence.need(archive_files(out) == names, 'immutable source revision inventory')


def issue(out, archive, revision, prior):
    evidence.need(REVISION.fullmatch(revision), 'immutable delivery revision')
    with tempfile.TemporaryDirectory(dir=out) as name:
        temp = Path(name)
        root = temp / 'delivery'
        unpack(prior, root, MANIFEST, RETAINED_SHA)
        (root / MANIFEST).rename(root / RETAINED_MANIFEST)
        retained = load(root / RETAINED_MANIFEST)
        (root / 'source').rename(temp / 'prior-source')
        sources = set(SOURCES) | {k[7:] for k in retained['members'] if k.startswith('source/')}
        extract_revision(revision, sources, root / 'source')
        for path in POSITIONAL_READER:
            historical = subprocess.check_output(['git', 'show', f'{EXECUTION}:{path}'], cwd=ROOT)
            evidence.need((root / 'source' / path).read_bytes() == historical, 'changed positional parser: ' + path)
        files = {k: root / k for k in MEMBERS} | {f'source/{key}': root / 'source' / key for key in sources}
        manifest = delivery_manifest(retained, revision, member_identity(files))
        encoded = (json.dumps(manifest, sort_keys=True, indent=2) + '\n').encode()
        report = readback(root, manifest)
        manifest_sha = pack(archive, files, MANIFEST, encoded)
        evidence.need(archive.stat().st_size <= LIMIT, 'review capsule exceeds compressed byte limit')
    return {'manifestSha256': manifest_sha, 'archive': archive.name, **identity(archive),
            'members': len(files)+1, 'readback': report}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest='mode', required=True)
    issuer = subs.add_parser('issue')
    issuer.add_argument('out', type=Path)
    issuer.add_argument('archive', type=Path)
    issuer.add_argument('--revision', required=True)
    issuer.add_argument('--prior', type=Path, required=True, help='immutable v2 capsule')
    reader = subs.add_parser('verify')
    reader.add_argument('archive', type=Path)
    reader.add_argument('--manifest-sha256', required=True)
    reader.add_argument('--scratch', type=Path, required=True)
    args = parser.parse_args()
    if args.mode == 'issue':
        result = issue(args.out.resolve(), args.archive.resolve(), args.revision, args.prior.resolve())
    else:
        result = verify(args.archive.resolve(), args.manifest_sha256, args.scratch.resolve())
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
