#!/usr/bin/env python3
"""Issue or reconsume retained Poseidon data with the normal capsule transport."""

import argparse
import json
from pathlib import Path
import re
from shutil import copyfile, copyfileobj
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
SCHEMA = 'zpoon.poseidon.qualification.v2'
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
    *lifecycle.BLOCK_MEMBERS, 'lifecycle-state.json', 'lifecycle-slice.json', 'producer.json',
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
    'tools/zip229_reference.py', 'tools/zip244_reference.py', 'tools/public_consumer.py',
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


def portable_consumer(raw, log):
    report, = load(raw)
    return ({k: report[k] for k in ('schema', 'target', 'client', 'toolchain', 'toolchain_version', 'inputs',
               'package_inputs', 'executable_sha256', 'linked', 'build_ms', 'dependency_stage_ms', 'lake_update_ms')}
            | dict(interpreted='passed', compiled='passed', sources=graph(report['sources']),
                   originalReport=identity(raw), executionLog=identity(log),
                   bindings=[{k: v for k, v in item.items() if k not in ('artifact', 'available_regions')}
                             | {'regions': {Path(r['path']).suffix: r['sha256'] for r in item['available_regions']}}
                             for item in report['bindings']]))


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
    paths = set(owned_paths(source, (m for m in actual if m != CLIENT)))
    return {'client': CLIENT, 'interpreted': 'passed', 'compiled': 'passed', 'ownedSources': len(actual),
            'resolvedEdges': len(bindings), 'executableSha256': observed['executable_sha256']}, paths


def readback(root, manifest):
    actual = evidence.check(root)
    evidence.need(actual == load(root / 'readback.json'), 'readback differs')
    adversarial = load(root / 'controls-checked/controls.json')
    contexts, _, openings = evidence.source_material(root)
    observed = load(root / 'sdk-openings.json')
    evidence.need(len(contexts) == 4 and len(openings) == len(observed) == 2, 'genuine source case families')
    source_controls = controls.source_controls(root, contexts, openings, observed)
    evidence.need(source_controls.keys() == adversarial['source'].keys(), 'retained source control census')
    premise = adversarial['proofs']['reintroduced-agreement-premise']
    messages = load(root / 'controls-checked/poseidonCompatible.diagnostics.json')
    error = next(msg for msg in messages if msg['severity'] == 'error')
    actual_rows = {r['case']: r['value'] for r in load(root / 'lean-compiled.json')}
    swap = adversarial['implementation']['swapped-key-input']
    variants = load(root / 'controls-checked/altered-arithmetic.json')
    countermodels = load(root / 'controls.json')
    evidence.need(len(variants) == 5 and all(v == countermodels[k]['observed'] and
                  adversarial['implementation'][k]['altered'] == v and
                  adversarial['implementation'][k]['original'] != v for k, v in variants.items()),
                  'altered executable profile evidence')
    evidence.need(premise['line'] == error['pos']['line'] and 'Type mismatch' in error['data'] and
                  swap['original'] == actual_rows['key-first'] and swap['swapped'] == actual_rows['swapped'] and
                  swap['original'] != swap['swapped'], 'control outcome evidence')
    for key in ('unchanged-arithmetic', 'unchanged-bridge', 'closed-client'):
        diagnostics = load(root / f'controls-checked/{key}.diagnostics.json')
        evidence.need(all(msg['severity'] not in ('error', 'warning') for msg in diagnostics),
                      'clean elaboration / closed client diagnostics: ' + key)
    audits, audit_paths = audit_readback(root)
    consumer, consumer_paths = consumer_readback(root, manifest)
    files = set(MEMBERS) | {f'source/{name}' for name in set(SOURCES) | audit_paths | consumer_paths}
    evidence.need(set(manifest['members']) == files, 'exact review capsule member inventory')
    return {'review': actual, 'proofAudit': audits, 'consumer': consumer, 'sourceControlReadback': source_controls,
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


def issue(out, archive, revision, prior, prior_sha, route, raw_consumer, consumer_log):
    evidence.need(REVISION.fullmatch(revision), 'immutable delivery revision')
    with tempfile.TemporaryDirectory(dir=out) as name:
        temp = Path(name)
        old, root = temp / 'prior', temp / 'delivery'
        unpack(prior, old, MANIFEST, prior_sha)
        prior_manifest = load(old / MANIFEST)
        evidence.need(prior_manifest['source']['revision'] == EXECUTION, 'retained proof execution revision')
        evidence.prepare(route, root)
        rebuilt = ('lifecycle-slice.json', 'lifecycle-state.json', 'readback.json', CONSUMER, CONSUMER_LOG,
                   *lifecycle.BLOCK_MEMBERS)
        for k in MEMBERS:
            if k not in rebuilt:
                evidence.need(identity(old / k) == prior_manifest['members'][k], 'retained original member: ' + k)
                if (root / k).is_file():
                    evidence.need((root / k).read_bytes() == (old / k).read_bytes(), 'retained original input: ' + k)
                else:
                    dst = root / k
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.hardlink_to(old / k)
        for height in evidence.HEIGHTS:
            k = f'{height:010}.raw'
            evidence.need(identity(root / k) == prior_manifest['members'][k], 'original execution block: ' + k)
        prior_slice, selected = load(old / 'lifecycle-slice.json'), load(root / 'lifecycle-slice.json')
        evidence.need(identity(old / 'lifecycle-slice.json') == prior_manifest['members']['lifecycle-slice.json'] and
                      all(selected[k] == v for k, v in prior_slice.items()), 'original published lifecycle rows changed')
        observed = portable_consumer(raw_consumer, consumer_log)
        evidence.put(root / CONSUMER, observed)
        copyfile(consumer_log, root / CONSUMER_LOG)
        modules = set(observed['sources']) - {CLIENT}
        for client in AUDITS:
            modules.update(load(root / f'audit/{client}.sources.json'))
        sources = set(SOURCES) | set(owned_paths(ROOT, modules))
        extract_revision(revision, sources, root / 'source')
        for k, expected in prior_manifest['members'].items():
            if k.startswith('source/') and k[7:] not in READER:
                evidence.need(identity(root / k) == expected, 'changed execution source: ' + k)
        evidence.put(root / 'readback.json', evidence.check(root))
        files = {k: root / k for k in MEMBERS} | {f'source/{key}': root / 'source' / key for key in sources}
        manifest = prior_manifest | {
            'schema': SCHEMA,
            'source': prior_manifest['source'] | {'revision': revision, 'executionRevision': EXECUTION,
                                                  'priorManifestSha256': prior_sha},
            'consumerExecution': {'originalReport': observed['originalReport'], 'executionLog': observed['executionLog'],
                                  'executableSha256': observed['executable_sha256']},
            'members': member_identity(files),
        }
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
    for required in ('prior', 'route', 'consumer-report', 'consumer-log'):
        issuer.add_argument('--' + required, type=Path, required=True)
    issuer.add_argument('--prior-manifest-sha256', required=True)
    reader = subs.add_parser('verify')
    reader.add_argument('archive', type=Path)
    reader.add_argument('--manifest-sha256', required=True)
    reader.add_argument('--scratch', type=Path, required=True)
    args = parser.parse_args()
    if args.mode == 'issue':
        result = issue(args.out.resolve(), args.archive.resolve(), args.revision, args.prior.resolve(),
                       args.prior_manifest_sha256, args.route.resolve(), args.consumer_report.resolve(),
                       args.consumer_log.resolve())
    else:
        result = verify(args.archive.resolve(), args.manifest_sha256, args.scratch.resolve())
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
