#!/usr/bin/env python3
"""Elaborate and check the Ironwood trust closures, or export review candidates."""

import argparse
from collections import defaultdict
from hashlib import file_digest, sha256
import json
from os import X_OK, access
from pathlib import Path
import re
import subprocess as sp
import sys

from check import BUILD, LEAN, ROOT, TOOLS, guard, lake_env, require
from lean_artifacts import (CORE_MODULES, PACKAGE_MODULES, PROJECT_MODULES, module_files,
                            package_source_root, selected_lake)
from lean_header import read_header
from lean_owners import module_source
from offline_config import strict_json

PRIMITIVE = 'Zcash.Primitives.Ironwood'
HISTORICAL = 'Zcash.Validation.Historical.Ironwood'
STATEMENT = 'Zcash.Pools.Orchard.Statement.Ironwood'
REPLAY = HISTORICAL + '.Replay'
MODERN = 'Zcash.Experimental.NU8.Authorization.Shielded.Ironwood'
NU8_ENTRY = 'Zcash.Experimental.NU8.Acceptance.Ironwood'
CHAIN = 'Zcash.Chain.Historical.Ironwood'
COMPARATOR = 'Zcash.Runtime.Ironwood.Main'
CHECKS = ('Verifier', 'Installed', 'Recorded', 'Modern', 'Comparator')
CHECKER = Path('.lake/build/bin/ironwood_compare')
LOG_PREFIX = 'IRONWOOD-AUDIT '
ORDINARY = frozenset({'propext', 'Classical.choice', 'Quot.sound'})
NATIVE_MARKER = '._native.native_decide.'
PALLAS = 'CompElliptic.Curves.Pasta.Pallas.q_nsmul_Gpt'
VESTA = 'CompElliptic.Curves.Pasta.Vesta.p_nsmul_Gpt'
KEY = 'Zcash.Snark.Keygen.certificate'


def _names(prefix, suffixes):
    return [prefix + '.' + n for n in suffixes.split()]


# The endpoint/owner allowances from the prior review, mapped to actual new
# declarations. Generated auxiliaries are validated by Lean's owner/range
# checks; exact auxiliary identities are then frozen in the reviewed lock.
_NATIVE_SETS = [
    ({VESTA}, ['transcriptReadback', *(_names(PRIMITIVE, 'Input.check_iff Input.Accepted.canonical')),
        *(_names(HISTORICAL, 'SelectedUse.check_iff SelectedUse.fromReplay formalOfMixedStep publish_sound')),
        *(_names(REPLAY, 'runInput_sound run_sound')),
        *(_names(MODERN, 'AcceptedUse.check_iff FormalUse.consumed')),
        'Zcash.Snark.deployedAcceptsRawBytes_canonical']),
    ({PALLAS}, [*(_names(STATEMENT, 'action inventory poseidonCompatible concreteNullifier')),
        *(_names('Zcash.Circuits.Action', 'ActionSpec actionCircuit_spec_iff'))]),
    ({PALLAS, VESTA}, _names('Zcash.Snark.ComputedAdaptiveActionStatementFSFamily',
        'accepts_of_acceptsBytes adaptiveStatementKnowledgeExtractor_isSome_of_no_events '
        'adaptiveStatementKnowledgeExtractor adaptiveStatementKnowledgeFailureEvent_subset '
        'adaptiveStatementKnowledgeOutcomeV adaptiveStatementKnowledgeOutcome')),
    ({PALLAS, VESTA, KEY}, [CHAIN + '.contribution', NU8_ENTRY + '.consume', MODERN + '.FormalUse.extraction',
        *_names('Zcash.Experimental.NU8.Acceptance.Lifecycle',
                'consume ScopeAt.alternatives ScopeAt.excluded ScopeAt.protocol_accounting'),
        *(_names(HISTORICAL, 'FormalUse.alternatives FormalUse.installed FormalUse.poseidonAlternatives')),
        'Zcash.Chain.Historical.Lifecycle.composePoseidon',
        *(_names(PRIMITIVE + '.Deployment', 'columns key commit Matches.bytes Matches.accepts '
                 'Matches.alternatives Matches.extract')),
        *(_names('Zcash.Snark.Keygen', 'commitLagrange_eq_commitInstance vk_eq_toVerifierKey'))]),
    ({PALLAS, VESTA, KEY, *(_names('Zcash.Snark.Fixture', 'vk_chunk_width_le vk_gates_degree_le '
        'vk_lookup_input_degree_le vk_lookup_table_degree_le'))},
        ['Zcash.Snark.Capstone.orchard_action_adaptiveStatement_knowledge_error_bound']),
    ({'Recorded.executed'}, ['Recorded.executed']),
    ({'Recorded.separated'}, ['Recorded.separated']),
    ({'Recorded.executed', VESTA}, _names('Recorded', 'consumed deployed strengthen')),
]
NATIVE = {endpoint: allowed for allowed, endpoints in _NATIVE_SETS for endpoint in endpoints}
REQUIRED_RUNTIME = {PRIMITIVE + '.Input.check', REPLAY + '.run', REPLAY + '.runInput'}
ROW_WIDTHS = {'loaded': 1, 'dependency': 1, 'endpoint': 5, 'executable': 1,
              'override': 3, 'runtime': 5, 'lowering': 11, 'certificate': 4, 'done': 1}
MODULE = re.compile(r"[A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*")
DIGEST = re.compile(r'[0-9a-f]{64}')


def _file(path):
    require(path.is_file() and path.absolute() == path.resolve(), f'missing or indirect file: {path}')
    return path


def _sha(path):
    with _file(path).open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def _json(path):
    return strict_json(_file(path).read_bytes(), path)


def _dump(path, document):
    path.write_text(json.dumps(document, sort_keys=True, indent=2) + '\n', encoding='utf-8')


def _summary(records):
    return {'count': len(records), 'sha256': sha256(json.dumps(
        records, separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()}


def _module(module):
    require(isinstance(module, str) and MODULE.fullmatch(module), f'invalid module owner: {module}')
    return module.partition('.')[0]


def _project_source(package, module):
    prefix = _module(module)
    require(prefix in PROJECT_MODULES or prefix in CORE_MODULES or prefix in PACKAGE_MODULES,
            'unreviewed module owner: ' + module)
    return module_source(package, module) if prefix in PROJECT_MODULES else None


def _entry(root, client):
    base = root / 'tools/ironwood'
    if client == 'Comparator':
        return COMPARATOR, base / 'Audit.lean'
    return 'tools.ironwood.clients.' + client, base / 'clients' / (client + '.lean')


def _rows(text, entry):
    rows = defaultdict(list)
    tags = []
    for line in text.split('\n'):
        if not line.startswith(LOG_PREFIX):
            continue
        record = strict_json(line[len(LOG_PREFIX):], entry)
        require(isinstance(record, list) and record and isinstance(record[0], str) and
                ROW_WIDTHS.get(record[0]) == len(record) - 1, f'{entry}: malformed audit row')
        kind, *data = record
        tags.append(kind)
        rows[kind].append(data)
    require(tags and tags[-1] == 'done' and rows.pop('done') == [[entry]], f'{entry}: incomplete audit')
    for kind, records in rows.items():
        distinct = {json.dumps(record, separators=(',', ':')) for record in records}
        require(len(distinct) == len(records), f'{entry}: duplicate {kind} rows')
    return rows


def inventory(text, root, client, fixture, *, installed_prefix=None):
    entry, client_source = _entry(root, client)
    package = root / 'lean'
    rows = _rows(text, entry)
    loaded = {record[0] for record in rows['loaded']}
    require(loaded and rows['endpoint'], f'{client}: missing declaration or module census')
    visible = loaded | {entry}
    files = {}
    for mod in sorted(loaded):
        path = _project_source(package, mod)
        if installed_prefix is not None:
            prefix = _module(mod)
            if path is not None:
                compiled = package / BUILD
            elif prefix in PACKAGE_MODULES:
                compiled = package_source_root(package, PACKAGE_MODULES[prefix]) / BUILD
            else:
                compiled = installed_prefix / 'lib/lean'
            olean = compiled / Path(*mod.split('.')).with_suffix('.olean')
            _file(olean)
            for artifact in module_files(olean).values():
                require(not artifact.is_symlink(), f'indirect module artifact: {artifact}')
        if path is not None:
            require(_module(mod) != 'Tests' and (not mod.startswith('Zcash.Runtime.') or
                    (entry == COMPARATOR and mod in (COMPARATOR, 'Zcash.Runtime.Ironwood.Work',
                                                      'Zcash.Runtime.Ironwood.Transport'))),
                    f'{client}: unexpected test/runtime owner: {mod}')
            files[mod] = _sha(path)
    source = module_source(package, entry) if client == 'Comparator' else client_source
    header = read_header(_file(source).read_text(encoding='utf-8'))
    require(all(edge.module in loaded for edge in header.imports), f'{client}: source imports not in census')
    exe = sorted(record[0] for record in rows['executable'])
    certs = {}
    for ax, owner, mod, type_hash in rows['certificate']:
        require(ax.rpartition(NATIVE_MARKER)[0] == owner and mod in visible and ax not in certs and
                type(type_hash) is int, f'{client}: malformed native certificate: {ax}')
        certs[ax] = (owner, mod)
    observed_native = set()
    endpoint_names = set()
    for name, mod, type_hash, axioms, statement in rows['endpoint']:
        require(name not in endpoint_names and mod in visible and type(type_hash) is int and
                isinstance(statement, str) and statement, f'{client}: invalid/duplicate endpoint: {name}')
        endpoint_names.add(name)
        require(all(a in ORDINARY or (a in certs and certs[a][0] in NATIVE.get(name, ()) and
                    (not certs[a][0].startswith('Recorded.') or client == 'Recorded')) for a in axioms),
                f'{client}: unapproved endpoint axiom for {name}: {axioms}')
        observed_native.update(set(axioms) - ORDINARY)
    require(observed_native == certs.keys() and set(exe) <= endpoint_names,
            f'{client}: unassociated native certificates or executable roots')
    bodies = {}
    for scope, name, mod, type_hash, body in rows['runtime']:
        key = (scope, name)
        require((scope == 'executable' or scope in certs) and key not in bodies and mod in visible and
                type(type_hash) is int and (type(body) is int or body is None),
                f'{client}: invalid runtime body: {scope}:{name}')
        bodies[key] = (mod, body)
    for root_name in exe:
        require(bodies.get(('executable', root_name), (None, None))[1] is not None,
                f'{client}: missing executable body: {root_name}')
    if client in ('Comparator', 'Verifier'):
        require(all(bodies.get(('executable', n), (None, None))[1] is not None for n in REQUIRED_RUNTIME),
                f'{client}: missing run/runInput/check reachability')
    if client == 'Comparator':
        require(exe == ['main'] and bodies[('executable', 'main')][0] == COMPARATOR,
                'Comparator: not audited from the built main')
    for scope, name, mod, redirect, extern, target, proof, partial, unsafe, noncomp, generated in rows['lowering']:
        require((scope, name) in bodies and bodies[(scope, name)][0] == mod and
                all((scope, dep) in bodies for dep in (redirect, target, partial) if dep is not None) and
                (target is None) == (proof is None) and
                (proof is None or (isinstance(proof, list) and len(proof) == 5 and proof[1] in visible and
                 set(proof[4]) <= ORDINARY)) and
                all(type(flag) is bool for flag in (unsafe, noncomp, generated)),
                f'{client}: incomplete runtime lowering: {scope}:{name}')
    for decl, target, mod in rows['override']:
        require(decl.endswith('.ctorIdx') and target == decl + '._impl' and mod in visible,
                f'{client}: unreviewed override: {decl}')
    require(all(mod in visible for [mod] in rows['dependency']), f'{client}: unknown dependency module')
    result = {'schema': 'zcash.ironwood.closure.v1', 'client': _sha(client_source),
              'exporter': _sha(module_source(package, 'Zcash.Meta.IronwoodAudit')),
              'packageManifest': _sha(package / 'lake-manifest.json'),
              'packageConfig': _sha(package / 'lakefile.toml'), 'toolchain': _sha(package / 'lean-toolchain'),
              'endpoints': sorted(row[:4] for row in rows['endpoint']), 'executable': exe,
              'certificates': sorted(rows['certificate']), 'lowerings': sorted(rows['lowering']),
              'statements': _summary(sorted((row[0], row[4]) for row in rows['endpoint'])),
              'sources': _summary(sorted(files.items()))}
    for kind in ('loaded', 'dependency', 'override', 'runtime'):
        result[kind] = _summary(sorted(rows[kind]))
    if client == 'Recorded':
        result['fixture'] = _sha(fixture)
    return result, files


def _match(root, client, locks, out, fixture):
    ledger, files = inventory(_file(out / (client + '.log')).read_text(encoding='utf-8'), root, client, fixture)
    require(ledger == _json(locks / (client + '.json')), f'{client}: statement, source, axiom or runtime drift')
    require(files == _json(out / (client + '.sources.json')), f'{client}: source association drift')
    return ledger, files


def _report(client, ledger, files):
    print(f'{client}: {len(ledger["endpoints"])} endpoints, {len(files)} module sources, '
          f'{ledger["runtime"]["count"]} runtime declaration/route pairs')


def review_closures(source, proofs):
    out = proofs / 'closures'
    for client in CHECKS:
        root = source / ('nu8' if client == 'Modern' else 'main')
        ledger, files = _match(root, client, root / 'tools/ironwood/locks', out, proofs / 'h424.json')
        _report(client, ledger, files)
    observed = _json(out / 'Comparator.runtime.json')
    report = _json(proofs / 'comparisons.json')
    require(isinstance(observed, dict) and set(observed) == {'checkerSha256', 'entryArtifacts', 'auditLogSha256'} and
            isinstance(observed['checkerSha256'], str) and DIGEST.fullmatch(observed['checkerSha256']) and
            observed['checkerSha256'] == report.get('checkerSha256') and
            observed['auditLogSha256'] == _sha(out / 'Comparator.log'),
            'Comparator: different audited and compared executable identity')
    artifacts = observed['entryArtifacts']
    require(isinstance(artifacts, dict) and '.olean' in artifacts and
            artifacts.keys() <= module_files(Path('Main.olean')).keys() and
            all(isinstance(value, str) and DIGEST.fullmatch(value) for value in artifacts.values()),
            'Comparator: invalid imported artifact inventory')


def _comparator_context():
    checker = LEAN / CHECKER
    require(access(_file(checker), X_OK), 'Comparator executable not built')
    olean = LEAN / BUILD / Path(*COMPARATOR.split('.')).with_suffix('.olean')
    required = _file(olean)
    files = {suffix: _sha(path) for suffix, path in module_files(required).items() if path.exists()}
    return {'checkerSha256': _sha(checker), 'entryArtifacts': files}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('client_or_output', type=Path, help='audit name (or output directory with --all-public)')
    parser.add_argument('output', type=Path, nargs='?')
    parser.add_argument('--all-public', action='store_true', help='audit all applicable roots except Recorded')
    parser.add_argument('--candidate', action='store_true', help='emit review candidates without selecting locks')
    args = parser.parse_args()
    nu8 = module_source(LEAN, NU8_ENTRY).is_file()
    public = ('Verifier', 'Installed', 'Comparator', 'Poseidon', 'PoseidonBridge',
              *(('Modern', 'V7Lifecycle') if nu8 else ()))
    if args.all_public:
        if args.output is not None:
            parser.error('--all-public expects only an output directory')
        clients, out = public, args.client_or_output.resolve()
    else:
        client = str(args.client_or_output)
        if client not in (*public, 'Recorded') or args.output is None:
            parser.error('expected an applicable audit name and output directory')
        clients, out = (client,), args.output.resolve()
    locks = TOOLS / 'locks'
    require(not out.is_relative_to(locks), 'audit outputs must not overwrite selected locks')
    prefix = guard()
    _file(LEAN / BUILD / 'Zcash/Meta/IronwoodAudit.olean')
    out.mkdir(parents=True, exist_ok=True)
    fixture = LEAN / '.lake/h424.json'
    for client in clients:
        _, source = _entry(ROOT, client)
        log = out / (client + '.log')
        lean = [selected_lake(), 'env', 'lean', f'--root={ROOT}']
        if client == 'Comparator':
            runtime = _comparator_context()
            lean += ['--run']
        with log.open('wb') as stream:
            sp.run([*lean, source], cwd=LEAN, env=lake_env(), stdout=stream, stderr=sp.STDOUT, check=True)
        if client == 'Comparator':
            require(runtime == _comparator_context(), 'Comparator changed during audit')
            _dump(out / 'Comparator.runtime.json', runtime | {'auditLogSha256': _sha(log)})
        ledger, files = inventory(log.read_text(encoding='utf-8'), ROOT, client, fixture, installed_prefix=prefix)
        _dump(out / (client + '.sources.json'), files)
        if args.candidate:
            _dump(out / (client + '.candidate.json'), ledger)
        else:
            expected = _json(locks / (client + '.json'))
            require(ledger == expected, f'{client}: statement, source, axiom or runtime drift; see {log}')
        _report(client, ledger, files)


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, sp.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
