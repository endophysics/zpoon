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

if __package__:
    from .check import BUILD, LEAN, ROOT, TOOLS, guard, lake_env, require
else:
    from check import BUILD, LEAN, ROOT, TOOLS, guard, lake_env, require
from lean_artifacts import (CORE_MODULES, PACKAGE_MODULES, PROJECT_MODULES, module_files,
                            package_source_root, selected_lake)
from lean_header import read_header
from lean_owners import module_source
from offline_config import strict_json

PRIMITIVE = 'Zcash.Primitives.Ironwood'
SELECTED = PRIMITIVE + '.Selected'
EARLIER = PRIMITIVE + '.Deployment.Earlier'
HISTORICAL = 'Zcash.Validation.Historical.Ironwood'
STATEMENT = 'Zcash.Pools.Orchard.Statement.Ironwood'
REPLAY = HISTORICAL + '.Replay'
LOCAL = HISTORICAL + '.Local'
MODERN = 'Zcash.Experimental.NU8.Authorization.Shielded.Ironwood'
NU8_ENTRY = 'Zcash.Experimental.NU8.Acceptance.Ironwood'
NU8_LOCAL_ACTION = 'Zcash.Experimental.NU8.Acceptance.LocalActionCheck'
CHAIN = 'Zcash.Chain.Historical.Ironwood'
BRANCH = 'Zcash.Chain.Historical.Branch'
LOCAL_ACCEPTANCE = CHAIN + '.LocalAcceptance'
LOCAL_DECISION = HISTORICAL + '.LocalDecision'
LOCAL_ACTORS = {
    'historical_branch_probe': ('BranchMain', 'BranchProbe', 'BranchProbe.run'),
    'pedersen_branch': ('PedersenBranch', 'BranchProbe', 'BranchProbe.runWith'),
    'redjubjub_history': ('RedJubjub.Main', 'RedJubjub.Cli', 'RedJubjub.run'),
}
COMPARATOR = 'Zcash.Runtime.Ironwood.Main'
CHECKS = ('Verifier', 'Installed', 'Recorded', 'Modern', 'Comparator')
POSEIDON = ('Poseidon', 'PoseidonBridge')
CHECKER = Path('.lake/build/bin/ironwood_compare')
LOG_PREFIX = 'IRONWOOD-AUDIT '
ORDINARY = frozenset({'propext', 'Classical.choice', 'Quot.sound'})
NATIVE_MARKER = '._native.native_decide.'
PALLAS = 'CompElliptic.Curves.Pasta.Pallas.q_nsmul_Gpt'
VESTA = 'CompElliptic.Curves.Pasta.Vesta.p_nsmul_Gpt'
KEY = 'Zcash.Snark.Keygen.certificate'
NATIVE_OWNERS = {PALLAS: 'CompElliptic.Curves.PastaOrder', VESTA: 'CompElliptic.Curves.PastaOrder',
                 KEY: 'Ironwood.Snark.Keygen.Certificate',
                 **dict.fromkeys(('Recorded.executed', 'Recorded.separated'), 'tools.ironwood.clients.Recorded'),
                 **dict.fromkeys(
                     ('Zcash.Snark.Fixture.' + name for name in
                      ('vk_chunk_width_le', 'vk_gates_degree_le', 'vk_lookup_input_degree_le',
                       'vk_lookup_table_degree_le')),
                     'Ironwood.Snark.Fixtures.SingleAction.Honest.StaticChecks')}


def _names(prefix, suffixes):
    return [prefix + '.' + n for n in suffixes.split()]


# The endpoint/owner allowances from the prior review, mapped to actual new
# declarations. Generated auxiliaries are validated by Lean's owner/range
# checks; exact auxiliary identities are then frozen in the reviewed lock.
_NATIVE_SETS = [
    ({VESTA}, ['transcriptReadback', *(_names(PRIMITIVE, 'Input.check_iff Input.Accepted.canonical')),
        *(_names(HISTORICAL, 'SelectedUse.check_iff SelectedUse.fromReplay formalOfMixedStep publish_sound')),
        *(_names(REPLAY, 'runInput_sound run_sound runInput_iff runInput_iff_local')),
        LOCAL + '.check_iff',
        *_names(SELECTED, 'check_iff check_sdk_iff Accepted.originalSpan'),
        *_names(LOCAL_DECISION, 'check_iff check_invalid_iff check_unsupported_iff check_postNu63_iff'),
        *_names(HISTORICAL + '.LocalAuthorization.Site',
                'supported formal formalPostNu63 logicalArity localVerification'),
        *_names(HISTORICAL + '.Finished.Source', 'authorizedActions selectedAuthorizationAt'),
        *_names(BRANCH, 'validateWithLocalAuthorizationM_completed Suffix.fullActions'),
        *(_names(MODERN, 'AcceptedUse.check_iff FormalUse.consumed')),
        *_names(NU8_LOCAL_ACTION + '.Residual', 'formal consumedModern'),
        'Zcash.Snark.deployedAcceptsRawBytes_canonical']),
    ({PALLAS}, [*(_names(STATEMENT, 'action inventory poseidonCompatible concreteNullifier')),
        *(_names('Zcash.Circuits.Action', 'ActionSpec actionCircuit_spec_iff'))]),
    ({PALLAS, VESTA}, [*_names(CHAIN + '.LocalOpened', 'actionAt lifecycle lifecycleBalance originOrFailure'),
        'Zcash.Experimental.NU8.Acceptance.Lifecycle.historical_local_opening',
        *_names('Zcash.Snark.ComputedAdaptiveActionStatementFSFamily',
                'accepts_of_acceptsBytes adaptiveStatementKnowledgeExtractor_isSome_of_no_events '
                'adaptiveStatementKnowledgeExtractor adaptiveStatementKnowledgeFailureEvent_subset '
                'adaptiveStatementKnowledgeOutcomeV adaptiveStatementKnowledgeOutcome')]),
    ({PALLAS, VESTA, KEY}, [*_names(CHAIN, 'contribution localAlternatives openLocalBundle openFinishedBundle'),
        NU8_ENTRY + '.consume', MODERN + '.FormalUse.extraction',
        *_names('Zcash.Experimental.NU8.Acceptance.Lifecycle',
                'consume ScopeAt.alternatives ScopeAt.excluded ScopeAt.protocol_accounting ScopeAt.protocol_lifecycle'),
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
LOCAL_THEOREM_OWNERS = {
    **dict.fromkeys(_names(LOCAL, 'check_iff check_unsupported_iff'), LOCAL),
    **dict.fromkeys(_names(LOCAL_DECISION, 'check_iff check_invalid_iff check_unsupported_iff '
                         'check_postNu63_iff'), LOCAL_DECISION),
    **dict.fromkeys(_names(HISTORICAL + '.LocalAuthorization.Site',
                         'supported formal formalPostNu63 logicalArity'), LOCAL_DECISION),
    **dict.fromkeys(_names(SELECTED, 'check_iff check_sdk_iff logicalWidths Accepted.originalSpan'), SELECTED),
    **dict.fromkeys(_names(NU8_LOCAL_ACTION + '.Residual', 'formal consumedModern'), NU8_LOCAL_ACTION + 'Formal'),
    **dict.fromkeys(_names(CHAIN, 'localAlternatives openLocalBundle openFinishedBundle LocalOpened.actionAt '
                         'LocalOpened.lifecycle LocalOpened.lifecycleBalance LocalOpened.originOrFailure'),
                    CHAIN + '.LocalInstalled'),
    BRANCH + '.validateWithLocalIronwoodM_source': LOCAL_ACCEPTANCE,
    BRANCH + '.validateWithLocalAuthorizationM_completed': LOCAL_ACCEPTANCE,
    HISTORICAL + '.Finished.Source.authorizedActions': LOCAL_ACCEPTANCE,
    HISTORICAL + '.Finished.Source.selectedAuthorizationAt': LOCAL_ACCEPTANCE,
    BRANCH + '.Suffix.fullActions': LOCAL_ACCEPTANCE,
    HISTORICAL + '.LocalAuthorization.Site.localVerification': CHAIN + '.LocalInstalled',
}
REQUIRED_RUNTIME = {PRIMITIVE + '.Input.check', REPLAY + '.run', REPLAY + '.runInput'}
VERIFIER_RUNTIME = {
    PRIMITIVE + '.Parameters.checkWith': PRIMITIVE + '.Verifier',
    PRIMITIVE + '.postNu63': PRIMITIVE + '.PostNu63',
    'Zcash.Snark.readProof?': 'Ironwood.Snark.Verifier.ProofBytes',
    'Zcash.Snark.deriveChallengesForStatement': 'Ironwood.Snark.Verifier.FiatShamir',
    'Zcash.Snark.halo2Transcript': 'Ironwood.Snark.Verifier.Transcript',
    'Zcash.Snark.assemble?': 'Ironwood.Snark.Verifier.Assemble',
    'Zcash.Arithmetic.Msm.evalNat': 'Ironwood.Arithmetic.Msm',
    'Zcash.Arithmetic.Msm.evalNatFast': 'Ironwood.Arithmetic.FastMsm',
}
LOCAL_REQUIRED_RUNTIME = {
    LOCAL + '.check': LOCAL,
    PRIMITIVE + '.Input.check': PRIMITIVE + '.Invocation',
    PRIMITIVE + '.Parameters.check': PRIMITIVE + '.Verifier',
}
LOCAL_ADOPTION = {
    BRANCH + '.validateWithLocalIronwoodM': LOCAL_ACCEPTANCE,
    BRANCH + '.validateWithLocalAuthorizationM': LOCAL_ACCEPTANCE,
    HISTORICAL + '.LocalAuthorization.checkOccurrence': HISTORICAL + '.LocalAuthorization',
    HISTORICAL + '.LocalAuthorization.checkResolved': HISTORICAL + '.LocalAuthorization',
    'Zcash.Validation.Historical.RedPallas.verifyResolvedPlan': 'Zcash.Validation.Historical.RedPallas.PlanCheck',
    BRANCH + '.validateLocalProofsM': BRANCH + 'Exec',
    BRANCH + '.prepareM': BRANCH + 'Exec',
    **dict.fromkeys(_names(HISTORICAL, 'preauthorize finishPreauthorizedM'), HISTORICAL + '.LocalFinish'),
    **dict.fromkeys(_names(HISTORICAL + '.LocalAuthorization', 'run runFor'), HISTORICAL + '.LocalAuthorization'),
    LOCAL_DECISION + '.check': LOCAL_DECISION,
    **dict.fromkeys(_names(SELECTED, 'check parameters reader'), SELECTED),
    **dict.fromkeys(_names(EARLIER, 'insecurePreNu62 fixedPostNu62'), EARLIER),
}
EARLIER_CAPTURE = EARLIER + 'Capture'
EARLIER_FIXED = frozenset(_names(EARLIER_CAPTURE, 'headerLength insecurePreNu6_2Fixed '
                               'insecurePreNu6_2Permutation fixedPostNu6_2Fixed fixedPostNu6_2Permutation'))
FIXTURE = 'Ironwood.Snark.Fixtures.SingleAction.Honest.Fixture'
# The mixed capture also contains an actual proof, challenges, Action count,
# and public instances. Only the circuit-fixed part may run in this scope.
FIXED_CAPTURE = frozenset(_names('Zcash.Snark.Fixture',
    'mkFp Fq mkFq G capturedPointCoordinates mkVestaPoint capturedPoints capturedPoint '
    'shape capturedUrsG capturedURS capturedPinnedKeyDescription capturedFixedCommitments '
    'capturedUrsGLagrange commitLagrange capturedPermutationCommonCommitments vk '
    'mkFp._proof_1 mkVestaPoint._proof_1 mkVestaPoint._proof_2'))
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
    source = base / 'clients' / (client + '.lean')
    return (LOCAL_ACCEPTANCE if client == 'LocalAdoption' else 'tools.ironwood.clients.' + client), source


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


def _check_local_runtime(executable, bodies, *, adoption=False):
    roots = ([BRANCH + '.validateWithLocalAuthorizationM', BRANCH + '.validateWithLocalIronwoodM']
             if adoption else [LOCAL + '.check'])
    require(executable == roots, f'local audit not rooted at {roots}')
    required = VERIFIER_RUNTIME | (LOCAL_ADOPTION if adoption else LOCAL_REQUIRED_RUNTIME)
    for name, owner in required.items():
        mod, body = bodies.get(('executable', name), (None, None))
        require(mod == owner and body is not None, f'local audit missing concrete verifier body: {name}')
    for (scope, name), (mod, body) in bodies.items():
        if scope != 'executable':
            continue
        if mod.startswith('Ironwood.Snark.Fixtures.'):
            require(mod == FIXTURE and name in FIXED_CAPTURE, f'Local: unexpected captured input: {mod}:{name}')
        if mod == EARLIER_CAPTURE:
            owner, _, suffix = name.rpartition('.')
            point_proof = body is None and owner in EARLIER_FIXED and re.fullmatch(r'_proof_[0-9]+', suffix)
            require(adoption and (name in EARLIER_FIXED or point_proof),
                    f'Local: unexpected earlier capture: {mod}:{name}')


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
    source = module_source(package, entry) if client in ('Comparator', 'LocalAdoption') else client_source
    header = read_header(_file(source).read_text(encoding='utf-8'))
    require(all(edge.module in loaded for edge in header.imports), f'{client}: source imports not in census')
    exe = sorted(record[0] for record in rows['executable'])
    certs = {}
    for ax, owner, mod, type_hash in rows['certificate']:
        require(ax.rpartition(NATIVE_MARKER)[0] == owner and mod in visible and ax not in certs and
                type(type_hash) is int, f'{client}: malformed native certificate: {ax}')
        require(NATIVE_OWNERS.get(owner) == mod, f'{client}: unapproved native certificate owner: {mod}:{owner}')
        certs[ax] = (owner, mod)
    observed_native = set()
    endpoint_names = set()
    for name, mod, type_hash, axioms, statement in rows['endpoint']:
        require(name not in endpoint_names and mod in visible and type(type_hash) is int and
                isinstance(statement, str) and statement, f'{client}: invalid/duplicate endpoint: {name}')
        endpoint_names.add(name)
        require(LOCAL_THEOREM_OWNERS.get(name, mod) == mod, f'{client}: wrong endpoint owner: {mod}:{name}')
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
        required = REQUIRED_RUNTIME | ({LOCAL + '.supported?'} if module_source(package, LOCAL).is_file() else set())
        require(all(bodies.get(('executable', n), (None, None))[1] is not None for n in required),
                f'{client}: missing comparison or checker reachability')
    if client == 'Local':
        require(not any(mod != LOCAL and (mod == HISTORICAL or mod.startswith(HISTORICAL + '.'))
                        for mod in loaded),
                'Local: historical observation or acceptance imported into the typed checker audit')
        _check_local_runtime(exe, bodies)
    if client == 'LocalAdoption':
        _check_local_runtime(exe, bodies, adoption=True)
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
    main = source / 'main'
    local = tuple(client for client, mod in (('Local', LOCAL), ('LocalAdoption', LOCAL_ACCEPTANCE))
                  if module_source(main / 'lean', mod).is_file())
    for client in (*CHECKS, *local):
        root = source / 'nu8' if client == 'Modern' else main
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


def _artifacts(module):
    olean = _file(LEAN / BUILD / Path(*module.split('.')).with_suffix('.olean'))
    return {suffix: _sha(path) for suffix, path in module_files(olean).items() if path.exists()}


def _linked_context(entry, executable):
    require(access(_file(executable), X_OK), f'{entry} executable not built')
    return {'checkerSha256': _sha(executable), 'entryArtifacts': _artifacts(entry)}


def _audit_actor(actor, out):
    entry, owner, runner = ('Zcash.Runtime.Historical.' + name for name in LOCAL_ACTORS[actor])
    binary = LEAN / '.lake/build/bin' / actor
    driver = TOOLS / 'clients/LocalWorker.lean'
    log = out / (actor + '.binding.log')

    def context():
        return _linked_context(entry, binary) | {
            'actorSources': {mod: _sha(module_source(LEAN, mod)) for mod in (entry, owner, LOCAL_DECISION)},
            'bindingArtifacts': {mod: _artifacts(mod) for mod in (owner, LOCAL_DECISION)},
            'driverSha256': _sha(driver),
        }

    identity = context()
    with log.open('wb') as stream:
        sp.run([selected_lake(), 'env', 'lean', f'--root={ROOT}', '--run', str(driver), entry, owner, runner],
               cwd=LEAN, env=lake_env(), stdout=stream, stderr=sp.STDOUT, check=True)
    require(identity == context(), f'{actor}: actor or source changed during audit')
    row = _json(log)
    require(isinstance(row, list) and len(row) == 5 and row[:3] == [entry, runner, LOCAL_DECISION + '.check']
            and all(type(value) is int for value in row[3:]), f'{actor}: unexpected actor linkage')
    _dump(out / (actor + '.binding.json'), identity | {
        'schema': 'zcash.ironwood.actor-binding.v1', 'binding': row, 'auditLogSha256': _sha(log),
    })
    print(f'{actor}: {runner} bound to {LOCAL_DECISION}.check')


def public_checks(package):
    return ('Verifier', 'Installed', 'Comparator',
            *(('Local',) if module_source(package, LOCAL).is_file() else ()),
            *(('LocalAdoption',) if module_source(package, LOCAL_ACCEPTANCE).is_file() else ()),
            *(('Modern', 'V7Lifecycle') if module_source(package, NU8_ENTRY).is_file() else ()),
            *(POSEIDON if module_source(package, CHAIN + '.Poseidon').is_file() else ()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('client_or_output', type=Path, help='audit name (or output directory with --all-public)')
    parser.add_argument('output', type=Path, nargs='?')
    parser.add_argument('--all-public', action='store_true', help='audit all applicable roots except Recorded')
    parser.add_argument('--candidate', action='store_true', help='emit review candidates without selecting locks')
    parser.add_argument('--actor', choices=LOCAL_ACTORS, action='append',
                        help='inspect the actual main of a built local worker (repeatable)')
    args = parser.parse_args()
    public = public_checks(LEAN)
    if args.actor:
        if args.all_public or args.candidate or args.output is not None:
            parser.error('--actor expects only an output directory')
        clients, out = (), args.client_or_output.resolve()
    elif args.all_public:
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
    out.mkdir(parents=True, exist_ok=True)
    if args.actor:
        for actor in dict.fromkeys(args.actor):
            _audit_actor(actor, out)
        return
    _file(LEAN / BUILD / 'Zcash/Meta/IronwoodAudit.olean')
    fixture = LEAN / '.lake/h424.json'
    for client in clients:
        _, source = _entry(ROOT, client)
        log = out / (client + '.log')
        lean = [selected_lake(), 'env', 'lean', f'--root={ROOT}']
        if client == 'Comparator':
            runtime = _linked_context(COMPARATOR, LEAN / CHECKER)
        if client in ('Comparator', 'LocalAdoption'):
            lean += ['--run']
        with log.open('wb') as stream:
            sp.run([*lean, source], cwd=LEAN, env=lake_env(), stdout=stream, stderr=sp.STDOUT, check=True)
        if client == 'Comparator':
            require(runtime == _linked_context(COMPARATOR, LEAN / CHECKER), 'Comparator changed during audit')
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
