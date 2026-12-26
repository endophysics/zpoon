#!/usr/bin/env python3
"""Run the Lean private-body audit from the selected package's `lake env`.

The seal covers project and port sources and all five artifacts per module.
Other libraries are listed by module and pinned in the compiler and package
locks; they are not represented as a second independent implementation.
"""

import argparse
from collections import Counter
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
from lean_artifacts import checked_lean_toolchain, module_files, require_package
from lean_header import read_header
from offline_config import keys, strict_json


PRIMITIVES = 'Zcash.Primitives.Pallas'
HISTORICAL = 'Zcash.Validation.Historical.Pallas'
EXPERIMENTAL = 'Zcash.Experimental.NU8.Acceptance.Pallas'
SIGNATURE = 'Zcash.Primitives.RedPallas'
ADOPTION = 'Zcash.Validation.Historical.RedPallas'
HISTORICAL_BUILD_PLAN = 'Zcash.Validation.Historical.ActionAuthorization.buildPlan'
GROUPHASH = PRIMITIVES + '.GroupHash'
GROUPHASH_WORKER = 'Zcash.Runtime.Pallas.GroupHash'
GROUPHASH_ROUTES = {
    'grouphash-stages': [GROUPHASH + '.Profile', '--primitives', *(GROUPHASH + '.' + name for name in (
        'Input.Frames', 'Input.Fits', 'Input.Registered', 'frames', 'fits_iff', 'registered_iff',
        'Admitted', 'Expands', 'expands_iff', 'expand_eq_model', 'digestToBase_val', 'Maps', 'maps_iff',
        'mapToIso_finish_independent', 'mapToIso_x_of_ta_zero', 'mapToIso_parity', 'xDiv_ne_zero',
        'combine_eq_map_add', 'combine_eq_zero_iff', 'Derives', 'hash', 'hash_eq_some_iff', 'hash_eq_none_iff',
        'exists_unique', 'encoding', 'kernelHash_eq', 'Certificate.check_sound', 'Certificate.chunks',
        'Certificate.Verified.sound', 'ledger', 'fixed')),
        'CompElliptic.Isogenies.ThreeIsogeny.map_add', 'CompElliptic.Curves.Pasta.Pallas.iso_map_coordinates',
        'Zcash.Primitives.Blake2b512.hash_eq_model'],
    'grouphash-bases': [GROUPHASH + '.Bases', '--primitives', *(GROUPHASH + '.' + name for name in (
        'specialize', 'specialize_eq', 'protocolBases', 'fixedBaseAgreement', 'roleBaseAgreement',
        'bindingKey_spec', 'nullifierK', 'verify_iff'))],
    'grouphash-installed': ['Zcash.Validation.Historical.GroupHash', '--public',
        HISTORICAL + '.actionInstalledDeltasGroupHash', ADOPTION + '.Installed.protocolSignatures',
        ADOPTION + '.Installed.actionInstalledDeltasGroupHash'],
    'grouphash-worker': [GROUPHASH_WORKER, '--worker', f'_private.{GROUPHASH_WORKER}.0.{GROUPHASH_WORKER}.observe',
        *(GROUPHASH + '.' + name for name in ('hash', 'expand', 'combine', 'mapToIso', 'digestToBase')),
        'Zcash.Primitives.Blake2b512.unpersonalized', PRIMITIVES + '.encode', PRIMITIVES + '.Generators.S',
        'CompElliptic.Isogenies.ThreeIsogeny.map', 'CompElliptic.Fields.TonelliShanks.sqrt?'],
}
MAIN = {
    'public-primitives': [PRIMITIVES, '--primitives'],
    'public-main': [HISTORICAL, '--public', *(HISTORICAL + '.' + name for name in (
        'preflight', 'bundleBindingKeyBytes', 'bundleBindingKey', 'bundleBindingKeyMath',
        'ExecutedAt.ofConfirmed', 'sourceActionReadback', 'acceptedUse', 'actionAuthorization',
        'actionInstalledDeltas'))],
    'historical-worker': ['Zcash.Runtime.Historical.Pallas.Main', '--worker',
                          HISTORICAL + '.preflight', HISTORICAL + '.compareReport', HISTORICAL_BUILD_PLAN],
    'arithmetic-worker': ['Zcash.Runtime.Pallas.Arithmetic', '--worker',
                          *(PRIMITIVES + '.' + name for name in ('decodeBytes', 'decodeField', 'addBytes',
                                                                 'scaleBytes', 'bindingKeyBytes')),
                          HISTORICAL + '.decoder', HISTORICAL_BUILD_PLAN],
}
REDPALLAS = {
    'redpallas-byte': [SIGNATURE, '--primitives', *(SIGNATURE + '.' + name for name in (
        'decodeInputs_iff', 'decodeInputs_none_iff', 'Encoded.signature_bytes', 'verify_scalar_eq_order',
        'challengeDigest_eq_model', 'challenge_eq_spec', 'challenge_of_decoded', 'verify', 'verify_iff',
        'verify_false_iff', 'roleBaseAgreement_of_fixed', 'verify_iff_protocolValid'))],
    'redpallas-acceptance': [ADOPTION, '--public', *(ADOPTION + '.' + name for name in (
        'verifyBundle', 'CheckedBundle.spendAt', 'CheckedBundle.binding', 'verifyInputs_iff_inventory',
        'inventoryCount', 'verifyReadback_iff', 'checkedAt', 'validateExact', 'validateExactM', 'finishM_of_steps',
        'validateExact_installed', 'validateExactM_installed', 'Installed.inventory',
        'Installed.localAuthorization', 'Authorized.signatures', 'Authorized.acceptedUse',
        'Installed.actionInstalledDeltas'))],
    'redpallas-actor': ['Zcash.Runtime.Historical.RedPallas.Main', '--worker',
        HISTORICAL_BUILD_PLAN, HISTORICAL + '.readback',
        *(ADOPTION + '.' + name for name in ('inspect', 'derive', 'checkItems', 'verifyInputs')),
        *(SIGNATURE + '.' + name for name in ('verify', 'decodeInputs', 'challengeDigest')),
        'Zcash.Primitives.Blake2b512.hash',
        *('Zcash.Validation.Historical.MixedBlockValidation.' + name for name in
          ('prepareExactM', 'finishM', 'publishState'))],
}
SINSEMILLA = {
    'sinsemilla-kernel': ['Zcash.Primitives.Sinsemilla', '--primitives',
        *('Zcash.Primitives.Sinsemilla.' + name for name in (
            'chunk_bit', 'chunks_readback', 'padding_zero', 'steps_bound', 'incomplete_failure',
            'incomplete_defined', 'step_rule', 'fold_append', 'fold_nonidentity', 'blind_bits',
            'blind_identity', 'hashToPoint', 'hashToPoint_eq', 'commit', 'commit_eq', 'shortCommit_eq',
            'derivedPoint_eq', 'derivedCommit_eq', 'ofLedger', 'tree', 'tree_readback', 'note_eq',
            'ivk_eq', 'merkle_eq', 'canonical', 'inclusion_walk'))],
    'sinsemilla-protocol': ['Zcash.Primitives.Sinsemilla.Protocol', '--primitives',
        'Zcash.Primitives.Pallas.GroupHash.hash_eq_some_iff', 'Zcash.Primitives.Pallas.GroupHash.ledger',
        'Zcash.Primitives.Sinsemilla.protocol', 'Zcash.Primitives.Sinsemilla.protocolHash',
        'Zcash.Primitives.Sinsemilla.protocolShortCommit'],
    'sinsemilla-history': ['Zcash.Chain.Historical.SinsemillaProtocol', '--chain',
        'Zcash.Chain.Historical.Sinsemilla.protocolExchange', 'Zcash.Chain.Historical.Sinsemilla.History.protocolCut',
        'Zcash.Chain.Historical.Sinsemilla.preparedRun',
        'Zcash.Primitives.Sinsemilla.initialRoot', 'Zcash.Validation.Historical.ConcreteSinsemilla.truthful',
        *('Zcash.Validation.Historical.MixedBlockValidation.' + name for name in (
            'finishConcreteSinsemilla', 'finishMConcreteSinsemilla',
            'finishConcreteSinsemilla_source', 'finishMConcreteSinsemilla_success')),
        *('Zcash.Chain.Historical.Sinsemilla.' + name for name in (
            'Observed.ofPure', 'Observed.ofStaged', 'Observed.installed', 'Observed.nonTreeNativeMeanings',
            'History.step', 'History.acceptedCut', 'actionPath', 'indexedLeafAtInstalledAnchor', 'updateWitness'))],
    'sinsemilla-actor': [*REDPALLAS['redpallas-actor'],
        'Zcash.Validation.Historical.MixedBlockValidation.finishConcreteSinsemilla',
        'Zcash.Validation.Historical.MixedBlockValidation.finishMConcreteSinsemilla',
        'Zcash.Validation.Historical.ConcreteSinsemilla.exchange', 'Zcash.Primitives.Pallas.Generators.S',
        *('Zcash.Primitives.Sinsemilla.' + name for name in ('tree', 'chunks', 'fold', 'step', 'incomplete'))],
}
NU8 = {
    'public-nu8': [EXPERIMENTAL, '--public', *(EXPERIMENTAL + '.' + name for name in (
        'resolvedBindingFold_at', 'coverage_of_checked', 'validateConcrete_sound', 'withConcrete',
        'prepareResolved', 'finish', 'finish_verified', 'SourceRows.at', 'PreparedJob.calls',
        'prepareModern'))],
    'nu8-qualifier': ['Zcash.Runtime.NU8Pallas.Qualify', '--worker',
                      *(EXPERIMENTAL + '.' + name for name in ('prepare', 'PreparedJobs.check', 'finish'))],
    'nu8-transition': ['Zcash.Runtime.NU8Pallas.Transition', '--worker',
                       *(EXPERIMENTAL + '.' + name for name in ('withConcrete', 'prepare', 'PreparedJobs.check'))],
}
LOCAL = 'Zcash.Experimental.NU8.Acceptance.RedPallas'
OBSERVER = 'Zcash.Runtime.NU8RedPallas'
LOCAL_ROUTE = [
    OBSERVER + '.observed', *(LOCAL + '.' + name for name in (
        'withObserver', 'collect', 'inspect', 'scan', 'checkJob', 'checkCalls', 'operation', 'Operation.verify')),
    EXPERIMENTAL + '.prepareJob', EXPERIMENTAL + '.prepareModern',
    *(SIGNATURE + '.' + name for name in ('verify', 'decodeInputs', 'challengeDigest')),
    'Zcash.Primitives.Blake2b512.hash', 'Zcash.Experimental.NU8.Acceptance.validateM',
    'Zcash.Experimental.NU8.Acceptance.authorize',
]
NU8_REDPALLAS = {
    'nu8-signature-sites': [LOCAL, '--public', *(LOCAL + '.' + name for name in (
        'Operation.verify_iff', 'Operation.reject_iff', 'Operation.protocol_iff', 'Checked.expected',
        'Checked.encoding', 'Checked.fold', 'calls_prefix', 'local_negative', 'first_failure',
        'scan_sound', 'checked_at', 'job_origin', 'job_index_unique', 'OrdinalInventory.unique',
        'OrdinalInventory.owner', 'operations_sapling', 'ModernSource.absent', 'ModernSource.poolAt',
        'prepared_modern_source', 'ModernSource.local_inventory_at', 'original_old_pool_inventory',
        'OldInventory.actionAt', 'OldInventory.bindingAt', 'verified_pool', 'Executed.at'))],
    'nu8-signature-meaning': [LOCAL, '--public', *(LOCAL + '.' + name for name in (
        'inspect', 'remaining', 'meaning', 'Residual', 'Providers', 'verifierMeaning', 'checked_actions',
        'Residual.checked', 'Residual.localBonsai', 'Providers.faithful', 'collect_iff',
        'validate', 'withConcrete', 'validate_installed', 'validateM_installed', 'Installed.authorization',
        'validate_recorded', 'validateM_recorded', 'switch_history', 'publication'))],
    'nu8-signature-scheduling': [OBSERVER + 'Proofs', '--refinement', *(OBSERVER + '.' + name for name in (
        'observed_success', 'local_view', 'validation', 'installed', 'accounted', 'branch', 'selection'))],
    'nu8-local-acceptance': ['Zcash.Runtime.NU8AcceptanceProbe', '--worker', *LOCAL_ROUTE],
    'nu8-local-selection': ['Zcash.Runtime.NU8SelectionMain', '--worker', *LOCAL_ROUTE,
                            'Zcash.Experimental.NU8.Selection.publishM'],
}
PROTOCOL = 'Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla'
PROTOCOL_IO = 'Zcash.Runtime.NU8ProtocolSinsemilla'
PROTOCOL_EXEC = [PROTOCOL + '.validateM', PROTOCOL + '.withLocalTree', PROTOCOL + '.withHistoricalExchange',
                 PROTOCOL + '.Memo.exchange', 'Zcash.Validation.Historical.ConcreteSinsemilla.exchange',
                 PROTOCOL_IO + '.historical', PROTOCOL_IO + '.observe',
                 LOCAL + '.inspect', SIGNATURE + '.verify', 'Zcash.Experimental.NU8.ShieldedState.Trees.run']
NU8_PROTOCOL = {
    'nu8-protocol-authorization': [PROTOCOL + 'Authorization', '--public', *(PROTOCOL + '.' + name for name in (
        'Memo.exchange_eq', 'preserved', 'backend_commutes', 'tree_meaning', 'initial_root', 'protocol_bases',
        'exchange_protocol', 'Providers.faithful', 'validate_installed', 'validateM_installed', 'installed_trees',
        'action_at', 'prepared_run', 'operation_protocol', 'fold_protocol', 'installed_old', 'installed_v7'))],
    'nu8-protocol-history': [PROTOCOL + 'History', '--public', *(PROTOCOL + '.' + name for name in (
        'HistoricalProviders.refines', 'origin', 'switch_history', 'forward_source', 'across', 'Across.readback',
        'publication', 'publication_without_action_appends', 'publication_fullSource',
        'publication_refused', 'publication_refused_source'))],
    'nu8-protocol-progress': [PROTOCOL + 'Progress', '--public', PROTOCOL + '.complete'],
    'nu8-protocol-scheduling': [PROTOCOL_IO + 'Proofs', '--refinement', *(PROTOCOL_IO + '.' + name for name in (
        'action_io', 'validation', 'installed', 'branch', 'publication'))],
    'nu8-protocol-runtime': ['Zcash.Runtime.NU8AcceptanceProbe', '--worker', *PROTOCOL_EXEC],
    'nu8-protocol-selection': ['Zcash.Runtime.NU8SelectionMain', '--worker', *PROTOCOL_EXEC,
                               'Zcash.Experimental.NU8.Selection.publishM'],
}
OWNERS = {'Zcash': Path('lean'), 'CompElliptic': Path('lean/vendor'), 'CompPoly': Path('lean/vendor')}
AUDIT_SOURCE = Path('tools/pallas/Audit.lean')


def _source_path(module):
    owner = OWNERS[module.split('.')[0]]
    return (owner / Path(*module.split('.'))).with_suffix('.lean')


def identify(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f'missing or indirect file: {path}')
    with path.open('rb') as stream:
        return {'bytes': path.stat().st_size, 'sha256': file_digest(stream, 'sha256').hexdigest()}


def inventory(routes, output):
    lean = ROOT / 'lean'
    require_package(lean)
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    checked_lean_toolchain(ROOT, version)
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip())
    paths = [Path(p).resolve() for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    built = lean / '.lake/build/lib/lean'
    for top in OWNERS:
        selected = [p for p in paths if (p / top).is_dir() or (p / f'{top}.olean').is_file()]
        if selected != [built]:
            raise ValueError(f'indirect or ambiguous import root {top}: {selected}')
    roots = _audit_roots(ROOT)
    result = {'compiler': {'version': version, **identify(prefix / 'bin/lean')}, 'audits': {}, 'modules': {}}
    owned = result['modules']
    for tag, args in routes.items():
        log = output / f'{tag}.log'
        with log.open('wb') as stream:
            subprocess.run(['lean', '--run', str(ROOT / AUDIT_SOURCE), *args], stdout=stream, check=True)
        text = log.read_text(encoding='utf-8')
        rows = [line.split('\t') for line in text.splitlines()]
        if not rows or rows[-1][:2] != ['DONE', args[0]] or len(rows[-1]) != _WIDTHS['DONE']:
            raise ValueError(f'incomplete audit: {tag}')
        audit = {'arguments': args, **identify(log), 'visited': int(rows[-1][2]),
                 'declarations': Counter(row[0] for row in rows),
                 'imports': Counter(row[1].split('.')[0] for row in rows if row[0] == 'MODULE' and len(row) == 2)}
        imports = _check_audit_log(f'audit {tag}', text, audit, args, roots)
        result['audits'][tag] = audit
        for name in sorted(imports):
            if name.split('.')[0] not in OWNERS or name in owned:
                continue
            source = _source_path(name)
            group = module_files(built / Path(*name.split('.')).with_suffix('.olean'))
            owned[name] = {'source': source.as_posix(), **identify(ROOT / source),
                           'compiled': {suffix: identify(part) for suffix, part in group.items()}}
    return result


_WIDTHS = {'MODULE': 2, 'ROOT': 5, 'LOWERING': 7, 'BODY': 5, 'DONE': 3}
_COMPILED = frozenset(module_files(Path('module.olean')))
_ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
_MODULE = re.compile(r"[\w']+(?:\.[\w']+)*")
_NAME_PART = r"(?:[\w!?@']+|«[^«»\t\r\n]+»)"
_NAME = re.compile(rf'{_NAME_PART}(?:\.{_NAME_PART})*')
_DECIMAL = re.compile(r'0|[1-9][0-9]*')
_SHA256 = re.compile(r'[0-9a-f]{64}')


def _require(ok, where, reason):
    if not ok:
        raise ValueError(f'{where}: {reason}')


def _read_bytes(path, where):
    try:
        _require(not path.is_symlink(), where, f'indirect file: {path.name}')
        return path.read_bytes()
    except OSError as error:
        raise ValueError(f'{where}: cannot read {path.name}: {error}') from error


def _utf8(data, where):
    try:
        return data.decode('utf-8')
    except UnicodeDecodeError as error:
        raise ValueError(f'{where}: invalid UTF-8') from error


def _identity(record, where, *, extra=(), min_bytes=1):
    keys(record, {'bytes', 'sha256', *extra}, where)
    size, digest = record['bytes'], record['sha256']
    _require(type(size) is int and size >= min_bytes and
             isinstance(digest, str) and _SHA256.fullmatch(digest), where, 'invalid byte/hash identity')


def _audit_roots(checkout):
    # Read the literal policy lists from the branch's selected exporter,
    # never from the runtime transcript.
    where = 'audit root policy'
    source = _utf8(_read_bytes(checkout / AUDIT_SOURCE, where), where)
    result = {}
    for key in ('primitiveRoots', 'realizationRoots', 'runtimeRoots'):
        matches = re.findall(rf'(?m)^private def {key} := \[([^\]]*)\]', source)
        _require(len(matches) == 1, where, f'expected one literal {key} list in Audit.lean')
        entries = [part.strip() for part in matches[0].split(',')]
        _require(len(set(entries)) == len(entries) and
                 all(part.startswith('`') and _NAME.fullmatch(part[1:]) for part in entries),
                 where, f'invalid {key} list in Audit.lean')
        result[key] = [part[1:] for part in entries]
    return result


def _option(value, field, where):
    _require(value.startswith(field + '='), where, f'missing {field} field')
    value = value[len(field) + 1:]
    if value == 'none':
        return None
    _require(value.startswith('(some ') and value.endswith(')') and _NAME.fullmatch(value[6:-1]),
             where, f'invalid {field} target')
    return value[6:-1]


def _check_audit_log(where, text, record, arguments, policy):
    entry, mode, *extra = arguments
    worker = mode == '--worker'
    principal = [] if worker else policy['primitiveRoots'] + (
        policy['realizationRoots'] if mode == '--public' else []) + extra
    _require(text.endswith('\n'), where, 'audit terminal record is not newline-terminated')
    rows = [line.split('\t') for line in text.splitlines()]
    counts = Counter()
    for line, row in enumerate(rows, 1):
        kind = row[0]
        _require(_WIDTHS.get(kind) == len(row), where, f'audit transcript row {line}: malformed or unknown {kind!r}')
        counts[kind] += 1
    _require(counts['DONE'] <= 1, where, 'audit duplicate DONE')
    _require(record['declarations'] == dict(counts), where, 'audit declaration counters disagree with transcript')
    visited = record['visited']
    _require(rows[-1] == ['DONE', entry, str(visited)] and counts['DONE'] == 1,
             where, 'audit visited count or terminal entry disagrees with transcript')

    imports = set()
    for i in range(counts['MODULE']):
        kind, name = rows[i][:2]
        _require(kind == 'MODULE' and _MODULE.fullmatch(name) and name.split('.')[0] != 'Tests',
                 where, 'audit module prefix contains an invalid import record')
        if not worker and mode != '--refinement':
            _require(not (name == 'Zcash.Runtime' or name.startswith('Zcash.Runtime.')), where,
                     f'audit public runtime dependency: {name}')
        if mode == '--primitives':
            _require(not (name == 'Zcash.Validation.Historical' or name.startswith('Zcash.Validation.Historical.')),
                     where, f'audit primitive historical validation dependency: {name}')
        _require(name not in imports, where, f'audit duplicate MODULE: {name}')
        imports.add(name)
    _require(entry in imports, where, f'audit entry module not imported: {entry}')
    _require(record['imports'] == dict(Counter(name.split('.')[0] for name in imports)),
             where, 'audit import counters disagree with transcript')

    # Principal ROOTs are emitted in argument order, before runtime records.
    # Runtime ROOTs are emitted once per csimp occurrence, immediately after
    # its LOWERING. The same proof may be checked more than once.
    proof_end = counts['MODULE'] + len(principal)
    _require(proof_end < len(rows), where, 'audit proof roots missing from transcript')
    homes, types, bodies, roots, local_redirects = {}, {}, {}, {}, {}
    lowerings, targets = set(), set()
    pending = None
    for i in range(counts['MODULE'], len(rows) - 1):
        kind, name = rows[i][:2]
        if i < proof_end:
            expected = principal[i - counts['MODULE']]
            _require(kind == 'ROOT' and name == expected, where, f'audit proof roots: expected {expected}')
        elif pending is not None:
            source, proof = pending
            _require(kind == 'ROOT' and name == proof, where,
                     f'audit substitution proof missing for {source}: expected {proof}')
            pending = None
        else:
            _require(kind != 'ROOT', where, f'audit substitution proof without csimp lowering: {name}')
        _require(kind != 'MODULE', where, 'audit import record after module prefix')
        module, *payload = rows[i][2:]
        _require(_NAME.fullmatch(name) and module in imports, where, f'audit declaration name or module: {name} ({module})')
        _require(homes.setdefault(name, module) == module, where, f'audit inconsistent declaration module: {name}')
        top = module.split('.')[0]
        local = module == entry or top in OWNERS
        if kind in ('ROOT', 'BODY'):
            _require(_DECIMAL.fullmatch(payload[0]), where, f'audit invalid type hash: {name}')
            _require(types.setdefault(name, payload[0]) == payload[0], where, f'audit inconsistent type hash: {name}')
        if kind == 'ROOT':
            axiom_list = payload[1]
            _require(axiom_list.startswith('#[') and axiom_list.endswith(']'), where, f'audit root axiom syntax: {name}')
            axioms = axiom_list[2:-1].split(', ') if axiom_list != '#[]' else []
            unique = set(axioms)
            _require(unique <= _ALLOWED_AXIOMS and len(axioms) == len(unique),
                     where, f'audit root axiom policy: {name}')
            _require(roots.setdefault(name, axiom_list) == axiom_list, where, f'audit inconsistent repeated ROOT: {name}')
        elif kind == 'BODY':
            _require(name not in bodies, where, f'audit duplicate BODY: {name}')
            _require(local and _DECIMAL.fullmatch(payload[1]), where, f'audit body module or hash: {name}')
            bodies[name] = module
        else:
            _require(name not in lowerings, where, f'audit duplicate LOWERING: {name}')
            _require(payload[0] in ('extern=true', 'extern=false'), where, f'audit lowering extern flag: {name}')
            extern = payload[0] == 'extern=true'
            redirect = _option(payload[1], 'implemented_by', f'{where}: audit lowering {name}')
            csimp = _option(payload[2], 'csimp', f'{where}: audit lowering {name}')
            proof = _option(payload[3], 'proof', f'{where}: audit lowering {name}')
            _require((csimp is None) == (proof is None), where, f'audit substitution proof or target missing: {name}')
            _require(extern or redirect or csimp, where, f'audit lowering has no substitution: {name}')
            lowerings.add(name)
            targets.update(target for target in (redirect, csimp) if target is not None)
            if local:
                # The only local override exported by Audit.lean is the
                # reviewed generated constructor-tag implementation.
                _require(not extern and csimp is None and name.endswith('.ctorIdx') and redirect == name + '._impl',
                         where, f'audit local substitution is not a constructor tag: {name}')
                _require(rows[i + 1][:2] == ['BODY', name], where, f'audit local substitution missing original body: {name}')
                local_redirects[name] = redirect
            pending = (name, proof) if proof is not None else None
    _require(pending is None, where, f'audit substitution proof missing for {pending}')
    for name, target in local_redirects.items():
        _require(bodies.get(target) == bodies[name] and types[target] == types[name],
                 where, f'audit local substitution target body or type disagrees: {name}')
    if worker:
        missing = set(extra) - bodies.keys()
        _require(bodies.get('main') == entry and not missing,
                 where, f'audit worker reachability: entry or required bodies missing ({sorted(missing)})')
    if entry == GROUPHASH_WORKER:
        _require(worker and arguments == GROUPHASH_ROUTES['grouphash-worker'], where,
                 'unexpected GroupHash worker roots')
    else:
        missing = set(policy['runtimeRoots']) - bodies.keys()
        _require(not missing, where, f'audit runtime reachability: missing bodies {sorted(missing)}')
        decoder_module = PRIMITIVES + '.Decode'
        decoder = f'_private.{decoder_module}.0.{PRIMITIVES}.recover'
        _require(bodies.get(decoder) == decoder_module, where,
                 'audit runtime reachability: private decoder dependency missing')
    if arguments in GROUPHASH_ROUTES.values():
        _require(not any(m.startswith(('Clean.', 'Ironwood.', 'Zcash.Primitives.Ironwood')) for m in imports),
                 where, 'unexpected verifier dependency in GroupHash')
    # DONE counts the traversal's seen set, including unprinted external and
    # body-less declarations, not the number of BODY or ROOT rows.
    _require(visited >= len(targets.union(bodies, lowerings, principal)),
             where, 'audit visited count is below the visible traversal lower bound')
    return imports


def _check_direct_imports(where, imports_by_route, source_imports):
    # The binary transcript is evidence, not the import policy. Check each
    # route independently: a different route may legitimately have the edge.
    for tag, imported in imports_by_route.items():
        for module, dependencies in source_imports.items():
            if module in imported:
                missing = dependencies - imported
                _require(not missing, f'{where}/{tag}',
                         f'audit source imports: {module} is missing {sorted(missing)}')


def verify_audit(branch, directory, source_root, compiler):
    """Locate a branch in the detached multi-checkout layout."""
    checkout = source_root / ('main' if branch in ('redpallas', 'sinsemilla', 'grouphash') else branch)
    return verify_checkout_audit(branch, directory, checkout, compiler)


def verify_checkout_audit(branch, directory, checkout, compiler):
    """Check selected audit transcripts and source bytes, not a fresh Lean traversal."""
    routes = {'main': MAIN, 'nu8': NU8, 'redpallas': REDPALLAS, 'sinsemilla': SINSEMILLA,
              'grouphash': GROUPHASH_ROUTES, 'nu8-historical': REDPALLAS,
              'nu8-redpallas': NU8_REDPALLAS, 'nu8-protocol-sinsemilla': NU8_PROTOCOL}.get(branch)
    where = f'audit {branch}'
    _require(routes is not None, where, 'unknown branch')
    manifest = directory / 'inventory.json'
    record = keys(strict_json(_read_bytes(manifest, where), manifest), {'compiler', 'audits', 'modules'}, where)
    compiler_where = f'{where}: audit compiler identity'
    for selected in (compiler, record['compiler']):
        _identity(selected, compiler_where, extra=('version',))
        _require(isinstance(selected['version'], str), compiler_where, 'invalid version')
    _require(record['compiler'] == compiler, compiler_where, 'does not match selected compiler')
    try:
        checked_lean_toolchain(checkout, compiler['version'])
    except (OSError, KeyError, ValueError) as error:
        raise ValueError(f'{compiler_where}: {error}') from error
    try:
        require_package(checkout / 'lean')
    except (OSError, KeyError, ValueError) as error:
        raise ValueError(f'{where}: audit owner package: {error}') from error

    routes_where = f'{where}: audit route set'
    keys(record['audits'], routes, routes_where)
    keys({path.stem: None for path in directory.glob('*.log')}, routes, routes_where)
    policy = _audit_roots(checkout)
    owned, imports_by_route = set(), {}
    for tag, arguments in routes.items():
        route_where = f'{where}/{tag}'
        audit = record['audits'][tag]
        _identity(audit, route_where, extra=('arguments', 'visited', 'declarations', 'imports'))
        _require(audit['arguments'] == arguments, route_where, 'audit route arguments disagree with selected route')
        _require(type(audit['visited']) is int and audit['visited'] > 0, route_where, 'audit visited count must be a positive integer')
        for field, role in (('declarations', 'declaration'), ('imports', 'import')):
            counts = audit[field]
            _require(isinstance(counts, dict) and all(type(n) is int and n > 0 for n in counts.values()),
                     route_where, f'audit {role} counters must be positive integers')
        data = _read_bytes(directory / f'{tag}.log', route_where)
        _require(len(data) == audit['bytes'] and sha256(data).hexdigest() == audit['sha256'],
                 route_where, 'audit log identity disagrees with inventory')
        imported = _check_audit_log(route_where, _utf8(data, route_where), audit, arguments, policy)
        imports_by_route[tag] = imported
        owned.update(name for name in imported if name.partition('.')[0] in OWNERS)

    modules = keys(record['modules'], owned, f'{where}: audit owned import coverage')
    source_imports = {}
    for name, row in modules.items():
        rel = _source_path(name)
        source_where = f'{where}: audit source identity {name}'
        _identity(row, source_where, extra=('source', 'compiled'), min_bytes=0)
        _require(row['source'] == rel.as_posix(), source_where, 'wrong owner source path')
        data = _read_bytes(checkout / rel, source_where)
        _require(len(data) == row['bytes'] and sha256(data).hexdigest() == row['sha256'],
                 source_where, 'source bytes disagree')
        source_imports[name] = {edge.module for edge in read_header(_utf8(data, source_where)).imports
                                if not edge.meta}
        compiled_where = f'{where}: audit compiled identity {name}'
        for suffix, identity in keys(row['compiled'], _COMPILED, compiled_where).items():
            _identity(identity, f'{compiled_where}{suffix}')

    _check_direct_imports(where, imports_by_route, source_imports)
    return {'privateGroups': len(modules), 'routes': sorted(routes),
            'compiledArtifacts': 'retained identities; bytes excluded',
            'compiler': 'retained identity; executable excluded',
            'coverage': 'retained transcript; no fresh environment traversal'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    route = parser.add_mutually_exclusive_group()
    route.add_argument('--nu8', action='store_true')
    route.add_argument('--redpallas', action='store_true')
    route.add_argument('--nu8-redpallas', action='store_true')
    route.add_argument('--nu8-protocol-sinsemilla', action='store_true')
    route.add_argument('--sinsemilla', action='store_true')
    route.add_argument('--grouphash', action='store_true')
    args = parser.parse_args()
    if Path.cwd() != ROOT / 'lean':
        parser.error('run from the unified lean/ Lake package')
    args.output.mkdir(parents=True, exist_ok=True)
    routes = (NU8_PROTOCOL if args.nu8_protocol_sinsemilla else NU8_REDPALLAS if args.nu8_redpallas else
              SINSEMILLA if args.sinsemilla else GROUPHASH_ROUTES if args.grouphash else
              REDPALLAS if args.redpallas else NU8 if args.nu8 else MAIN)
    result = inventory(routes, args.output)
    (args.output / 'inventory.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'moduleGroups': len(result['modules']), 'routes': list(result['audits'])}))


if __name__ == '__main__':
    main()
