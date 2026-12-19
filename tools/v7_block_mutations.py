"""Isolated original-block semantic mutations and detached evidence verification.

This qualification consumes the block probe, not a surrogate implementation.  The
independent reader supplies both the positive and the exact mutated observation.
"""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

import mixed_block_reference as old
import typed_coin_reference as coins
import v7_block_cases as corpus
import v7_block_reference as ref
from mutation_module_closure import Closure
from v7_digest_json import equal, load, loads

PROBE = 'Zcash/Runtime/WireV7/BlockProbe.lean'
EXEC = 'Zcash/Experimental/NU8/Block/Exec.lean'
RESOLVER = 'Zcash/Experimental/NU8/Block/Resolver.lean'
COVERAGE = 'Zcash/Experimental/NU8/Authorization/Shielded/Coverage.lean'
AUTH = 'Zcash/Commitments/AuthorizationMerkle/Exec.lean'
HISTORY = 'Zcash/Commitments/HistoryAuthorization/Exec.lean'
HISTORY_SPEC = 'Zcash/Commitments/HistoryAuthorization/Spec.lean'
ROOTS = [Closure.name(PROBE), Closure.name(HISTORY)]
CONFIG = 'profiles/configured-regtest-nu7.json'

# Each replacement changes the execution path, leaving the reporting code intact.
FAULTS = {
    'drop-v7-leaf': (EXEC,
        'TransactionMerkle.reduce sha (rows.map Row.txid)',
        'TransactionMerkle.reduce sha ((rows.filter fun r => match r.body with | .v7 .. => false | _ => true).map Row.txid)',
        'legacy-placeholder-padding', 'single-v1'),
    'v7-as-legacy': (EXEC,
        '⟨i, (Wire.Tx.v7 original).source, .v7 v result, hash32 result.auth⟩',
        '⟨i, (Wire.Tx.v7 original).source, .v7 v result, AuthorizationMerkle.preV5Leaf⟩',
        'single-v7', 'single-v1'),
    'truncate-paired-list': (EXEC,
        'TransactionMerkle.reduce sha (rows.map Row.txid)',
        'TransactionMerkle.reduce sha (if rows.length > 1 then ((plan.view.transactions.zip rows).dropLast.map fun pair => pair.2.txid) else rows.map Row.txid)',
        'legacy-placeholder-padding', 'single-v1'),
    'wrong-padding': (AUTH,
        '.ok (reduceNodes hash (paddedLeaves leaves))',
        '.ok (reduceNodes hash (leaves ++ List.replicate (paddedLength leaves - leaves.length) preV5Leaf))',
        'legacy-placeholder-padding', 'single-v1'),
    'omit-terminator': (HISTORY,
        '(hash personalization (Input parent authorization))',
        '(hash personalization (parent.toWireBytes ++ authorization.toWireBytes))',
        'context-match', 'single-v7'),
    'different-interval': (EXEC,
        'sha (BlockProjection.originalBlockBytes plan.view)',
        'sha plan.view.cursor.bytes',
        'all-grammars', 'single-v1'),
    'early-parent-reset': (HISTORY,
        '(hash personalization (Input parent authorization))',
        '(hash personalization (Input Zcash.Types.Hash32.zero authorization))',
        'context-match', 'context-reset-history'),
    'bypass-manifest-coverage': (RESOLVER,
        'def manifest (b : Result) : List Coins.Occurrence := b.rows.map occurrence',
        'def manifest (b : Result) : List Coins.Occurrence :=\n  if b.rows.length > 1 then (b.rows.map occurrence).dropLast else b.rows.map occurrence',
        'resolver-two-level-chain', 'resolver-single-positive'),
    'omit-cut-equality': (RESOLVER,
        ' ∨ parent.economics.cut ≠ ctx.cut ∨', ' ∨',
        'resolver-cut-successor', 'resolver-single-positive'),
    'substitute-occurrence': (RESOLVER,
        'def manifest (b : Result) : List Coins.Occurrence := b.rows.map occurrence',
        'def manifest (b : Result) : List Coins.Occurrence :=\n'
        '  match b.rows.map occurrence with\n'
        '  | cb :: a :: b :: rest => cb :: a :: {b with source := a.source} :: rest\n'
        '  | rows => rows',
        'resolver-two-level-chain', 'resolver-pq-parent-spend'),
    'scan-capability-first': (RESOLVER,
        '  inspectRows parameters 0 b.rows',
        '  if let some row := b.rows.find? (fun r => !capable r) then throw (.unsupported row.ordinal)\n'
        '  inspectRows parameters 0 b.rows',
        'resolver-frame-before-unsupported', 'resolver-v5-budget-exact'),
    'shielded-prefix-coverage': (COVERAGE,
        'plan.rows.flatten', '(plan.rows.flatten.take answers.length)',
        'resolver-shielded-finish', 'resolver-shielded-single'),
}


def _require(value, message):
    if not value:
        raise ValueError(message)


def _json(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()


def _save(path, value):
    path.write_bytes(_json(value))


def _regular_evidence(directory):
    for path in directory.iterdir():
        if path.name == 'module-artifacts':
            continue
        _require(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1,
                 'indirect evidence artifact: ' + str(path))


def _replace(text, before, after):
    _require(text.count(before) == 1, 'non-unique mutation anchor: ' + before)
    return text.replace(before, after, 1)


def _changes(root, name):
    path, before, after, _, _ = FAULTS[name]
    source = (root / 'lean' / path).read_text()
    if name == 'shielded-prefix-coverage':
        # Weaken finish and Covered together, including the scope of atJob.
        # The equivalence still has to compile. Neither the block caller nor
        # its independent, full-inventory expectation changes.
        for anchor in ('if answers.map Answer.job = ', 'order : answers.map Answer.job = ',
                       '↔ (answers.map Answer.job = ', '(hit : '):
            source = _replace(source, anchor + before, anchor + after)
        return {path: source}
    return {path: _replace(source, before, after)}


def _requests():
    rows = {name: deepcopy(q) for name, _, q in corpus.cases()}
    for label in ('resolver-two-level-chain', 'resolver-single-positive'):
        observed = ref.expected(rows[label])
        _require(observed['contextCheck'] == 'ok' and 'error' not in observed['resolver'],
                 label + ': expected a successful manifest handoff')
    return rows


def _wire(x):
    return bytes.fromhex(x)[::-1]


def _tree(result, leaves):
    raw = [_wire(x) for x in leaves]
    root, mutated, _ = old._transaction_tree(raw)
    result['transactionRoot'] = old._display(root)
    result['legacyTailMutated'] = mutated


def _auth_tree(result, leaves):
    raw = [_wire(x) for x in leaves]
    root, padded, parents = old._authorization_tree(raw)
    result['authorizationRoot'] = old._display(root)
    result['referenceLayers']['authorizationTree'] = {
        'leaves': leaves, 'paddedLeaves': [old._display(x) for x in padded], 'parents': parents}


def _combined(result, q, *, parent=None, terminate=True):
    layer = result['referenceLayers']['combinedCommitment']
    raw_parent = _wire(q['context']['history'] if parent is None else parent)
    auth = _wire(result['authorizationRoot'])
    message = raw_parent + auth + (old.ZERO32 if terminate else b'')
    digest = old._display(old._blake(old.COMMITMENT_PERSONALIZATION, message))
    # Reporting reconstructs the specification's preimage from the supplied
    # context, independently of the mutated call that produced the digest.
    result['combinedCommitment'] = digest
    layer['digest'] = digest
    if result['contextCheck'] in ('ok', 'combined'):
        result['contextCheck'] = 'ok' if result['header']['commitment'] == digest else 'combined'


def _mutant_expected(name, q, baseline):
    r = deepcopy(baseline)
    if name == 'drop-v7-leaf':
        leaves = [o['txid'] for o in r['occurrences'] if o['format'] != 'v7']
        _tree(r, leaves)
    elif name == 'truncate-paired-list':
        leaves = [o['txid'] for o in r['occurrences']]
        _tree(r, leaves[:-1] if len(leaves) > 1 else leaves)
    elif name == 'v7-as-legacy':
        for occurrence in r['occurrences']:
            if occurrence['format'] == 'v7':
                occurrence['authorizationLeaf'] = 'ff' * 32
        _auth_tree(r, [o['authorizationLeaf'] for o in r['occurrences']])
    elif name == 'wrong-padding':
        leaves = [_wire(o['authorizationLeaf']) for o in r['occurrences']]
        padded = leaves + [old.PRE_V5_AUTHORIZATION_LEAF] * ((1 << (len(leaves)-1).bit_length()) - len(leaves))
        root, _, _ = old._authorization_tree(padded)
        r['authorizationRoot'] = old._display(root)
    elif name == 'omit-terminator':
        if r['combinedCommitment'] is not None:
            _combined(r, q, terminate=False)
    elif name == 'early-parent-reset':
        if r['combinedCommitment'] is not None:
            _combined(r, q, parent='00' * 32)
    elif name == 'different-interval':
        r['header']['rawSha256'] = hashlib.sha256(bytes.fromhex(q['sourceHex'])).hexdigest()
    elif name in ('bypass-manifest-coverage', 'omit-cut-equality', 'substitute-occurrence'):
        occurrences = ref.manifest(q, r['occurrences'])
        if name == 'bypass-manifest-coverage' and len(occurrences) > 1:
            occurrences.pop()
        if name == 'substitute-occurrence' and len(occurrences) >= 3:
            a, b = (o['source'] for o in occurrences[1:3])
            width = lambda s: int(s['limit']) - int(s['start'])
            _require(width(a) == width(b) and a != b, 'expected distinct same-width intervals')
            occurrences[2]['source'] = a
        r['resolver'] = coins.expected(dict(q['resolver'], transactions=occurrences))
    elif name == 'scan-capability-first':
        for row in r['occurrences']:
            if row['format'] not in ('v5', 'v6', 'v7'):
                r['resolver'] = {'id': q['id'], 'parent': r['resolver']['parent'],
                                 'error': f"unsupported:{row['ordinal']}"}
                break
    elif name == 'shielded-prefix-coverage':
        attempts = r['resolver']['shielded']['attempts']
        schedule = attempts[0]['jobs']
        for attempt in attempts:
            jobs = attempt['jobs']
            if jobs == schedule[:len(jobs)]:
                attempt['outcome'] = 'covered'
    else:
        raise ValueError('unknown fault ' + name)
    return r


def _payload(requests):
    lines = []
    for request in requests:
        q = deepcopy(request)
        q['shaRows'] = ref.sha_rows(request)
        # The shifted-interval challenge still supplies truthful SHA for both
        # the intended and the mutated interval.
        raw = bytes.fromhex(request['sourceHex'])
        if not any(row['input'] == raw.hex() for row in q['shaRows']):
            q['shaRows'].append({'input': raw.hex(), 'digest': hashlib.sha256(raw).hexdigest()})
        lines.append(json.dumps(q, sort_keys=True, separators=(',', ':'), allow_nan=False))
    return ('\n'.join(lines) + '\n').encode()


def _process(cmd, cwd, env, payload=None):
    p = subprocess.run(cmd, cwd=cwd, env=env, input=payload, capture_output=True, timeout=180)
    def portable(data):
        text = data.decode()
        if payload is None:  # compiler diagnostics, never the observed JSONL
            return text.replace(env['LEAN_PATH'], '<overlay>').replace(str(cwd.parent), '<root>')
        return text
    return {'code': p.returncode, 'stdout': portable(p.stdout), 'stderr': portable(p.stderr)}


def _commands(modules, proof=False):
    return {'compileModules': modules,
            'compileArgv': ['<selected-lean>', '-R', '<overlay>', '-o',
                            '<overlay>/<module>.olean', '<overlay>/<module>.lean'],
            'terminalArgv': (['<selected-lean>', '-R', '<overlay>', '<overlay>/' + HISTORY]
                             if proof else ['<selected-lean>', '-R', '<overlay>', '--run',
                                            '<overlay>/' + PROBE, '<root>/' + CONFIG, 'pure']),
            'nativeArgv': None if proof else ['<probe>', '<root>/' + CONFIG, 'pure'],
            'freshArgv': None if proof else ['<selected-lean>', '-R', '<pristine>', '--run',
                                              '<pristine>/' + PROBE, '<root>/' + CONFIG, 'pure'],
            'stdin': None if proof else 'requests with independently computed shaRows as JSONL',
            'workingDirectory': 'lean', 'nativeWorkingDirectory': None if proof else '.'}


def _responses(process):
    _require(isinstance(process, dict) and set(process) == {'code', 'stdout', 'stderr'}
             and type(process['code']) is int and process['code'] == 0
             and isinstance(process['stdout'], str) and process['stderr'] == '',
             'invalid probe process evidence: ' + repr(process))
    return [loads(line) for line in process['stdout'].splitlines()]


def _compile(root, closure, overlay, changes, terminal):
    changed = {Closure.name(p): s for p, s in changes.items()}
    affected = closure.affected(changed, [terminal])
    _require(terminal in affected, 'mutation does not reach terminal')
    env, inventory = closure.overlay(overlay, affected)
    for path, text in changes.items():
        (overlay / path).write_text(text)
    logs = []
    for module in affected:
        if module == terminal:
            continue
        closure.check(overlay, inventory, changed)
        source = overlay / Closure.relative(module)
        process = _process([str(closure.lean), '-R', str(overlay), '-o', str(source.with_suffix('.olean')), str(source)], root / 'lean', env)
        logs.append({'module': module, **process})
        _require(process['code'] == 0, 'mutant dependency failed: ' + module + '\n' + process['stdout'] + process['stderr'])
        closure.produced(overlay, inventory, module)
    closure.check(overlay, inventory, changed)
    return env, inventory, affected, logs


def _witness_sources(root, altered):
    spec = (root / 'lean' / HISTORY_SPEC).read_text()
    if altered:
        spec = _replace(spec, 'parent.toWireBytes ++ authorization.toWireBytes ++ Hash32.zero.toWireBytes',
                        'parent.toWireBytes ++ authorization.toWireBytes')
    source = (root / 'lean' / HISTORY).read_text()
    source += ('\n-- Fixed literal checks the independent specification, not an imported proof.\n'
        'theorem blockMutation_fixedWitness :\n'
        '    (Zcash.Commitments.HistoryAuthorization.Input Zcash.Types.Hash32.zero Zcash.Types.Hash32.zero).size = 96 := by\n'
        '  decide\n')
    return {HISTORY_SPEC: spec, HISTORY: source}


def _valid_logs(logs, modules, codes):
    return (isinstance(logs, list) and len(logs) == len(modules)
            and all(isinstance(row, dict) and set(row) == {'module', 'code', 'stdout', 'stderr'}
                    and row['module'] == module and type(row['code']) is int
                    and row['code'] == code and isinstance(row['stdout'], str)
                    and isinstance(row['stderr'], str)
                    and (code != 0 or 'error:' not in row['stdout'] + row['stderr'])
                    for row, module, code in zip(logs, modules, codes)))


def _proof_failure(log, source):
    text = log['stdout'] + log['stderr']
    errors = [line for line in text.splitlines() if 'error:' in line]
    witness_line = len(source.splitlines())
    return (log['code'] == 1 and len(errors) == 1
            and ('Exec.lean:' + str(witness_line) + ':') in errors[0]
            and 'Tactic `decide`' in text and 'false' in text and '96' in text)


def run(root, output, probe, tools):
    root, output, probe = Path(root).resolve(), Path(output), Path(probe).resolve()
    output.mkdir(parents=True, exist_ok=False)
    rows = _requests()
    summary = {}
    with tempfile.TemporaryDirectory(prefix='v7-block-mutations-') as tmp:
        temp = Path(tmp).resolve()
        closure = Closure(root, ROOTS, temp / 'pristine')
        _require(closure.compiler == tools['lean'] and closure.sysroot == tools['sysroot'], 'selected toolchain mismatch')
        closure.retain(closure.directory, output / 'module-artifacts', closure.order, closure.inventory)
        for name, (_, _, _, challenge, positive) in FAULTS.items():
            dst = output / name; dst.mkdir()
            requests = [rows[challenge], rows[positive]]
            baseline = [ref.expected(q) for q in requests]
            expected = [_mutant_expected(name, q, x) for q, x in zip(requests, baseline)]
            _require(all(x.get('status') == 'ok' for x in baseline) and expected[0] != baseline[0] and expected[1] == baseline[1], name + ': invalid challenge or positive')
            payload = _payload(requests)
            native = _process([str(probe), str(root / CONFIG), 'pure'], root, closure.env, payload)
            fresh = _process([str(closure.lean), '-R', str(closure.directory), '--run', str(closure.directory / PROBE), str(root / CONFIG), 'pure'], root / 'lean', closure.env, payload)
            _require(equal(_responses(native), baseline) and equal(_responses(fresh), baseline), name + ': baseline mismatch')
            changes = _changes(root, name)
            overlay = temp / name
            env, inventory, affected, logs = _compile(root, closure, overlay, changes, Closure.name(PROBE))
            result = _process([str(closure.lean), '-R', str(overlay), '--run', str(overlay / PROBE), str(root / CONFIG), 'pure'], root / 'lean', env, payload)
            _require(equal(_responses(result), expected), name + ': wrong fault effect or positive')
            changed = {Closure.name(p): s for p, s in changes.items()}
            closure.retain(overlay, dst / 'module-artifacts', affected[:-1], inventory, changed, source_only=Closure.name(PROBE))
            for key, value in {'requests': requests, 'baseline': baseline, 'expected': expected,
                               'native': native, 'fresh': fresh, 'mutant': result, 'compile': logs,
                               'commands': _commands(affected[:-1])}.items():
                _save(dst / (key + '.json'), value)
            summary[name] = 'behavioral-kill'
        for altered in (False, True):
            name = 'fixed-witness-rejected' if altered else 'fixed-witness-positive'
            dst = output / name; dst.mkdir()
            changes = _witness_sources(root, altered)
            env, inventory, affected, logs = _compile(root, closure, temp / name, changes, Closure.name(HISTORY))
            source = temp / name / HISTORY
            final = _process([str(closure.lean), '-R', str(temp / name), str(source)], root / 'lean', env)
            _require(_proof_failure(final, changes[HISTORY]) if altered else
                     _valid_logs([{'module': Closure.name(HISTORY), **final}], [Closure.name(HISTORY)], [0]),
                     name + ': wrong proof outcome: ' + final['stdout'] + final['stderr'])
            closure.retain(temp / name, dst / 'module-artifacts', affected[:-1], inventory,
                           {Closure.name(p): s for p, s in changes.items()}, source_only=Closure.name(HISTORY))
            _save(dst / 'compile.json', logs + [{'module': Closure.name(HISTORY), **final}])
            _save(dst / 'commands.json', _commands(affected[:-1], proof=True))
            summary[name] = 'expected-proof-failure' if altered else 'proof-positive'
    return summary


def verify(root, output, tools):
    root, output = Path(root).resolve(), Path(output)
    names = set(FAULTS) | {'fixed-witness-rejected', 'fixed-witness-positive', 'module-artifacts'}
    _require(output.is_dir() and not output.is_symlink() and {p.name for p in output.iterdir()} == names, 'mutation inventory mismatch')
    closure = Closure(root, ROOTS, None)
    closure.verify_retained(output / 'module-artifacts', closure.order, compiler=tools['lean'], sysroot=tools['sysroot'])
    rows = _requests(); summary = {}
    for name, (_, _, _, challenge, positive) in FAULTS.items():
        dst = output / name
        _require(dst.is_dir() and not dst.is_symlink() and {p.name for p in dst.iterdir()} == {'module-artifacts', 'requests.json', 'baseline.json', 'expected.json', 'native.json', 'fresh.json', 'mutant.json', 'compile.json', 'commands.json'}, name + ': inventory mismatch')
        _regular_evidence(dst)
        requests = [rows[challenge], rows[positive]]
        baseline = [ref.expected(q) for q in requests]
        expected = [_mutant_expected(name, q, x) for q, x in zip(requests, baseline)]
        _require(expected[0] != baseline[0] and expected[1] == baseline[1], name + ': ineffective witness')
        _require(equal(load(dst / 'requests.json'), requests) and equal(load(dst / 'baseline.json'), baseline) and equal(load(dst / 'expected.json'), expected), name + ': substituted witness')
        _require(equal(_responses(load(dst / 'native.json')), baseline) and equal(_responses(load(dst / 'fresh.json')), baseline) and equal(_responses(load(dst / 'mutant.json')), expected), name + ': substituted observation')
        changes = {Closure.name(p): s for p, s in _changes(root, name).items()}
        affected = closure.affected(changes, [Closure.name(PROBE)])
        closure.verify_retained(dst / 'module-artifacts', affected[:-1], changes, tools['lean'], tools['sysroot'], source_only=Closure.name(PROBE))
        logs = load(dst / 'compile.json')
        _require(equal(load(dst / 'commands.json'), _commands(affected[:-1])) and
                 _valid_logs(logs, affected[:-1], [0] * (len(affected) - 1)), name + ': compilation evidence')
        summary[name] = 'behavioral-kill'
    for altered in (False, True):
        name = 'fixed-witness-rejected' if altered else 'fixed-witness-positive'
        dst = output / name
        _require(dst.is_dir() and not dst.is_symlink() and {p.name for p in dst.iterdir()} == {'module-artifacts', 'compile.json', 'commands.json'}, name + ': inventory mismatch')
        _regular_evidence(dst)
        changes = {Closure.name(p): s for p, s in _witness_sources(root, altered).items()}
        affected = closure.affected(changes, [Closure.name(HISTORY)])
        closure.verify_retained(dst / 'module-artifacts', affected[:-1], changes, tools['lean'], tools['sysroot'], source_only=Closure.name(HISTORY))
        logs = load(dst / 'compile.json')
        codes = [0] * (len(affected) - 1) + [1 if altered else 0]
        _require(equal(load(dst / 'commands.json'), _commands(affected[:-1], proof=True)) and
                 _valid_logs(logs, affected, codes) and
                 (not altered or _proof_failure(logs[-1], changes[Closure.name(HISTORY)])),
                 name + ': wrong proof evidence')
        summary[name] = 'expected-proof-failure' if altered else 'proof-positive'
    return summary
