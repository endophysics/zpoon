"""Isolated source mutations against the original-byte digest probe.

The reference is the independent ZIP-248 reader; retained Lean is never executed
by verification. Commands are relative to the project and temporary overlay.
"""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

import v7_digest_cases as cases
import v7_digest_reference as reference
from v7_digest_json import equal, load, loads
from mutation_module_closure import Closure

D = 'Zcash/Transaction/Digest/V7/'
PROBE = 'Zcash/Runtime/WireV7/DigestProbe.lean'
PROOF = D + 'TreeProofs.lean'
ROOTS = [Closure.name(PROBE), Closure.name(PROOF)]
# (file, exact old text, replacement, witness, targeted trace role, field, operation)
FAULTS = {
 'map-tags': ('Build.lean', '(.bytes (key x.key)) (child x.body)', '(.bytes .empty) (child x.body)', 'mixed-pure', 'effects', 'input', 'untag'),
 'conditional-empty': ('Build.lean', 'if ss.isEmpty then .bytes .empty else', 'if false then .bytes .empty else', 'sapling-output-only', 'spends', 'input', 'nonempty'),
 'pq-empty-effects': ('Build.lean', '(pqEffects t)', '(if t.pqInputs.isEmpty && t.pqOutputs.isEmpty then .empty else pqEffects t)', 'legacy-all', 'pqEffects', 'input', 'empty'),
 'pq-spent': ('Build.lean', 'let pq := collect c.pq fun x => pqOutput x.output', 'let pq := ByteArray.empty', 'site-2-binding-binding', 'pqSpent', 'input', 'empty'),
 'local-index': ('Context.lean', 'legacyContext input.data coin (appendLE .empty 2 i)', 'legacyContext input.data coin (appendLE .empty 2 0)', 'site-0-legacy-1', 'signature', 'input', 'lastzero'),
 'le16-bound': ('Context.lean', 'if i < 65536 then some (appendLE .empty 2 i) else none', 'if i < 65535 then some (appendLE .empty 2 i) else none', 'index-65535', '', '', 'index'),
 'legacy-context-bound': ('Context.lean', '| .legacy, some i =>\n      if i < 65536 then', '| .legacy, some i =>\n      if i < 65537 then', 'legacy-context-65536', '', '', 'transparent-overflow'),
 'pq-context-bound': ('Context.lean', '| .pq, some i =>\n      if i < 65536 then', '| .pq, some i =>\n      if i < 65537 then', 'pq-context-65536', '', '', 'transparent-overflow'),
 'metadata': ('Build.lean', 'def sig (r : Shielded.SignatureValue) := frame r.info ++ r.signature', 'def sig (r : Shielded.SignatureValue) := r.signature', 'sapling-spend-only', 'saplingAuth', 'input', 'shorter'),
 'ironwood-domain': ('Build.lean', 'domain "ZTxIdIrnActCH_v6"', 'domain "ZTxIdOrcActCHash"', 'pool-4-disabled', 'ironwoodCompact', 'person', 'orchard'),
 'proof-size': ('Build.lean', 'let body := a.anchor ++ a.proof ++ collect a.actionSigs sig ++ sig a.binding', 'let body := a.anchor ++ frame a.proof ++ collect a.actionSigs sig ++ sig a.binding', 'pool-3-disabled', 'orchardAuth', 'input', 'proofsize'),
 'coinbase-count': ('Build.lean', 'let ds := count c.deposits.length ++ collect c.deposits', 'let ds := collect c.deposits', 'coinbase-raw-counts', 'coinbase', 'input', 'depositcount'),
 'selected-context': ('Context.lean', 'legacyContext input.data coin (appendLE .empty 2 i)', 'legacyContext input.data { coin with output := { coin.output with value := 0 } } (appendLE .empty 2 i)', 'site-0-legacy-1', 'signature', 'input', 'selectedvalue'),
 'context-bypass': ('Context.lean', 'if CoinsMatch v occurrence coins then', 'if True then', 'wrong-occurrence', '', '', 'bypass'),
 'anchor-effects': ('Build.lean', 'def plan (f : Fields) (work : Option (Coins × List Signing)) : Plan :=\n  ⟨identity f.effects, auth f.effects.header.branch f.auths, work.map fun w => sign w.1 w.2⟩', 'def plan (f : Fields) (work : Option (Coins × List Signing)) : Plan :=\n  let anchor := f.auths.foldl (fun b x => match x.body with | .sapling a => a.anchor.getD .empty | _ => b) ByteArray.empty\n  let tx := identity f.effects\n  let tx := match tx.body with\n    | .cat h (.cat d (.hash r p b)) => { tx with body := .cat h (.cat d (.hash r p (.cat b (.bytes anchor)))) }\n    | _ => tx\n  ⟨tx, auth f.effects.header.branch f.auths, work.map fun w => sign w.1 w.2⟩', 'changed-sapling-anchor', 'effects', 'input', 'anchor'),
 'no-input-shortcut': ('Staged.lean', '    ⟨txid, auth, observations.map Observation.digest,\n      txTrace', '    ⟨txid, auth, (match signing.amounts.body, signing.scripts.body, signing.pqSpent.body with\n      | .bytes a, .bytes b, .bytes c => if a.isEmpty && b.isEmpty && c.isEmpty then observations.map (fun _ => txid) else observations.map Observation.digest\n      | _, _, _ => observations.map Observation.digest),\n      txTrace', 'sapling-spend-only', '', '', 'shortcut'),
}

POSITIVE = {
 'map-tags': 'empty-roots', 'conditional-empty': 'sapling-spend-only',
 'pq-empty-effects': 'pq-all', 'pq-spent': 'sapling-spend-only',
 'local-index': 'site-0-pq-0', 'le16-bound': 'index-65534',
 'legacy-context-bound': 'legacy-context-65535', 'pq-context-bound': 'pq-context-65535',
 'metadata': 'empty-roots', 'ironwood-domain': 'pool-3-disabled',
 'proof-size': 'sapling-spend-only', 'coinbase-count': 'empty-roots',
 'selected-context': 'site-2-binding-binding', 'context-bypass': 'mixed-pure',
 'no-input-shortcut': 'mixed-pure', 'anchor-effects': 'empty-roots',
}


def _json(x):
    return (json.dumps(x, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _source(root, name):
    return (root / 'lean' / D / name).read_text()


def _mutate(text, old, new):
    _require(text.count(old) == 1, 'mutation anchor is not unique: ' + old)
    return text.replace(old, new, 1)


def _fault_source(root, name, module, old, new):
    source = _mutate(_source(root, module), old, new)
    if name == 'anchor-effects':
        source = _mutate(source, 'a.anchor.getD .empty ++ collect a.spendProofs id', 'collect a.spendProofs id')
    return source


def _rows():
    rows = {r['id']: r for _, r in cases.cases()}
    rows['index-65534'] = {'id': 'index-65534', 'op': 'index', 'index': 65534}
    return rows


def _trace(result, role):
    rows = [x for x in result['trace'] if x['role'] == role]
    _require(len(rows) == 1, 'expected one ' + role)
    return rows[0]


def _distinction(name, req, baseline, mutant):
    _, _, _, _, role, field, op = FAULTS[name]
    if op == 'index':
        return equal(baseline, {'id': req['id'], 'status': 'ok', 'encoding': 'ffff'}) and equal(mutant, {'id': req['id'], 'status': 'error', 'error': 'overflow'})
    if op == 'transparent-overflow':
        positive = reference.expected(_rows()[POSITIVE[name]])
        expected = dict(positive, id=req['id'], index=req['index'],
                        context=positive['context'][:-4] + '0000')
        return (equal(baseline, {'id': req['id'], 'status': 'error', 'error': 'overflow'})
                and positive['context'].endswith('ffff') and equal(mutant, expected))
    if op == 'bypass':
        good = deepcopy(req); good['coins']['occurrence'] = good['occurrence']
        expected = reference.expected(good)
        return equal(baseline, {'id': req['id'], 'status': 'error', 'error': 'coins'}) and equal(mutant, expected)
    if op == 'shortcut':
        expected = deepcopy(baseline)
        for signature in expected['signatures']:
            signature['digest'] = baseline['txid']
        return bool(expected['signatures']) and equal(mutant, expected) and not equal(mutant, baseline)
    if mutant.get('status') != 'ok' or baseline.get('status') != 'ok':
        return False
    a, b = _trace(baseline, role), _trace(mutant, role)
    x, y = bytes.fromhex(a[field]), bytes.fromhex(b[field])
    if op == 'untag':
        aa = bytes.fromhex(_trace(baseline, 'auths')['input'])
        ab = bytes.fromhex(_trace(mutant, 'auths')['input'])
        # Both maps in this mixed witness have one-byte type and variant tags.
        def untagged(message, observed):
            return (bool(message) and len(message) % 34 == 0 and
                    observed == b''.join(message[i+2:i+34] for i in range(0, len(message), 34)))
        return untagged(x, y) and untagged(aa, ab)
    if op == 'nonempty':
        compact = reference.H('ZTxIdSSpendCHash', b'')
        noncompact = reference.H('ZTxIdSSpendNH_v6', b'')
        return x == b'' and y == compact + noncompact
    if op == 'empty': return bool(x) and y == b''
    if op == 'lastzero': return x[:-2] == y[:-2] and x[-2:] == b'\x01\x00' and y[-2:] == b'\x00\x00'
    if op == 'shorter':
        # One Spend proof, followed by the two full signature fields.
        return x[224:226] == b'\x01\x00' and x[290:292] == b'\x01\x00' and y == x[:224] + x[226:290] + x[292:]
    if op == 'orchard': return x == b'ZTxIdIrnActCH_v6' and y == b'ZTxIdOrcActCHash' and a['input'] == b['input']
    if op == 'anchor':
        auth = bytes.fromhex(_trace(baseline, 'saplingAuth')['input'])
        return y == x + auth[:32] and _trace(mutant, 'saplingAuth')['input'] == auth[32:].hex()
    if op == 'proofsize':
        prefix = reference.CS(_proof_length(req))
        return y == x[:32] + prefix + x[32:]
    if op == 'depositcount': return x[:12] == y[:12] and x[12] == 2 and y[12:] == x[13:]
    if op == 'selectedvalue': return x[:167] == y[:167] and x[167:175] != y[167:175] and y[167:175] == bytes(8) and x[175:] == y[175:]
    return False


def _validate_response(name, baseline, mutant):
    if name in ('le16-bound', 'context-bypass', 'no-input-shortcut', 'legacy-context-bound', 'pq-context-bound'):
        return
    _require(mutant.keys() == baseline.keys(), name + ': response fields changed')
    before, after = baseline['trace'], mutant['trace']
    if name == 'conditional-empty':
        before = list(before)
        position = next(i for i, t in enumerate(before) if t['role'] == 'spends')
        template = before[position]
        added = []
        for role, person in (('spendCompact', 'ZTxIdSSpendCHash'), ('spendNoncompact', 'ZTxIdSSpendNH_v6')):
            row = dict(template, role=role, person=person.encode().hex(), input='', digest=reference.H(person, b'').hex())
            added.append(row)
        before[position:position] = added
    _require(len(before) == len(after), name + ': trace cardinality changed')
    replacements = []
    target = FAULTS[name][4]
    for a, b in zip(before, after):
        _require(isinstance(b, dict) and b.keys() == a.keys(), name + ': trace fields changed')
        for k in ('role', 'job', 'occurrence', 'version', 'signingRequest'):
            _require(equal(a[k], b[k]), name + ': trace association changed')
        intended = (a['role'] == target or (name == 'anchor-effects' and a['role'] == 'saplingAuth')
                    or (name == 'map-tags' and a['role'] == 'auths'))
        if intended and name != 'ironwood-domain':
            _require(a['person'] == b['person'], name + ': unrelated personalization changed')
        if not intended:
            expected_input = bytes.fromhex(a['input'])
            for old, new in replacements:
                expected_input = expected_input.replace(old, new)
            _require(b['input'] == expected_input.hex() and a['person'] == b['person'], name + ': unrelated message changed: ' + a['role'])
        _require(hashlib.blake2b(bytes.fromhex(b['input']), digest_size=32, person=bytes.fromhex(b['person'])).hexdigest() == b['digest'], name + ': wrong primitive digest')
        if a['digest'] != b['digest']:
            replacements.append((bytes.fromhex(a['digest']), bytes.fromhex(b['digest'])))
    expected = deepcopy(baseline)
    expected['trace'] = after
    expected['txid'] = _trace(mutant, 'txid')['digest']
    expected['auth'] = _trace(mutant, 'auth')['digest']
    sigs = [x for x in after if x['role'] == 'signature']
    _require(len(sigs) == len(expected['signatures']), name + ': signature inventory changed')
    for sig, trace in zip(expected['signatures'], sigs):
        sig['digest'] = trace['digest']
        sig['context'] = trace['input'][262:]
    _require(equal(mutant, expected), name + ': unrelated response field changed')


def _proof_length(req):
    # The independent shielded parser reports the aggregate proof payload.
    import v7_shielded_reference as sh
    budget = req['budget']
    rr = {'bytes': req['source'], 'start': str(req['start']), 'limit': str(req['limit']),
          'budget': {k: str(budget) for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}}
    pools = sh.observe(rr)['pools']
    return len(reference.field(next(p for p in pools if int(p['type']) == 3)['proof']))


def _record_process(cmd, cwd, env, input_bytes=None):
    p = subprocess.run(cmd, cwd=cwd, env=env, input=input_bytes, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE, timeout=120)
    return {'code': p.returncode, 'stdout': p.stdout.decode(), 'stderr': p.stderr.decode()}


def _modules(closure, changes, roots):
    return [Closure.relative(m) for m in closure.affected(
        [Closure.name(p) for p in changes], roots) if m != Closure.name(PROBE)]


def _compile(root, closure, overlay, changes, roots):
    modules = _modules(closure, changes, roots)
    affected = closure.affected([Closure.name(p) for p in changes], roots)
    env, expected = closure.overlay(overlay, affected)
    for relative, text in changes.items():
        (overlay / relative).write_text(text)
    source_changes = {Closure.name(p): text for p, text in changes.items()}
    commands = []
    for relative in modules:
        closure.check(overlay, expected, source_changes)
        src = overlay / relative
        out = src.with_suffix('.olean')
        cmd = [str(closure.lean), '-R', str(overlay), '-o', str(out), str(src)]
        result = _record_process(cmd, root / 'lean', env)
        commands.append((relative, result))
        if result['code'] != 0:
            closure.check(overlay, expected, source_changes)
            break
        closure.produced(overlay, expected, Closure.name(relative))
    if commands[-1][1]['code'] == 0:
        closure.check(overlay, expected, source_changes)
    return commands, env, expected


def _baseline_probe(root, requests, closure):
    payload = b''.join(_json(r).replace(b'\n', b'') + b'\n' for r in requests)
    closure.check(closure.directory, closure.inventory)
    result = _record_process([str(root / 'lean/.lake/build/bin/v7_digest_probe')], root, closure.env, payload)
    _require(result['code'] == 0 and not result['stderr'], 'baseline probe failure')
    closure.check(closure.directory, closure.inventory)
    source = closure.directory / PROBE
    fresh = _record_process([str(closure.lean), '-R', str(closure.directory), '--run', str(source)],
                            root / 'lean', closure.env, payload)
    _require(fresh['code'] == 0 and not fresh['stderr'] and
             equal([loads(line) for line in fresh['stdout'].splitlines()],
                   [loads(line) for line in result['stdout'].splitlines()]),
             'built baseline differs from fresh module closure')
    closure.check(closure.directory, closure.inventory)
    return [loads(line) for line in result['stdout'].splitlines()], result, fresh


def _validate_process(observations, process):
    _require(isinstance(process, dict) and set(process) == {'code', 'stdout', 'stderr'} and
             type(process['code']) is int and process['code'] == 0 and
             isinstance(process['stdout'], str) and process['stderr'] == '' and
             equal([loads(line) for line in process['stdout'].splitlines()], observations),
             'process mismatch')


def _validate_baseline_processes(baseline, native, fresh):
    for process in (native, fresh):
        _validate_process(baseline, process)


def _commands(modules, probe, baseline=False):
    return {'compile': modules, 'compile_argv': ['<selected-lean>', '-R', '<overlay>', '-o', '<overlay>/<module>.olean', '<overlay>/<module>.lean'],
            'baseline_argv': ['lean/.lake/build/bin/v7_digest_probe'] if baseline else None,
            'fresh_baseline_argv': ['<selected-lean>', '-R', '<pristine>', '--run', '<pristine>/' + PROBE] if baseline else None,
            'probe_argv': ['<selected-lean>', '-R', '<overlay>', '--run', '<overlay>/' + PROBE] if probe else None,
            'stdin': 'requests.json as JSONL' if probe else None,
            'lean_cwd': 'lean', 'baseline_cwd': '.' if baseline else None,
            'generator': 'tools/v7_digest_cases.py', 'seed': cases.SEED,
            'reference': 'tools/v7_digest_reference.py',
            'zip_revision': 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'}


def _run_probe(root, overlay, env, requests, closure, artifacts, changes):
    probe = overlay / PROBE
    cmd = [str(closure.lean), '-R', str(overlay), '--run', str(probe)]
    payload = b''.join(_json(r).replace(b'\n', b'') + b'\n' for r in requests)
    source_changes = {Closure.name(p): text for p, text in changes.items()}
    closure.check(overlay, artifacts, source_changes)
    result = _record_process(cmd, root / 'lean', env, payload)
    closure.check(overlay, artifacts, source_changes)
    _require(result['code'] == 0 and not result['stderr'], 'mutant probe failed: ' + result['stderr'] + result['stdout'])
    return [loads(line) for line in result['stdout'].splitlines()], result


def _refinement_failure(text):
    errors = [line for line in text.splitlines() if 'error:' in line]
    return (len(errors) == 1 and 'TreeProofs.lean:' in errors[0] and
            'Tactic `rfl` failed' in errors[0] and 'ZTxIdIrnActCH_v6' in text and
            'case protocol.ironwood' in text and 'Meaning.effect' in text)


def _validate_observations(name, requests, expected, observed):
    _require(isinstance(observed, list) and len(observed) == 2
             and isinstance(observed[0], dict) and equal(observed[1], expected[1])
             and _distinction(name, requests[0], expected[0], observed[0]),
             name + ': distinction mismatch')
    _validate_response(name, expected[0], observed[0])


def _valid_logs(logs, modules, codes):
    return (isinstance(logs, list) and len(logs) == len(modules)
            and all(isinstance(row, dict) and set(row) == {'module', 'code', 'stdout', 'stderr'}
                    and row['module'] == module and type(row['code']) is int and row['code'] == code
                    and isinstance(row['stdout'], str) and isinstance(row['stderr'], str)
            for row, module, code in zip(logs, modules, codes)))


def _refinement(root, directory, temp, closure):
    old, new = 'domain "ZTxIdIrnActCH_v6"', 'domain "ZTxIdOrcActCHash"'
    spec = _mutate(_source(root, 'Spec.lean'), old, new)
    build = _mutate(_source(root, 'Build.lean'), old, new)
    outcomes = {}
    for coupled in (False, True):
        name = 'coupled-domain' if coupled else 'source-only-domain'
        dst = directory / name
        dst.mkdir()
        (dst / 'Spec.lean').write_text(spec)
        if coupled:
            (dst / 'Build.lean').write_text(build)
        overlay = temp / name
        changes = {D + 'Spec.lean': spec}
        if coupled:
            changes[D + 'Build.lean'] = build
        roots = ROOTS if coupled else [Closure.name(PROOF)]
        logs, env, artifacts = _compile(root, closure, overlay, changes, roots)
        if coupled:
            _require(len(logs) == len(_modules(closure, changes, roots)) and
                     all(log['code'] == 0 for _, log in logs),
                     name + ': refinement compilation failed: ' + str(logs))
            req = deepcopy(_rows()['pool-4-disabled'])
            positive = deepcopy(_rows()['pool-3-disabled'])
            requests = [req, positive]
            expected = [reference.expected(r) for r in requests]
            baseline, native, fresh = _baseline_probe(root, requests, closure)
            _require(equal(baseline, expected), 'coupled baseline differs from reference')
            (dst / 'baseline-process.json').write_bytes(_json(native))
            (dst / 'fresh-baseline-process.json').write_bytes(_json(fresh))
            observed, mutant_process = _run_probe(root, overlay, env, requests, closure, artifacts, changes)
            _validate_observations('ironwood-domain', requests, expected, observed)
            (dst / 'requests.json').write_bytes(_json(requests))
            (dst / 'baseline.json').write_bytes(_json(expected))
            (dst / 'results.json').write_bytes(_json(observed))
            (dst / 'mutant-process.json').write_bytes(_json(mutant_process))
            outcomes[name] = 'passing-refinement-reference-kill'
        else:
            _require(len(logs) == len(_modules(closure, changes, roots)) and
                     logs[-1][0] == PROOF and logs[-1][1]['code'] == 1 and
                     all(log['code'] == 0 for _, log in logs[:-1]), 'source-only refinement was not rejected')
            text = logs[-1][1]['stdout'] + logs[-1][1]['stderr']
            _require(_refinement_failure(text), 'wrong refinement failure: ' + text)
            outcomes[name] = 'expected-refinement-failure'
        closure.retain(overlay, dst / 'module-artifacts',
                       [Closure.name(p) for p, log in logs if log['code'] == 0], artifacts,
                       {Closure.name(p): text for p, text in changes.items()},
                       source_only=Closure.name(PROBE if coupled else PROOF))
        normalized = [{'module': path, 'code': log['code'], 'stdout': log['stdout'].replace(str(overlay), '<overlay>').replace(str(root), '<root>'), 'stderr': log['stderr'].replace(str(overlay), '<overlay>').replace(str(root), '<root>')} for path, log in logs]
        (dst / 'compile-results.json').write_bytes(_json(normalized))
        (dst / 'commands.json').write_bytes(_json(_commands([p for p, _ in logs], coupled, coupled)))
    return outcomes


def _verify_refinement(root, directory, closure, compiler, sysroot):
    old, new = 'domain "ZTxIdIrnActCH_v6"', 'domain "ZTxIdOrcActCHash"'
    result = {}
    for coupled in (False, True):
        name = 'coupled-domain' if coupled else 'source-only-domain'
        dst = directory / name
        expected_files = {'Spec.lean', 'compile-results.json', 'commands.json', 'module-artifacts'}
        if coupled:
            expected_files |= {'Build.lean', 'requests.json', 'baseline.json', 'results.json',
                               'baseline-process.json', 'fresh-baseline-process.json', 'mutant-process.json'}
        _require(dst.is_dir() and not dst.is_symlink() and {p.name for p in dst.iterdir()} == expected_files, name + ': artifact inventory mismatch')
        _require(all(p.is_file() and not p.is_symlink() for p in dst.iterdir() if p.name != 'module-artifacts'), name + ': invalid artifact')
        _require((dst / 'Spec.lean').read_text() == _mutate(_source(root, 'Spec.lean'), old, new), name + ': spec mismatch')
        read = lambda n: load(dst / n)
        logs = read('compile-results.json')
        changes = [D + 'Spec.lean'] + ([D + 'Build.lean'] if coupled else [])
        modules = _modules(closure, changes, ROOTS if coupled else [Closure.name(PROOF)])
        retained = modules if coupled else modules[:-1]
        source_changes = {Closure.name(D + 'Spec.lean'): _mutate(_source(root, 'Spec.lean'), old, new)}
        if coupled:
            source_changes[Closure.name(D + 'Build.lean')] = _mutate(_source(root, 'Build.lean'), old, new)
        closure.verify_retained(dst / 'module-artifacts', [Closure.name(p) for p in retained],
                                source_changes, compiler, sysroot, source_only=Closure.name(PROBE if coupled else PROOF))
        _require(equal(read('commands.json'), _commands(modules, coupled, coupled))
                 and _valid_logs(logs, modules, [0] * len(modules) if coupled else [0] * (len(modules) - 1) + [1])
                 and (coupled or modules[-1] == PROOF),
                 name + ': command or compilation evidence mismatch')
        if coupled:
            _require((dst / 'Build.lean').read_text() == _mutate(_source(root, 'Build.lean'), old, new), name + ': build mismatch')
            _require(all('error:' not in x['stdout'] + x['stderr'] for x in logs), name + ': refinement did not pass')
            requests = [deepcopy(_rows()['pool-4-disabled']), deepcopy(_rows()['pool-3-disabled'])]
            expected = [reference.expected(r) for r in requests]
            observed = read('results.json')
            _require(equal(read('requests.json'), requests) and equal(read('baseline.json'), expected), name + ': reference challenge mismatch')
            _validate_baseline_processes(expected, read('baseline-process.json'), read('fresh-baseline-process.json'))
            _validate_observations('ironwood-domain', requests, expected, observed)
            _validate_process(observed, read('mutant-process.json'))
            result[name] = 'passing-refinement-reference-kill'
        else:
            text = logs[-1]['stdout'] + logs[-1]['stderr']
            _require(_refinement_failure(text), name + ': wrong refinement failure')
            result[name] = 'expected-refinement-failure'
    return result


def run(root: Path, directory: Path) -> dict:
    root, directory = Path(root).resolve(), Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    rows = _rows()
    result = {}
    with tempfile.TemporaryDirectory(prefix='v7-digest-mutations-') as tmp:
        temp = Path(tmp).resolve()
        closure = Closure(root, ROOTS, temp / 'pristine')
        for name, (module, old, new, witness, _, _, _) in FAULTS.items():
            dst = directory / name; dst.mkdir()
            source = _fault_source(root, name, module, old, new)
            (dst / 'mutant.lean').write_text(source)
            req = deepcopy(rows[witness]); req['route'] = 'pure' if req['op'] != 'index' else req.get('route', 'pure')
            # Include an independent unaffected positive with every experiment.
            positive = deepcopy(rows[POSITIVE[name]])
            requests = [req, positive]
            expected = [reference.expected(x) for x in requests]
            baseline, native, fresh = _baseline_probe(root, requests, closure)
            _require(equal(baseline, expected), name + ': baseline disagrees with reference')
            overlay = temp / name
            changes = {D + module: source}
            roots = [Closure.name(PROBE)]
            logs, env, artifacts = _compile(root, closure, overlay, changes, roots)
            _require(len(logs) == len(_modules(closure, changes, roots)) and
                     all(x[1]['code'] == 0 for x in logs), name + ': compilation failed ' + str(logs))
            observed, mutant_process = _run_probe(root, overlay, env, requests, closure, artifacts, changes)
            _validate_observations(name, requests, expected, observed)
            closure.retain(overlay, dst / 'module-artifacts',
                           [Closure.name(p) for p, _ in logs], artifacts,
                           {Closure.name(D + module): source}, source_only=Closure.name(PROBE))
            (dst / 'requests.json').write_bytes(_json(requests))
            (dst / 'baseline.json').write_bytes(_json(baseline))
            (dst / 'baseline-process.json').write_bytes(_json(native))
            (dst / 'fresh-baseline-process.json').write_bytes(_json(fresh))
            (dst / 'results.json').write_bytes(_json(observed))
            (dst / 'mutant-process.json').write_bytes(_json(mutant_process))
            (dst / 'compile-results.json').write_bytes(_json([{'module': path, 'code': log['code'], 'stdout': log['stdout'].replace(str(overlay), '<overlay>').replace(str(root), '<root>'), 'stderr': log['stderr'].replace(str(overlay), '<overlay>').replace(str(root), '<root>')} for path, log in logs]))
            (dst / 'commands.json').write_bytes(_json(_commands([x[0] for x in logs], True, True)))
            result[name] = 'behavioral-kill'
        result.update(_refinement(root, directory, temp, closure))
        closure.retain(closure.directory, directory / 'module-artifacts', closure.order, closure.inventory)
    return result


def verify(root: Path, directory: Path, compiler=None, sysroot=None) -> dict:
    root, directory = Path(root), Path(directory)
    _require(directory.is_dir(), 'missing mutation directory')
    _require({p.name for p in directory.iterdir()} == set(FAULTS) | {'source-only-domain', 'coupled-domain', 'module-artifacts'}, 'mutation inventory mismatch')
    rows = _rows(); result = {}
    closure = Closure(root, ROOTS, None)
    compiler, sysroot = closure.verify_retained(directory / 'module-artifacts', closure.order,
                                                compiler=compiler, sysroot=sysroot)
    for name, (module, old, new, witness, _, _, _) in FAULTS.items():
        dst = directory / name
        _require(dst.is_dir() and not dst.is_symlink(), name + ': invalid directory')
        _require({p.name for p in dst.iterdir()} == {'mutant.lean', 'requests.json', 'baseline.json', 'results.json', 'compile-results.json', 'commands.json', 'module-artifacts', 'baseline-process.json', 'fresh-baseline-process.json', 'mutant-process.json'}, name + ': artifact inventory mismatch')
        for p in dst.iterdir():
            if p.name != 'module-artifacts':
                _require(p.is_file() and not p.is_symlink(), 'non-regular artifact')
        _require((dst / 'mutant.lean').read_text() == _fault_source(root, name, module, old, new), name + ': mutant source mismatch')
        read = lambda n: load(dst / n)
        req = deepcopy(rows[witness]); req['route'] = 'pure' if req['op'] != 'index' else req.get('route', 'pure')
        requests = [req, deepcopy(rows[POSITIVE[name]])]
        expected = [reference.expected(x) for x in requests]
        _require(equal(read('requests.json'), requests) and equal(read('baseline.json'), expected), name + ': witness mismatch')
        _validate_baseline_processes(expected, read('baseline-process.json'), read('fresh-baseline-process.json'))
        modules = _modules(closure, [D + module], [Closure.name(PROBE)])
        closure.verify_retained(dst / 'module-artifacts', [Closure.name(p) for p in modules],
                                {Closure.name(D + module): _fault_source(root, name, module, old, new)},
                                compiler, sysroot, source_only=Closure.name(PROBE))
        _require(equal(read('commands.json'), _commands(modules, True, True)), name + ': command mismatch')
        logs = read('compile-results.json')
        _require(_valid_logs(logs, modules, [0] * len(modules)) and all('error:' not in x['stdout'] + x['stderr'] for x in logs), name + ': compilation evidence mismatch')
        observed = read('results.json')
        _validate_observations(name, requests, expected, observed)
        _validate_process(observed, read('mutant-process.json'))
        # Independently validate every retained primitive, not just the changed row.
        for r in observed:
            if r.get('status') == 'ok' and 'trace' in r:
                for t in r['trace']:
                    _require(hashlib.blake2b(bytes.fromhex(t['input']), digest_size=32, person=bytes.fromhex(t['person'])).hexdigest() == t['digest'], name + ': invalid digest')
        result[name] = 'behavioral-kill'
    result.update(_verify_refinement(root, directory, closure, compiler, sysroot))
    return result
