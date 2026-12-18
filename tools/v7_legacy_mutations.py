"""Fresh, source-bound mutations of the resolved V7 legacy execution route.

Each overlay is built from the complete source-derived import closure.  It has
no access to the project build cache; all five Lean module artifacts for the
reverse closure are rebuilt and retained.  The native primitive provider is
shared with the compiled baseline, not replaced by a simulated verifier.
"""
from copy import deepcopy
from hashlib import file_digest
from pathlib import Path
import shutil
import subprocess
import tempfile

from mutation_module_closure import Closure
from v7_digest_json import encoded, equal, load, loads
import v7_legacy_reference as reference

PROBE = 'Zcash/Runtime/V7LegacyProbe.lean'
DRIVER = 'Zcash/Runtime/V7LegacyDriver.lean'
OUTCOMES = 'Tests/V7LegacyOutcomes.lean'
OUTCOME_BIN = 'lean/.lake/build/bin/v7_legacy_outcomes'
VM = 'Zcash/Pools/Transparent/Script/VM/'
AUTH = 'Zcash/Experimental/NU8/Authorization/'
COINS = 'Zcash/Experimental/NU8/Coins/'
SIGNING_PROOF = VM + 'SigningProofs.lean'

# Each mutation has an acceptance- or externally observable execution witness
# and an independently checked success that does not exercise the defect.
_EXPERIMENTS = (
    {'fault': 'mode-selection', 'kind': 'behavioral-kill',
     'witness': 'legacy-invalid-key-not', 'preserved': 'legacy-checksig',
     'edits': [(AUTH + 'Legacy.lean', 'requireAll := true', 'requireAll := false')]},
    {'fault': 'skipped-operand', 'kind': 'behavioral-kill',
     'witness': 'legacy-untried-operand', 'preserved': 'legacy-checksig',
     'edits': [(VM + 'SigningExec.lean',
                'if ctx.requireAll = true ∧ ¬ OperandPolicy l then .done (.error .hashType)',
                'if False then .done (.error .hashType)')]},
    {'fault': 'coupled-operand', 'kind': 'coupled-reference-regression',
     'witness': 'legacy-untried-operand', 'preserved': 'legacy-checksig', 'proof': True,
     'edits': [(VM + 'SigningSpec.lean', '∀ s ∈ l.signatures, s.size = 0',
                '∀ s ∈ l.signatures.take 1, s.size = 0'),
               (SIGNING_PROOF,
                '''      c.operand = trial.der.push trial.tag ∧ trial.tag = 1 := by
  cases run with
  | bad => simp at member
  | policy => simp at member
  | failed layout policy search | done layout policy search =>
    have valid := policy.resolve_left (by simp [required])
    obtain ⟨c, eq, belongs, der, key, suffix⟩ := search_verify_origin search member
    have nonempty : c.operand.size ≠ 0 := by
      unfold StrictDER at der
      omega
    have tag := (valid c.operand belongs).resolve_left nonempty
    refine ⟨c, eq, der, key, suffix, ?_⟩
    simpa [eq, makeTrial] using tag''',
                '''      c.operand = trial.der.push trial.tag := by
  cases run with
  | bad => simp at member
  | policy => simp at member
  | failed layout policy search | done layout policy search =>
    obtain ⟨c, eq, belongs, der, key, suffix⟩ := search_verify_origin search member
    exact ⟨c, eq, der, key, suffix⟩''')]},
    {'fault': 'context-epoch', 'kind': 'behavioral-kill',
     'witness': 'legacy-foreign-branch', 'preserved': 'legacy-checksig',
     'edits': [(AUTH + 'Scope.lean',
                'if q.parameters.epoch = Zcash.Network.NU8.branchId.toNat ∧ Registered then',
                'if Registered then')]},
    {'fault': 'lost-p2sh-phase', 'kind': 'behavioral-kill',
     'witness': 'legacy-p2sh-false', 'preserved': 'legacy-checksig',
     'edits': [(VM + 'Exec.lean', 'if Script.IsP2SH lock then', 'if false then')]},
    {'fault': 'result-insensitive', 'kind': 'behavioral-kill',
     'witness': 'legacy-wrong-signature', 'preserved': 'legacy-checksig',
     'edits': [(VM + 'SigningExec.lean', 'finish site l.ops l.tail l.multi b',
                'finish site l.ops l.tail l.multi true')]},
    {'fault': 'swapped-resolved-coins', 'kind': 'behavioral-kill',
     'witness': 'legacy-two-distinct-signed', 'preserved': 'legacy-checksig',
     'edits': [(AUTH + 'Legacy.lean', 'let coins := (Coins.signingCoins r).legacy',
                'let coins := (Coins.signingCoins r).legacy.reverse')]},
    {'fault': 'cached-common-message', 'kind': 'behavioral-kill',
     'witness': 'legacy-two-signed-inputs', 'preserved': 'legacy-checksig',
     'edits': [(AUTH + 'Legacy.lean', 'let messages := s.result.signatures',
                'let messages := match s.result.signatures with\n'
                '        | [] => []\n'
                '        | first :: _ => List.replicate s.result.signatures.length first')]},
    {'fault': 'pq-aggregate-omission', 'kind': 'behavioral-kill',
     'witness': 'legacy-mixed-pq', 'preserved': 'legacy-checksig',
     'edits': [(COINS + 'SigningExec.lean',
                'Staged.pureRoot Zcash.Primitives.Blake2b256.hash scope plan.pqSpent',
                'Staged.pureRoot Zcash.Primitives.Blake2b256.hash scope (Build.sign ⟨0, [], []⟩ []).pqSpent')]},
    {'fault': 'missing-input-replay', 'kind': 'behavioral-kill',
     'witness': 'legacy-late-failure', 'preserved': 'legacy-absent-locktime',
     'edits': [(AUTH + 'Legacy.lean',
                'def jobs (out : Coins.Proposal) : List Job := (groups out).flatten',
                'def jobs (out : Coins.Proposal) : List Job := (groups out).flatten.dropLast')]},
    {'fault': 'unconditional-coverage', 'kind': 'behavioral-kill',
     'witness': 'legacy-wrong-signature', 'preserved': 'legacy-checksig',
     'edits': [(AUTH + 'LegacyExec.lean', 'match scan (jobs out) t.records with',
                'match (Except.ok () : Except Error Unit) with'),
               (DRIVER, 'if attempt.reported.isSome then return refuse "driver"', '')]},
    {'fault': 'replay-as-script', 'kind': 'behavioral-kill',
     'witness': 'legacy-wrong-signature', 'preserved': 'legacy-checksig',
     'edits': [(DRIVER, '''  | .error (.mismatch e) =>
    return Json.mkObj (common ++ [("error", .str "replay"),
      ("reason", .str ((reprStr e).splitOn "." |>.getLast?.getD ""))])''',
                '''  | .error (.mismatch _) =>
    return Json.mkObj (common ++ [("error", .str "script"), ("attempts", .arr attempt.observations)])''')]},
)


def inventory():
    return [{key: spec[key] for key in ('fault', 'kind', 'witness', 'preserved')}
            for spec in _EXPERIMENTS]


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _hash(path):
    with Path(path).open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def _write(path, value):
    path.write_bytes(encoded(value))


def _process(argv, cwd, env, payload=None):
    p = subprocess.run(argv, cwd=cwd, env=env, input=payload,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
    return {'code': p.returncode, 'stdout': p.stdout.decode(), 'stderr': p.stderr.decode()}


def _normalize(result, root, overlay, native):
    return {k: (v.replace(str(overlay), '<overlay>').replace(str(root), '<root>')
                .replace(str(native), '<native>') if isinstance(v, str) else v)
            for k, v in result.items()}


def _decode(result, label):
    _require(isinstance(result, dict) and set(result) == {'code', 'stdout', 'stderr'} and
             type(result['code']) is int and isinstance(result['stdout'], str) and
             isinstance(result['stderr'], str), label + ': malformed process record')
    _require(result['code'] == 0 and result['stderr'] == '', label + ': execution failed')
    return [loads(line) for line in result['stdout'].splitlines()]


def _index(rows):
    result = {}
    for ident, family, request in rows:
        _require(isinstance(ident, str) and isinstance(family, str) and
                 isinstance(request, dict) and request.get('id') == ident and ident not in result,
                 'invalid or duplicate mutation request')
        result[ident] = request
    return result


def _sources(root, spec):
    changes = {}
    for relative, old, new in spec['edits']:
        text = changes.get(relative)
        if text is None:
            text = (root / 'lean' / relative).read_text()
        _require(old != new and text.count(old) == 1,
                 spec['fault'] + ': absent or non-unique source anchor in ' + relative)
        changes[relative] = text.replace(old, new, 1)
    return changes


def _roots(spec):
    return [Closure.name(PROBE), Closure.name(SIGNING_PROOF if spec.get('proof') else OUTCOMES)]


def _entry(spec):
    if spec['fault'] == 'replay-as-script':
        return OUTCOMES, OUTCOME_BIN
    return PROBE, 'lean/.lake/build/bin/v7_legacy_probe'


def _group(spec):
    return 'refinement' if spec.get('proof') else 'runtime'


def _affected(spec, closure, changes):
    return closure.affected([Closure.name(p) for p in changes], _roots(spec))


def _modules(spec, closure, changes):
    return [Closure.relative(m) for m in _affected(spec, closure, changes)]


def _commands(spec, closure, changes):
    source, binary = _entry(spec)
    return {'compile': _modules(spec, closure, changes),
            'compile_argv': ['<selected-lean>', '-R', '<overlay>', '-o',
                             '<overlay>/<module>.olean', '<overlay>/<module>.lean'],
            'mutant_argv': ['<selected-lean>', '-R', '<overlay>', '--run',
                            '<overlay>/' + source, '<native>'],
            'fresh_baseline_argv': ['<selected-lean>', '-R', '<pristine>', '--run',
                                    '<pristine>/' + source, '<native>'],
            'baseline_argv': ['<root>/' + binary, '<native>'],
            'cwd': 'lean', 'stdin': 'requests.json as JSONL',
            'reference': 'tools/v7_legacy_reference.py'}


def _logs(spec, rows, modules):
    _require(isinstance(rows, list) and len(rows) == len(modules),
             spec['fault'] + ': incomplete compilation')
    for row, module in zip(rows, modules, strict=True):
        _require(isinstance(row, dict) and set(row) == {'module', 'code', 'stdout', 'stderr'} and
                 row['module'] == module and type(row['code']) is int and row['code'] == 0 and
                 isinstance(row['stdout'], str) and isinstance(row['stderr'], str) and
                 'error:' not in row['stdout'] + row['stderr'],
                 spec['fault'] + ': failed or substituted compilation: ' + module)


def _requests(spec, rows):
    return [deepcopy(rows[spec['witness']]), deepcopy(rows[spec['preserved']])]


def _payload(requests):
    return b''.join(encoded(q) for q in requests)


def _proposal(request):
    q = deepcopy(request)
    for tx in q['transactions']:
        tx['selection'] = None
    proposal = reference.coins.expected(q)
    _require(proposal.get('scope') == 'conditional-coins', 'mutation witness has no coin proposal')
    return q, proposal


def _replay(q, proposal, alter=None):
    """Independently execute the original bytes with a named context alteration."""
    coverage = []
    for tx, row in zip(q['transactions'], proposal['rows'], strict=True):
        if row['version'] != '7':
            continue
        _, _, _, _, _, tr = reference.coins._frame(q, tx)
        if tr is None:
            continue
        signatures = {s['index']: s['digest'] for s in row['signing']['signatures']
                      if s['kind'] == 'legacy'}
        coins = [c for c in row['spent'] if c['kind'] == 'legacy']
        for index, (source, coin) in enumerate(zip(tr['inputs'], coins, strict=True)):
            record = {'occurrence': int(tx['ordinal']), 'index': index,
                      'unlock': source['auth']['scriptSig'][2], 'lock': coin['script'],
                      'lockTime': 0 if tr['lockTime'] is None else int(tr['lockTime'][0]),
                      'sequence': int(source['sequence'][0]), 'message': signatures[index]}
            case = dict(record, inputIndex=index, outputCount=len(tr['outputs']))
            if alter is None:
                execution = reference.execute(case)
            else:
                execution = alter(case, index, coins)
            record.update(execution.get('record', {}))
            record.update(events=execution['events'], outcome=execution['status'])
            coverage.append(record)
            if execution['status'] != 'ok':
                return {'id': q['id'], 'parent': deepcopy(proposal['parent']),
                        'error': 'script', 'attempts': coverage}
    return {'id': q['id'], 'parent': deepcopy(proposal['parent']), 'scope': 'conditional-legacy',
            'proposal': proposal, 'coverage': coverage}


def _allow_forbidden(case, _index, _coins):
    # The fixture's forbidden operand is in an executed push, not in an
    # instruction body. Replaying a suffix-corrected copy independently models
    # search after the preflight; restore the actual operand in its events.
    unlock = bytearray.fromhex(case['unlock'])
    changed = []
    for pc, _ordinal, _op, data in reference.instructions(bytes(unlock)):
        if data and reference.valid_der(data) and data[-1] == 2:
            end = pc + 1 + len(data)
            _require(unlock[end - 1] == 2, 'unexpected operand push encoding')
            changed.append((data.hex(), (data[:-1] + b'\x01').hex()))
            unlock[end - 1] = 1
    _require(len(changed) == 1, 'expected exactly one forbidden operand')
    execution = reference.execute({**case, 'unlock': unlock.hex()})
    for event in execution['events']:
        if event.get('operand') == changed[0][1]:
            event['operand'] = changed[0][0]
            if event['kind'] == 'verify':
                event['tag'] = 2
    return execution


def _without_pq_spent(proposal):
    """Independently recompute the mutated BLAKE commitments and signatures."""
    proposal = deepcopy(proposal)
    digest = reference.coins.digest
    for row in proposal['rows']:
        signing = row['signing']
        if signing is None:
            continue
        trace = signing['trace']
        pq, = [entry for entry in trace if entry['role'] == 'pqSpent']
        old = bytes.fromhex(pq['digest'])
        empty = digest.H('ZTxPqSpentOutHsh', b'')
        pq['input'], pq['digest'] = '', empty.hex()
        sigtrace = [entry for entry in trace if entry['role'] == 'signature']
        _require(len(sigtrace) == len(signing['signatures']), 'signature trace cardinality')
        for signature, entry in zip(signing['signatures'], sigtrace, strict=True):
            raw = bytes.fromhex(entry['input'])
            _require(raw[97:129] == old, 'unexpected spent-vector commitment position')
            raw = raw[:97] + empty + raw[129:]
            result = digest.H(bytes.fromhex(entry['person']), raw).hex()
            entry['input'], entry['digest'] = raw.hex(), result
            signature['digest'] = result
    return proposal


def _other_distinction(spec, request, before):
    name = spec['fault']
    q, proposal = _proposal(request)
    if name == 'pq-aggregate-omission':
        _require(before.get('scope') == 'conditional-legacy', name + ': baseline')
        mutated = _without_pq_spent(proposal)
        _require(not equal(mutated, proposal), name + ': witness has no PQ commitment')
        return _replay(q, mutated)
    if name == 'missing-input-replay':
        _require(before.get('error') == 'script' and len(before['attempts']) == 2 and
                 before['attempts'][0]['outcome'] == 'ok' and
                 before['attempts'][1]['outcome'] != 'ok',
                 name + ': missing late failure witness')
        return {'id': q['id'], 'parent': deepcopy(proposal['parent']),
                'scope': 'conditional-legacy', 'proposal': proposal,
                'coverage': deepcopy(before['attempts'][:-1])}
    if name == 'unconditional-coverage':
        _require(before.get('error') == 'script' and before['attempts'][-1]['outcome'] != 'ok',
                 name + ': no execution failure')
        return {'id': q['id'], 'parent': deepcopy(proposal['parent']),
                'scope': 'conditional-legacy', 'proposal': proposal,
                'coverage': deepcopy(before['attempts'])}
    if name == 'swapped-resolved-coins':
        _require(before.get('scope') == 'conditional-legacy' and len(before['coverage']) == 2 and
                 before['coverage'][0]['lock'] != before['coverage'][1]['lock'],
                 name + ': indistinguishable coin scripts')
        def swap(case, index, coins):
            lock = coins[len(coins) - 1 - index]['script']
            result = reference.execute({**case, 'lock': lock})
            result['record'] = {'lock': lock}
            return result
        return _replay(q, proposal, swap)
    if name == 'cached-common-message':
        _require(before.get('scope') == 'conditional-legacy' and len(before['coverage']) == 2 and
                 before['coverage'][0]['message'] != before['coverage'][1]['message'],
                 name + ': indistinguishable input messages')
        first = before['coverage'][0]['message']
        def cache(case, _index, _coins):
            result = reference.execute({**case, 'message': first})
            result['record'] = {'message': first}
            return result
        return _replay(q, proposal, cache)
    raise ValueError('unknown mutation: ' + name)


def _distinction(spec, request, before, after):
    name = spec['fault']
    _require(isinstance(after, dict) and after.get('id') == request['id'] and
             not equal(before, after), name + ': no semantic separation')
    if name == 'context-epoch':
        _require(before.get('error') == 'epoch', name + ': missing epoch witness')
        q, proposal = _proposal(request)
        wanted = _replay(q, proposal)
    elif name in ('mode-selection', 'skipped-operand', 'coupled-operand'):
        _require(before.get('error') == 'script' and
                 before['attempts'][-1]['outcome'] == 'hashType',
                 name + ': missing forbidden operand')
        q, proposal = _proposal(request)
        wanted = _replay(q, proposal, _allow_forbidden)
        _require(wanted.get('scope') == 'conditional-legacy',
                 name + ': operand witness must distinguish acceptance')
    elif name == 'lost-p2sh-phase':
        _require(before.get('error') == 'script' and
                 before['attempts'][-1]['outcome'] == 'falseTop', name + ': P2SH baseline')
        q, proposal = _proposal(request)
        records = deepcopy(before['attempts'])
        record = records[-1]
        _require(any(e['phase'] == 'redeem' for e in record['events']),
                 name + ': no redeem execution')
        record['events'] = [e for e in record['events'] if e['phase'] != 'redeem']
        record['outcome'] = 'ok'
        wanted = {'id': q['id'], 'parent': deepcopy(proposal['parent']),
                  'scope': 'conditional-legacy', 'proposal': proposal, 'coverage': records}
    elif name == 'result-insensitive':
        _require(before.get('error') == 'script' and
                 before['attempts'][-1]['outcome'] == 'falseTop' and
                 any(e['kind'] == 'verify' and e['result'] is False
                     for e in before['attempts'][-1]['events']),
                 name + ': missing false primitive trial')
        q, proposal = _proposal(request)
        records = deepcopy(before['attempts'])
        records[-1]['outcome'] = 'ok'
        wanted = {'id': q['id'], 'parent': deepcopy(proposal['parent']),
                  'scope': 'conditional-legacy', 'proposal': proposal, 'coverage': records}
    else:
        wanted = _other_distinction(spec, request, before)
    if name in ('pq-aggregate-omission', 'swapped-resolved-coins', 'cached-common-message'):
        _require(before.get('scope') == 'conditional-legacy' and wanted.get('error') == 'script',
                 name + ': diagnostic change is not a lost authorization')
    else:
        _require('error' in before and wanted.get('scope') == 'conditional-legacy',
                 name + ': diagnostic change is not forbidden acceptance')
    _require(equal(after, wanted), name + ': unexpected mutant execution or transcript')


# Expected classifications are fixed independently of the Lean checker.
# Keep the entire unmodified native observation alongside every damaged run.
CLASSIFICATIONS = {
    'legacy-wrong-signature': {
        'missing': 'missing', 'foreign': 'foreign', 'reordered': 'foreign', 'surplus': 'surplus',
        'extra-record': 'association', 'wrong-scope': 'association',
        'wrong-reason': 'driver', 'wrong-position': 'driver', 'driver-success': 'driver'},
    'legacy-checksig': {'driver-failure': 'driver'},
    'legacy-hash-op': {'width': 'width'},
    'legacy-prefix-middle': {'earlier-mismatch': 'missing', 'early-success': 'association',
                             'wrong-order': 'association'},
    'legacy-equal-zero': {'omitted': 'association', 'reordered': 'association', 'duplicate': 'association'},
}


def classifications(original):
    ident = original['id']
    common = {'id': ident, 'parent': original['parent']}
    return {'original': original, 'controls': {
        label: (dict(common, error=kind) if kind in ('association', 'driver')
                else dict(common, error='replay', reason=kind))
        for label, kind in CLASSIFICATIONS[ident].items()}}


def _validate(spec, requests, baseline, baseproc, freshproc, mutant, mutproc):
    name = spec['fault']
    expected = [reference.expected(q) for q in requests]
    if name == 'replay-as-script':
        expected = [classifications(row) for row in expected]
    _require(equal(baseline, expected), name + ': baseline differs from independent reference')
    _require(equal(_decode(baseproc, name + ' baseline'), baseline) and
             equal(_decode(freshproc, name + ' fresh baseline'), baseline),
             name + ': stale executable or substituted baseline')
    _require(equal(_decode(mutproc, name + ' mutant'), mutant) and len(mutant) == 2,
             name + ': mutant execution mismatch')
    if name == 'replay-as-script':
        wanted = deepcopy(expected)
        refusal = expected[0]['original']
        _require(refusal['error'] == 'script' and refusal['attempts'][-1]['outcome'] == 'falseTop'
                 and expected[1]['original']['scope'] == 'conditional-legacy', 'missing distinguishing outcomes')
        for label, row in expected[0]['controls'].items():
            if row['error'] == 'replay':
                wanted[0]['controls'][label] = refusal
        _require(not equal(wanted, expected) and equal(mutant, wanted),
                 'expected only replay mismatches to become Script refusals')
        return
    _require(equal(mutant[1], expected[1]) and expected[1].get('scope') == 'conditional-legacy',
             name + ': preserved positive changed')
    _distinction(spec, requests[0], expected[0], mutant[0])


def _challenge(spec, requests, baseline, baseproc, freshproc, mutant, mutproc):
    # Challenge the very same complete-response validator, not a second ID-only
    # comparator.  Rewrite the process output too, so response/process equality
    # alone cannot detect omission or duplication.
    # Dropping the last job preserves only a zero-input positive. Challenge
    # its original late-failure prefix rather than skipping these controls.
    originals = [row['original'] for row in baseline] if spec['fault'] == 'replay-as-script' else baseline
    selected = 1 if not originals[0].get('coverage') and originals[1].get('coverage') else 0
    field = 'coverage' if 'coverage' in originals[selected] else 'attempts'
    _require(originals[selected].get(field), spec['fault'] + ': no record to challenge')
    controls = []
    for label in ('omitted-input', 'duplicate-input', 'stale-executable'):
        forged = deepcopy(baseline)
        if spec['fault'] == 'replay-as-script':
            records = forged[0]['original']['attempts']
        else:
            records = forged[selected][field]
        if label == 'omitted-input':
            records.pop()
        elif label == 'duplicate-input':
            records.append(deepcopy(records[-1]))
        else:
            records[-1]['message'] = '00' * 32
        fake = dict(baseproc, stdout=_payload(forged).decode())
        if label == 'stale-executable':
            challenge_baseline, challenge_base = baseline, baseproc
            fresh = dict(freshproc, stdout=fake['stdout'])
        else:
            challenge_baseline, challenge_base = forged, fake
            fresh = dict(freshproc, stdout=fake['stdout'])
        try:
            _validate(spec, requests, challenge_baseline, challenge_base, fresh, mutant, mutproc)
        except ValueError:
            controls.append(label)
        else:
            raise ValueError(spec['fault'] + ': accepted ' + label + ' control')
    return controls


def run(root, output, rows, native):
    root, output, native = Path(root).resolve(), Path(output), Path(native).resolve(strict=True)
    _require(native.is_file(), 'missing native primitive executable')
    requests = _index(rows)
    output.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix='v7-legacy-mutants-') as tmp:
        temp = Path(tmp).resolve()
        closures = {}
        for group in ('runtime', 'refinement'):
            parent = temp / group
            parent.mkdir()
            spec = next(s for s in _EXPERIMENTS if _group(s) == group)
            closures[group] = Closure(root, _roots(spec), parent / 'pristine')
        executable = root / 'lean/.lake/build/bin/v7_legacy_probe'
        _write(output / 'executables.json', {'probe': _hash(executable), 'native': _hash(native),
                                             'outcomes': _hash(root / OUTCOME_BIN)})
        for spec in _EXPERIMENTS:
            source, binary = _entry(spec)
            name = spec['fault']
            closure = closures[_group(spec)]
            changes = _sources(root, spec)
            dst = output / name
            dst.mkdir()
            for relative, text in changes.items():
                path = dst / 'sources' / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            _write(dst / 'commands.json', _commands(spec, closure, changes))
            overlay = temp / _group(spec) / name
            affected = _affected(spec, closure, changes)
            env, expected = closure.overlay(overlay, affected)
            env['LEAN_NUM_THREADS'] = '3'
            source_changes = {Closure.name(p): text for p, text in changes.items()}
            for relative, text in changes.items():
                (overlay / relative).write_text(text)
            logs = []
            for relative in _modules(spec, closure, changes):
                closure.check(overlay, expected, source_changes)
                path = overlay / relative
                p = _process([str(closure.lean), '-R', str(overlay), '-o',
                              str(path.with_suffix('.olean')), str(path)], root / 'lean', env)
                logs.append({'module': relative, **_normalize(p, root, overlay, native)})
                if p['code'] != 0:
                    break
                closure.produced(overlay, expected, Closure.name(relative))
            _write(dst / 'compile-results.json', logs)
            _logs(spec, logs, _modules(spec, closure, changes))
            closure.check(overlay, expected, source_changes)
            chosen = _requests(spec, requests)
            payload = _payload(chosen)
            closure.check(closure.directory, closure.inventory)
            baseproc = _process([str(root / binary), str(native)], root / 'lean', closure.env, payload)
            freshproc = _process([str(closure.lean), '-R', str(closure.directory), '--run',
                                  str(closure.directory / source), str(native)], root / 'lean', closure.env, payload)
            closure.check(closure.directory, closure.inventory)
            mutproc = _process([str(closure.lean), '-R', str(overlay), '--run',
                                str(overlay / source), str(native)], root / 'lean', env, payload)
            closure.check(overlay, expected, source_changes)
            baseline = _decode(baseproc, name + ' baseline')
            mutant = _decode(mutproc, name + ' mutant')
            _validate(spec, chosen, baseline, baseproc, freshproc, mutant, mutproc)
            controls = _challenge(spec, chosen, baseline, baseproc, freshproc, mutant, mutproc)
            for filename, value in (('controls.json', controls), ('requests.json', chosen), ('baseline.json', baseline),
                                    ('baseline-process.json', baseproc), ('fresh-baseline-process.json', freshproc),
                                    ('results.json', mutant), ('mutant-process.json', mutproc)):
                _write(dst / filename, value)
            closure.retain(overlay, dst / 'module-artifacts',
                           [Closure.name(p) for p in _modules(spec, closure, changes)], expected,
                           source_changes)
            shutil.rmtree(overlay)
        artifacts = output / 'module-artifacts'
        artifacts.mkdir()
        for group, closure in closures.items():
            closure.retain(closure.directory, artifacts / group, closure.order, closure.inventory)
    return verify(root, output, rows, native)


def verify(root, output, rows, native):
    root, output, native = Path(root).resolve(), Path(output), Path(native).resolve(strict=True)
    _require(output.is_dir() and {p.name for p in output.iterdir()} ==
             {s['fault'] for s in _EXPERIMENTS} | {'module-artifacts', 'executables.json'},
             'mutation inventory missing or substituted')
    _require(equal(load(output / 'executables.json'),
                   {'probe': _hash(root / 'lean/.lake/build/bin/v7_legacy_probe'), 'native': _hash(native),
                    'outcomes': _hash(root / OUTCOME_BIN)}),
             'stale or substituted executable')
    selected = _index(rows)
    artifacts = output / 'module-artifacts'
    _require(artifacts.is_dir() and {p.name for p in artifacts.iterdir()} == {'runtime', 'refinement'},
             'pristine closure inventory')
    closures = {}
    compiler = sysroot = None
    for group in ('runtime', 'refinement'):
        spec = next(s for s in _EXPERIMENTS if _group(s) == group)
        closure = Closure(root, _roots(spec), None)
        compiler, sysroot = closure.verify_retained(artifacts / group, closure.order,
                                                    compiler=compiler, sysroot=sysroot)
        closures[group] = closure
    result = []
    for spec in _EXPERIMENTS:
        name = spec['fault']
        closure = closures[_group(spec)]
        dst = output / name
        changes = _sources(root, spec)
        _require(dst.is_dir() and {p.name for p in dst.iterdir()} ==
                 {'sources', 'commands.json', 'compile-results.json', 'controls.json', 'requests.json', 'baseline.json',
                  'baseline-process.json', 'fresh-baseline-process.json', 'results.json',
                  'mutant-process.json', 'module-artifacts'}, name + ': evidence inventory')
        sources = dst / 'sources'
        files = {Path(p) for p in changes}
        dirs = {parent for path in files for parent in path.parents if parent != Path('.')}
        members = list(sources.rglob('*'))
        _require(not sources.is_symlink() and sources.is_dir() and
                 {p.relative_to(sources) for p in members if p.is_file() and not p.is_symlink()} == files and
                 {p.relative_to(sources) for p in members if p.is_dir() and not p.is_symlink()} == dirs and
                 all(not p.is_symlink() and (p.is_dir() or p.is_file()) for p in members),
                 name + ': source inventory')
        for relative, text in changes.items():
            path = sources / relative
            _require(path.stat().st_nlink == 1 and path.read_text() == text, name + ': substituted source')
        _require(equal(load(dst / 'commands.json'), _commands(spec, closure, changes)), name + ': commands')
        modules = _modules(spec, closure, changes)
        _logs(spec, load(dst / 'compile-results.json'), modules)
        closure.verify_retained(dst / 'module-artifacts', [Closure.name(p) for p in modules],
                                {Closure.name(p): text for p, text in changes.items()}, compiler, sysroot)
        chosen = load(dst / 'requests.json')
        _require(equal(chosen, _requests(spec, selected)), name + ': substituted requests')
        baseline = load(dst / 'baseline.json')
        baseproc = load(dst / 'baseline-process.json')
        freshproc = load(dst / 'fresh-baseline-process.json')
        mutant = load(dst / 'results.json')
        mutproc = load(dst / 'mutant-process.json')
        _validate(spec, chosen, baseline, baseproc, freshproc, mutant, mutproc)
        _require(equal(load(dst / 'controls.json'),
                       _challenge(spec, chosen, baseline, baseproc, freshproc, mutant, mutproc)),
                 name + ': evidence controls differ')
        result.append({'id': name, 'family': 'legacy-mutation', 'outcome': spec['kind']})
    return result
