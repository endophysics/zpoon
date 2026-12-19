"""Source-bound PQ mutation experiments, with fresh Lean module closures.

A rejected build is never a behavioral kill.  Each experiment must compile and
must separate a named witness while preserving a named positive control.
"""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from mutation_module_closure import Closure
from v7_digest_json import equal

PROBE = 'Zcash/Runtime/V7PQProbe.lean'
SEPARATION = 'Tests/V7PQSeparation.lean'
LOCK = 'crates/bonsai-native/Cargo.lock'

VM = 'Zcash/Experimental/NU8/Authorization/PQ/VM.lean'
SOURCE = 'Zcash/Experimental/NU8/Authorization/PQ/Source.lean'
COVERAGE = 'Zcash/Experimental/NU8/Authorization/PQ/Coverage.lean'
DRIVER = 'Zcash/Runtime/V7PQDriver.lean'
SPEC = 'Zcash/Experimental/NU8/Authorization/PQ/Spec.lean'
PROOFS = 'Zcash/Experimental/NU8/Authorization/PQ/Proofs.lean'
PROOF_AUDIT = '''module
import all Zcash.Experimental.NU8.Authorization.PQ.Proofs

#print Zcash.Experimental.NU8.Authorization.PQ.context
#print Zcash.Experimental.NU8.Authorization.PQ.verified
#print Zcash.Experimental.NU8.Authorization.PQ.check_iff
#print axioms Zcash.Experimental.NU8.Authorization.PQ.verified
#print axioms Zcash.Experimental.NU8.Authorization.PQ.check_iff
'''
LEAN_WITNESS = ['budget: 0 1 20', 'dead: 1', 'commitment: commitment-error',
                'empty: ok', 'budget-check: budget', 'false: call/verify-error',
                'strict: conditional', 'ifdup: element-size', 'clean: false-top']
LEAN_MUTANTS = {
    'omitted-commitment': (2, 'commitment: opened'),
    'empty-invokes-bonsai': (3, 'empty: call/ok'),
    'invalid-continues-false': (5, 'false: call/ok'),
    'check-budget-bypass': (4, 'budget-check: call/verify-error'),
    'dead-opcode-cost-omission': (1, 'dead: 0'),
    'permissive-conditional': (6, 'strict: ok'),
    'unchecked-ifdup': (7, 'ifdup: ok'),
    'top-only-final': (8, 'clean: ok'),
}


def _records(row):
    return row.get('coverage', row.get('attempts', []))


def _verify_events(row):
    return [event for record in _records(row) for event in record['events']
            if event['operation'] == 'verify']


def _commitment(before, after):
    old, new = _records(before), _records(after)
    if before.get('error') != 'script' or after.get('scope') != 'conditional-pq' or len(old) != 1 or len(new) != 1:
        return False
    wanted = deepcopy(old[0])
    if wanted['body'] is not None or wanted['outcome'] != 'rejected':
        return False
    wanted.update(body='51', outcome='ok', failure=None)
    return new[0] == wanted


def _empty_call(before, after):
    old, new = _verify_events(before), _verify_events(after)
    if not (before.get('scope') == after.get('scope') == 'conditional-pq' and
            not old and len(new) == 1 and new[0]['signature'] == '' and
            new[0]['accepted'] is False):
        return False
    wanted = deepcopy(after)
    wanted['coverage'][-1]['events'] = []
    wanted['coverage'][-1]['dynamic'] = 0
    return wanted == before


def _false_continuation(before, after):
    return (before.get('error') == 'script' and after.get('scope') == 'conditional-pq' and
            len(_verify_events(before)) == len(_verify_events(after)) == 1 and
            _verify_events(before) == _verify_events(after) and
            _verify_events(before)[0]['accepted'] is False)


def _budget_bypass(before, after):
    old, new = _verify_events(before), _verify_events(after)
    return (before.get('error') == 'script' and len(new) == len(old) + 1 and
            new[:len(old)] == old and
            len(old) == _records(before)[-1]['budget'])


def _unique_cost(before, after):
    events = _verify_events(before)
    if (before.get('scope') != 'conditional-pq' or len(events) != 2 or
            events[0]['signature'] != events[1]['signature']):
        return False
    wanted = deepcopy(before)
    record = wanted['coverage'][-1]
    if record['dynamic'] != 2:
        return False
    record['dynamic'] = 1
    return after == wanted


def _common_message(before, after):
    old, new = _records(before), _records(after)
    return (before.get('scope') == 'conditional-pq' and after.get('error') == 'script' and
            len(old) == len(new) == 2 and old[0] == new[0] and
            old[0]['message'] != old[1]['message'] and
            new[1]['message'] == old[0]['message'] and
            any(e['accepted'] is False for e in _verify_events(after)))


def _wrong_coin(before, after):
    old, new = _records(before), _records(after)
    return (before.get('scope') == 'conditional-pq' and after.get('error') == 'script' and
            len(old) == 2 and len(new) == 1 and
            old[0]['commitment'] != old[1]['commitment'] and
            new[0]['commitment'] == old[1]['commitment'] and new[0]['body'] is None)


def _wrong_context(before, after):
    old, new = _records(before), _records(after)
    if not (before.get('scope') == 'conditional-pq' and after.get('error') == 'script' and
            len(old) == len(new) == 1):
        return False
    wanted = deepcopy(old[0])
    events = wanted['events']
    if len(events) != 1 or events[0]['operation'] != 'verify' or events[0]['accepted'] is not True:
        return False
    events[0]['accepted'] = False
    wanted['outcome'] = 'rejected'
    wanted['failure'] = dict(phase='instruction', reason='verify', pc=events[0]['pc'])
    return new[0] == wanted


def _receipt_association(before, after):
    return (before.get('scope') == 'conditional-pq' and len(_verify_events(before)) > 0 and
            after == {'id': before['id'], 'parent': before['parent'], 'error': 'association'})


def _whole_script(before, after):
    old, new = _verify_events(before), _verify_events(after)
    if not (before.get('error') == 'script' and after.get('scope') == 'conditional-pq' and
            len(old) == len(new) == 1 and old == new and old[0]['accepted'] is True):
        return False
    prior, subsequent = _records(before), _records(after)
    if len(prior) != 1 or len(subsequent) != 1:
        return False
    wanted = deepcopy(prior[0])
    wanted.update(outcome='ok', failure=None)
    return subsequent[0] == wanted


def _stage_bypass(phase, reason, pc):
    def distinguish(before, after):
        if before.get('error') != 'script' or after.get('scope') != 'conditional-pq':
            return False
        rejected, accepted = _records(before), _records(after)
        return (len(rejected) == 1 and not rejected[0]['events'] and
                rejected[0]['failure'] == dict(phase=phase, reason=reason, pc=pc) and
                accepted == [dict(rejected[0], outcome='ok', failure=None)] and
                before['parent'] == after['parent'] and before['id'] == after['id'])
    return distinguish


def _dead_cost(before, after):
    if before.get('scope') != 'conditional-pq' or not _records(before):
        return False
    wanted = deepcopy(before)
    record = wanted['coverage'][-1]
    if record['static'] != 3 or record['sigops'] != 1 or record['dynamic'] != 0:
        return False
    record['static'] = record['sigops'] = 0
    return wanted == after


# Anchors are single-occurrence source substitutions, not cloned definitions:
# all private bodies and imports are re-elaborated under their original names.
EXPERIMENTS = (
    {'id': 'permissive-conditional', 'family': 'execution', 'witness': 'pq-if-63-invalid',
     'control': 'pq-if-63-one', 'distinguish': _stage_bypass('instruction', 'conditional', 0),
     'edits': [(VM, 'if x != ByteArray.empty && x != ByteArray.mk #[1] then', 'if false then')]},
    {'id': 'unchecked-ifdup', 'family': 'execution', 'witness': 'pq-ifdup-false-large',
     'control': 'pq-ifdup-false-520', 'distinguish': _stage_bypass('instruction', 'elementSize', 0),
     'edits': [(VM, 'op == 118 || op == 115 || op == 168', 'op == 118 || op == 168')]},
    {'id': 'top-only-final', 'family': 'execution', 'witness': 'pq-cleanstack',
     'control': 'pq-no-check', 'distinguish': _stage_bypass('final', 'falseTop', None),
     'edits': [(VM, '| [x] => if truth x then', '| x :: _ => if truth x then')]},
    {'id': 'omitted-commitment', 'family': 'source', 'witness': 'pq-commitment-mismatch',
     'control': 'pq-no-check', 'distinguish': _commitment,
     'edits': [(VM, 'if bodyCommitment input.body.data = commitment then .ok input else .error .commitment',
                '.ok input')]},
    {'id': 'empty-invokes-bonsai', 'family': 'execution', 'witness': 'pq-empty-checksig',
     'control': 'pq-no-check', 'distinguish': _empty_call,
     'edits': [(VM, 'if key.size != 40 then .done (.error .keySize) else complete false count',
                'if key.size != 40 then .done (.error .keySize) else '
                '.verify ⟨pc, op, count⟩ key sig (fun _ => complete false count)')]},
    {'id': 'invalid-continues-false', 'family': 'execution', 'witness': 'pq-invalid-not',
     'control': 'pq-signed-single', 'distinguish': _false_continuation,
     'edits': [(VM, 'if !accepted then .done (.error .verify)',
                'if !accepted then complete false count')]},
    {'id': 'check-budget-bypass', 'family': 'execution', 'witness': 'pq-signed-cap-21',
     'control': 'pq-signed-single', 'distinguish': _budget_bypass,
     'edits': [(VM, 'else if count ≥ limit then .done (.error .budget)',
                'else if false then .done (.error .budget)')]},
    {'id': 'signature-deduplication', 'family': 'resource', 'witness': 'pq-signed-repeated',
     'control': 'pq-signed-single', 'distinguish': _unique_cost,
     'edits': [(COVERAGE, 'VM.verifyEvents r.events',
                '(r.events.filterMap (fun e => match e with | .verify _ _ sig _ => some sig | _ => none)).eraseDups.length')]},
    {'id': 'common-message', 'family': 'source', 'witness': 'pq-signed-two-pq',
     'control': 'pq-signed-single', 'distinguish': _common_message,
     'edits': [(SOURCE, 'let messages := s.result.signatures.drop (Transparent.sites t .legacy).length',
                'let originals := s.result.signatures.drop (Transparent.sites t .legacy).length\n'
                '      let messages := match originals with\n'
                '        | [] => []\n'
                '        | first :: _ => List.replicate originals.length first')]},
    {'id': 'wrong-resolved-coin', 'family': 'source', 'witness': 'pq-signed-two-pq',
     'control': 'pq-signed-single', 'distinguish': _wrong_coin,
     'edits': [(SOURCE, 'let spent := r.spent.drop t.body.effects.inputs.length',
                'let spent := (r.spent.drop t.body.effects.inputs.length).reverse')]},
    {'id': 'coupled-context-substitution', 'family': 'composition', 'kind': 'coupled-reference-regression',
     'witness': 'pq-signed-single', 'control': 'pq-no-check', 'distinguish': _wrong_context,
     'edits': [(SPEC, 'def context := \"ZcashT\".toUTF8', 'def context := \"ZcashX\".toUTF8')]},
    {'id': 'receipt-context-association', 'family': 'association', 'witness': 'pq-signed-single',
     'control': 'pq-no-check', 'distinguish': _receipt_association,
     'edits': [(DRIVER, 'def receipt (h : Header) (e : VM.Event) : Receipt := ⟨h, e⟩',
                'def receipt (h : Header) (e : VM.Event) : Receipt := ⟨{ h with ctx := ByteArray.empty }, e⟩')]},
    {'id': 'receipt-ordinal-association', 'family': 'association', 'witness': 'pq-signed-single',
     'control': 'pq-no-check', 'distinguish': _receipt_association,
     'edits': [(DRIVER, 'def receipt (h : Header) (e : VM.Event) : Receipt := ⟨h, e⟩',
                'def receipt (h : Header) (e : VM.Event) : Receipt :=\n'
                '  match e with\n'
                '  | .verify site key sig accepted => ⟨h, .verify { site with ordinal := site.ordinal + 1 } key sig accepted⟩\n'
                '  | _ => ⟨h, e⟩')]},
    {'id': 'whole-script-native-substitution', 'family': 'composition',
     'witness': 'pq-signed-invalid-not', 'control': 'pq-no-check', 'distinguish': _whole_script,
     'edits': [(COVERAGE, '  VM.execute ⟨job.lockTime, job.sequence⟩ job.span.length opened',
                '  match opened.arguments with\n'
                '  | [] => VM.execute ⟨job.lockTime, job.sequence⟩ job.span.length opened\n'
                '  | signature :: _ => .verify ⟨41, 186, 0⟩ (opened.body.data.extract 1 41) signature.data\n'
                '      (fun accepted => if accepted then .done (.ok 1) else .done (.error .verify))')]},
    {'id': 'dead-opcode-cost-omission', 'family': 'resource', 'witness': 'pq-dead-charged',
     'control': 'pq-no-check', 'distinguish': _dead_cost,
     'edits': [(VM, 'if 186 ≤ ins.opcode && ins.opcode ≤ 188 then n + 1 else n',
                'if false then n + 1 else n')]},
)


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _hash(path):
    with Path(path).open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def _dump(path, value):
    path.write_text(json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n')


def _load(path):
    return json.loads(path.read_text())


def _index(rows, expected, actual):
    _require(len(rows) == len(expected) == len(actual), 'PQ case cardinality')
    result = {}
    for (ident, family, request), want, got in zip(rows, expected, actual):
        _require(isinstance(ident, str) and ident not in result and
                 isinstance(family, str) and isinstance(request, dict) and
                 request.get('id') == ident and isinstance(want, dict) and
                 isinstance(got, dict) and want == got and want.get('id') == ident,
                 'PQ case identity or baseline mismatch')
        result[ident] = (deepcopy(request), deepcopy(want))
    return result


def _changes(root, spec):
    changes = {}
    for relative, old, new in spec['edits']:
        path = root / 'lean' / relative
        text = changes.get(relative, path.read_text())
        _require(text.count(old) == 1, spec['id'] + ': missing or ambiguous source edit: ' + relative)
        changes[relative] = text.replace(old, new, 1)
    return changes


def _process(command, cwd, env, payload=None):
    result = subprocess.run(command, cwd=cwd, env=env, input=payload,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
    return {'code': result.returncode, 'stdout': result.stdout.decode(),
            'stderr': result.stderr.decode()}


def _decode(result, label):
    _require(set(result) == {'code', 'stdout', 'stderr'} and result['code'] == 0 and
             result['stderr'] == '', label + ': failed process')
    try:
        return [json.loads(line) for line in result['stdout'].splitlines()]
    except (ValueError, TypeError) as error:
        raise ValueError(label + ': malformed JSONL') from error


def _payload(requests):
    return b''.join((json.dumps(q, sort_keys=True, separators=(',', ':')) + '\n').encode()
                    for q in requests)


def inventory():
    return [{'fault': s['id'], 'kind': s.get('kind', 'behavioral-kill'),
             'witness': s['witness'], 'preserved': s['control']} for s in EXPERIMENTS]


def _group(spec):
    return 'coupled' if spec.get('kind') == 'coupled-reference-regression' else 'runtime'


def _roots(group):
    roots = [Closure.name(PROBE), Closure.name(SEPARATION)]
    if group == 'coupled':
        roots.append(Closure.name(PROOFS))
    return roots


def _commands(modules):
    return {'compile': [['<lean>', '-R', '<overlay>', '-o',
                         '<overlay>/' + Closure.relative(m).removesuffix('.lean') + '.olean',
                         '<overlay>/' + Closure.relative(m)] for m in modules],
            'probe': ['<probe>', '<native>', '<binary-sha256>', '<lock-sha256>'],
            'fresh': ['<lean>', '-R', '<pristine>', '--run', '<pristine>/' + PROBE,
                      '<native>', '<binary-sha256>', '<lock-sha256>'],
            'mutant': ['<lean>', '-R', '<overlay>', '--run', '<overlay>/' + PROBE,
                       '<native>', '<binary-sha256>', '<lock-sha256>'],
            'witness': ['<lean>', '-R', '<tree>', '--run', '<tree>/' + SEPARATION]}


def _validate(spec, selected, baseline, pristine, mutant):
    ident = spec['id']
    expected = [selected[spec['witness']][1], selected[spec['control']][1]]
    _require(baseline == expected and pristine == expected, ident + ': wrong pristine execution')
    _require(len(mutant) == 2 and mutant[1] == expected[1] and
             expected[1].get('scope') == 'conditional-pq', ident + ': changed positive control')
    _require(spec['distinguish'](expected[0], mutant[0]), ident + ': wrong behavioral distinction')


def _validate_audit(process):
    text = process.get('stdout', '')
    _require(set(process) == {'code', 'stdout', 'stderr'} and process['code'] == 0 and
             process['stderr'] == '' and 'sorryAx' not in text and
             all(name in text for name in ('ZcashX', 'verified', 'check_iff', 'axioms')),
             'coupled elaborated proof audit failed')


def _validate_lean(spec, baseline, mutant):
    wanted = LEAN_WITNESS.copy()
    if spec['id'] in LEAN_MUTANTS:
        index, line = LEAN_MUTANTS[spec['id']]
        wanted[index] = line
    for label, process, lines in [('baseline', baseline, LEAN_WITNESS),
                                   ('mutant', mutant, wanted)]:
        _require(set(process) == {'code', 'stdout', 'stderr'} and process['code'] == 0 and
                 process['stderr'] == '' and process['stdout'].splitlines() == lines,
                 spec['id'] + ': Lean ' + label + ' witness mismatch')


def _pristine(root, temp, destination, group):
    (temp / group).mkdir()
    closure = Closure(root, _roots(group), temp / group / 'pristine')
    closure.retain(closure.directory, destination / group, closure.order, closure.inventory)
    return group, closure


def _compile_overlay(root, closure, overlay, modules, changes, directory):
    env, inventory = closure.overlay(overlay, modules)
    for name, text in changes.items():
        (overlay / Closure.relative(name)).write_text(text)
    logs = []
    for module in modules:
        closure.check(overlay, inventory, changes)
        path = overlay / Closure.relative(module)
        command = [str(closure.lean), '-R', str(overlay), '-o',
                   str(path.with_suffix('.olean')), str(path)]
        log = _process(command, root / 'lean', env)
        logs.append({'module': module, **log})
        _dump(directory / 'compile.json', logs)
        _require(log['code'] == 0, f'{directory.name}: mutant compilation failed: {module}')
        closure.produced(overlay, inventory, module)
    closure.check(overlay, inventory, changes)
    return env, inventory


def construction(root, directory, vectors, results, tools, *, run):
    """Change the shared digit predicate, not the hash table or oracle.

    Requiring 01 rather than 0 rejects the first genuine witness at layer
    zero. The other positive still qualifies at all three layers. This is a
    coupled reference regression: the relation shares that digit predicate.
    """
    observer = 'Tests/V7PQVectors.lean'
    roots = [Closure.name(observer)]
    source = 'Zcash/Experimental/NU8/Authorization/PQ/Bonsai.lean'
    change = {'id': 'two-bit-prefix', 'edits': [(source, 'bits d 0 1 == 0 && (digits d).sum == 232',
                                               'bits d 0 2 == 1 && (digits d).sum == 232')]}
    text = _changes(root, change)[source]
    changes = {Closure.name(source): text}
    selection = ['32-byte-message', 'fixture-key-message-130']
    index = {v['id']: i for i, v in enumerate(vectors)}
    requests = [vectors[index[k]] for k in selection]
    expected = [results[index[k]] for k in selection]
    witness, control = expected
    first = witness['layers'][0]['digitHash']
    _require(witness['accepted'] and control['accepted'] and int(first[:2], 16) < 64 and
             all(64 <= int(l['digitHash'][:2], 16) < 128 for l in control['layers']),
             'digit-prefix separation')
    changed = dict(witness, accepted=False, stage='digits-0', layers=[dict(digitHash=first, digitsOK=False)])
    plan = dict(ids=selection, entry=observer, environment={'LEAN_ABORT_ON_PANIC': '1'},
                argv=['<lean>', '-R', '<tree>', '--run', '<tree>/' + observer])
    if run:
        directory.mkdir()
        (directory / 'Bonsai.lean').write_text(text)
        _dump(directory / 'plan.json', plan)
        with tempfile.TemporaryDirectory(prefix='pq-prefix-') as name:
            temp = Path(name).resolve()
            closure = Closure(root, roots, temp / 'baseline')
            modules = closure.affected(changes, roots)
            overlay = temp / 'mutant'
            env, inventory = _compile_overlay(root, closure, overlay, modules, changes, directory)
            for tag, folder, environment in [('baseline', closure.directory, closure.env), ('mutant', overlay, env)]:
                result = _process([str(closure.lean), '-R', str(folder), '--run', str(folder / observer)],
                                  root / 'lean', {**environment, **plan['environment']}, _payload(requests))
                _dump(directory / (tag + '.json'), result)
            closure.retain(closure.directory, directory / 'pristine', closure.order, closure.inventory)
            closure.retain(overlay, directory / 'artifacts', modules, inventory, changes)
    closure = Closure(root, roots, None)
    modules = closure.affected(changes, roots)
    _require((directory / 'Bonsai.lean').read_text() == text and _load(directory / 'plan.json') == plan,
             'different digit-prefix mutation')
    compiler, sysroot = closure.verify_retained(directory / 'pristine', closure.order)
    _require((compiler, sysroot) == (tools['lean'], tools['sysroot']), 'different construction toolchain')
    closure.verify_retained(directory / 'artifacts', modules, changes, compiler, sysroot)
    logs = _load(directory / 'compile.json')
    _require([r['module'] for r in logs] == modules and all(r['code'] == 0 for r in logs),
             'incomplete digit-prefix compilation')
    for tag, target in [('baseline', expected), ('mutant', [changed, control])]:
        observed = _decode(_load(directory / (tag + '.json')), 'digit-prefix ' + tag)
        _require(equal(observed, target), 'incorrect digit-prefix outcome: ' + tag)
    return [('two-bit-prefix', 'bonsai-lean-construction', 'coupled-reference-regression')]


def run(root, output, rows, expected, actual, probe, native):
    root, output = Path(root).resolve(), Path(output)
    probe, native = Path(probe).resolve(strict=True), Path(native).resolve(strict=True)
    selected = _index(rows, expected, actual)
    _require(EXPERIMENTS, 'no PQ mutation experiments registered')
    output.mkdir(parents=True, exist_ok=False)
    binary_hash, lock_hash = _hash(native), _hash(root / LOCK)
    _dump(output / 'identities.json', {'probe': _hash(probe), 'native': binary_hash, 'lock': lock_hash})
    with tempfile.TemporaryDirectory(prefix='v7-pq-mutants-') as name:
        temp = Path(name).resolve()
        pristine = output / 'pristine'
        pristine.mkdir()
        with ThreadPoolExecutor(max_workers=2) as pool:
            closures = dict(pool.map(lambda group: _pristine(root, temp, pristine, group), ('runtime', 'coupled')))
        for spec in EXPERIMENTS:
            ident = spec['id']
            group = _group(spec)
            closure = closures[group]
            changes = _changes(root, spec)
            changed = {Closure.name(path): text for path, text in changes.items()}
            modules = closure.affected(changed, _roots(group))
            directory = output / ident
            directory.mkdir()
            _dump(directory / 'commands.json', _commands(modules))
            for path, text in changes.items():
                target = directory / 'sources' / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text)
            overlay = temp / group / ident
            env, inventory = _compile_overlay(root, closure, overlay, modules, changed, directory)
            requests = [selected[spec['witness']][0], selected[spec['control']][0]]
            payload = _payload(requests)
            args = [str(native), binary_hash, lock_hash]
            baseline = _process([str(probe), *args], root / 'lean', closure.env, payload)
            fresh = _process([str(closure.lean), '-R', str(closure.directory), '--run',
                              str(closure.directory / PROBE), *args], root / 'lean', closure.env, payload)
            mutated = _process([str(closure.lean), '-R', str(overlay), '--run',
                                str(overlay / PROBE), *args], root / 'lean', env, payload)
            lean_base = _process([str(closure.lean), '-R', str(closure.directory), '--run',
                                  str(closure.directory / SEPARATION)], root, closure.env)
            lean_mutant = _process([str(closure.lean), '-R', str(overlay), '--run',
                                    str(overlay / SEPARATION)], root, env)
            for filename, value in [('requests.json', requests), ('baseline.json', baseline),
                                    ('fresh.json', fresh), ('mutant.json', mutated),
                                    ('lean-baseline.json', lean_base), ('lean-mutant.json', lean_mutant)]:
                _dump(directory / filename, value)
            _validate_lean(spec, lean_base, lean_mutant)
            if group == 'coupled':
                audit_source = temp / (ident + '-audit.lean')
                audit_source.write_text(PROOF_AUDIT)
                audit = _process([str(closure.lean), str(audit_source)], root, env)
                (directory / 'proof-audit.lean').write_text(PROOF_AUDIT)
                _dump(directory / 'proof-audit.json', audit)
                _validate_audit(audit)
            closure.check(closure.directory, closure.inventory)
            closure.check(overlay, inventory, changed)
            _validate(spec, selected, _decode(baseline, ident), _decode(fresh, ident),
                      _decode(mutated, ident))
            closure.retain(overlay, directory / 'artifacts', modules, inventory, changed)
            shutil.rmtree(overlay)
    return verify(root, output, rows, expected, actual)


def verify(root, output, rows, expected, actual):
    root, output = Path(root).resolve(), Path(output)
    selected = _index(rows, expected, actual)
    _require(EXPERIMENTS and output.is_dir() and
             {p.name for p in output.iterdir()} ==
             {'identities.json', 'pristine'} | {spec['id'] for spec in EXPERIMENTS},
             'PQ mutation inventory')
    identities = _load(output / 'identities.json')
    _require(set(identities) == {'probe', 'native', 'lock'} and
             identities['lock'] == _hash(root / LOCK) and
             all(isinstance(v, str) and len(v) == 64 and
                 all(c in '0123456789abcdef' for c in v) for v in identities.values()),
             'PQ executable identities')
    pristine = output / 'pristine'
    _require({p.name for p in pristine.iterdir()} == {'runtime', 'coupled'}, 'PQ pristine groups')
    closures = {}
    for group in ('runtime', 'coupled'):
        closure = Closure(root, _roots(group), None)
        compiler, sysroot = closure.verify_retained(pristine / group, closure.order)
        closures[group] = (closure, compiler, sysroot)
    result = []
    for spec in EXPERIMENTS:
        ident = spec['id']
        group = _group(spec)
        closure, compiler, sysroot = closures[group]
        directory = output / ident
        files = {'sources', 'artifacts', 'requests.json', 'compile.json', 'commands.json',
                 'baseline.json', 'fresh.json', 'mutant.json', 'lean-baseline.json', 'lean-mutant.json'}
        if group == 'coupled':
            files |= {'proof-audit.lean', 'proof-audit.json'}
        _require({p.name for p in directory.iterdir()} == files, ident + ': evidence inventory')
        if group == 'coupled':
            _require((directory / 'proof-audit.lean').read_text() == PROOF_AUDIT, ident + ': proof audit source')
            _validate_audit(_load(directory / 'proof-audit.json'))
        changes = _changes(root, spec)
        changed = {Closure.name(path): text for path, text in changes.items()}
        _require({str(p.relative_to(directory / 'sources')) for p in (directory / 'sources').rglob('*')
                  if p.is_file()} == set(changes), ident + ': source inventory')
        for path, text in changes.items():
            _require((directory / 'sources' / path).read_text() == text, ident + ': changed edit')
        modules = closure.affected(changed, _roots(group))
        _require(_load(directory / 'commands.json') == _commands(modules), ident + ': command identity')
        closure.verify_retained(directory / 'artifacts', modules, changed, compiler, sysroot)
        logs = _load(directory / 'compile.json')
        _require([r['module'] for r in logs] == modules and
                 all(set(r) == {'module', 'code', 'stdout', 'stderr'} and r['code'] == 0
                     for r in logs), ident + ': incomplete compilation')
        _require(_load(directory / 'requests.json') ==
                 [selected[spec['witness']][0], selected[spec['control']][0]],
                 ident + ': substituted requests')
        _validate_lean(spec, _load(directory / 'lean-baseline.json'),
                       _load(directory / 'lean-mutant.json'))
        _validate(spec, selected, _decode(_load(directory / 'baseline.json'), ident),
                  _decode(_load(directory / 'fresh.json'), ident),
                  _decode(_load(directory / 'mutant.json'), ident))
        result.append((ident, spec['family'], spec.get('kind', 'behavioral-kill')))
    return result
