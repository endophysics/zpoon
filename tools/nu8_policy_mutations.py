"""Isolated NU8 policy mutation experiments and offline receipt consumption.

The executable is never taken from the ambient build when running a mutant:
all affected module companions are rebuilt in a fresh Closure overlay.  The
native executable is an additional, unchanged-source baseline observation.
"""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from mutation_module_closure import Closure
import v7_block_reference as block_reference

PROBE = 'Zcash.Runtime.NU8PolicyProbe'
ADMISSION = 'Zcash.Experimental.NU8.Policy.AdmissionSpec'
LIMITS = 'Zcash.Experimental.NU8.Policy.LimitsExec'
LIMIT_SPEC = 'Zcash.Experimental.NU8.Policy.LimitsSpec'
PREFLIGHT = 'Zcash.Experimental.NU8.Policy.Preflight'
SIGOPS = 'Zcash.Experimental.NU8.Policy.SigopsExec'
SIGOPS_SPEC = 'Zcash.Experimental.NU8.Policy.SigopsSpec'
PQ = 'Zcash.Experimental.NU8.Authorization.PQ.Coverage'
LOCK = 'crates/bonsai-native/Cargo.lock'

# (module, original, replacement, distinguishing case, unchanged positive,
# changed fields).  A changed error is not sufficient: every negative-to-positive
# experiment must reach a successful preflight or completion.
FAULTS = {
    'encoded-branch': (PREFLIGHT, 'if v.header.branch = c.branch then checkEnvelope v',
        'if v.header.branch = v.header.branch then checkEnvelope v', 'a-branch-v7', 'a-v7-coinbase',
        {'stage': 'preflight', 'code': 'ok'}),
    'delta-only': (ADMISSION,
        'Envelope.keys v.deltas ++ Envelope.keys v.effects ++ Envelope.keys v.auths',
        'Envelope.keys v.effects ++ Envelope.keys v.auths', 'a-unknown-delta-alone', 'a-v7-coinbase',
        {'stage': 'preflight', 'code': 'ok'}),
    'unknown-variant-zero': (ADMISSION, 'k.typeId ≤ 6 && k.variant == 0',
        'k.typeId ≤ 6 && k.variant % 256 == 0', 'a-unknown-variant-alone', 'a-v7-coinbase',
        {'stage': 'preflight', 'code': 'ok'}),
    'pq-sequence': (LIMIT_SPEC, '| .v7 v => (Coins.modernInputs v).map (·.sequence)',
        '| .v7 v => ((Coins.modernInputs v).take (v.transparent.elim 0 (fun t => t.body.effects.inputs.length))).map (·.sequence)',
        'a-lock-pq-nonfinal', 'a-lock-mixed-final', {'stage': 'preflight', 'code': 'ok'}),
    'expiry-strict': (LIMITS, 'height ≤ txExpiry t', 'height < txExpiry t',
        'a-expiry-equal', 'a-expiry-upper', {'stage': 'preflight', 'code': 'expiry'}),
    'coupled-expiry-strict': (LIMITS, 'height ≤ txExpiry t', 'height < txExpiry t',
        'a-expiry-equal', 'a-expiry-upper', {'stage': 'preflight', 'code': 'expiry'}),
    'filtered-block-count': (LIMITS,
        'xs.foldl (fun c t => c.add (transactionCounts t)) .zero',
        '(xs.filter (fun t => t.version == 7)).foldl (fun c t => c.add (transactionCounts t)) .zero',
        'a-mixed-sapling-301', 'a-v7-coinbase', {'stage': 'preflight', 'code': 'ok'}),
    'historical-budget-guard': (PREFLIGHT, '(checkLimits xs).mapError (.preflight ∘ .limits)',
        '(if false then checkLimits xs else .ok ()).mapError (.preflight ∘ .limits)',
        'a-sapling-301', 'a-v7-coinbase', {'stage': 'preflight', 'code': 'ok'}),
    'dynamic-as-static': (PQ, 'min r.opcodes r.budget', 'min r.dynamic r.budget',
        'r-pq-skipped', 'r-signed-single', {'pq': 0}),
    'length-prefix': (PQ, 'VM.budget r.span.length', 'VM.budget (r.span.length + 3)',
        'r-threshold-7811', 'r-signed-single', {'pq': 1}),
    'combined-limit': (SIGOPS, 'if c.total ≤ 20000 then return c else throw .sigops',
        'if c.legacy + c.p2sh ≤ 20000 then return c else throw .sigops',
        'r-combined-20001', 'r-combined-20000', {'stage': 'complete', 'code': 'ok'}),
    'omit-old-p2sh': (SIGOPS, '(out.rows.map p2shRow).sum',
        '(out.rows.map fun r => match r.frame.body with | .old _ => 0 | .modern .. => p2shRow r).sum',
        'r-old-p2sh-20001', 'r-p2sh-skipped',
        {'stage':'complete', 'code':'ok', 'total':20000, 'p2sh':0}),
    'swallow-pq-script': ('Zcash.Experimental.NU8.Policy.Exec',
        'let pq ← (PQ.finish ⟨Legacy.binding profile p.request,build⟩ p.proposal a.pq).mapError pqError',
        '''let pq ← match PQ.finish ⟨Legacy.binding profile p.request,build⟩ p.proposal a.pq with
    | .error (.script ..) => pure (⟨p.proposal,a.pq.records⟩ : PQ.Coverage)
    | other => other.mapError pqError''',
        'r-pq-negative-second', 'r-signed-two-pq', {'stage':'complete', 'code':'ok', 'dynamic':2}),
    'skip-pq-size': (ADMISSION, '(.pqScriptSize, pqScriptSizeAllowed v)', '(.pqScriptSize, true)',
        'r-pq-size-174081', 'r-pq-size-174080',
        {'stage':'authorization', 'code':'pqScript', 'reason':'scriptSize'}),
    'pq-as-legacy': (SIGOPS_SPEC,
        '(t.body.auth.map (·.legacy) |>.getD []).map (fun a => a.scriptSig.extract raw)',
        '(t.body.auth.map (fun a => a.legacy ++ a.pq) |>.getD []).map (fun a => a.scriptSig.extract raw)',
        'a-pq-not-legacy', 'a-v7-coinbase', {'stage': 'preflight', 'code': 'ok', 'legacy': 1}),
    'foreign-source-context': (SIGOPS, 'r.frame.request.source.bytes = source.bytes ∧ r.frame.request.source.Valid',
        'r.frame.request.source.bytes = r.frame.request.source.bytes ∧ r.frame.request.source.Valid',
        'r-interval-foreign', 'r-signed-single', {'stage': 'resource', 'code': 'survived'}),
}


OBLIGATIONS = [
    dict(fault=name, kind=('coupled-reference-regression' if name == 'coupled-expiry-strict'
                           else 'behavioral-kill'), witness=spec[3], preserved=spec[4])
    for name, spec in FAULTS.items()
]
OBLIGATIONS.append(dict(fault='registration-as-activation', kind='expected-proof-failure',
                        witness='source-inactive-pair-2-1', preserved='source-active-pair-2-0'))


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _digest(path):
    with Path(path).open('rb') as f:
        return sha256(f.read()).hexdigest()


def _save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n')


def _load(path):
    _require(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1,
             'missing or indirect evidence: ' + str(path))
    return json.loads(path.read_text())


def _rows(rows):
    result = {}
    for job, (ident, family, request, expected) in enumerate(rows, 1):
        _require(ident not in result and request['id'] == ident and
                 isinstance(family, str) and {'stage', 'code'} <= expected.keys(),
                 'invalid or duplicate case: ' + ident)
        result[ident] = (deepcopy(request), deepcopy(expected), job)
    return result


def _requests(cases, names):
    out = []
    for name in names:
        q = deepcopy(cases[name][0])
        job = cases[name][2]
        q['job'] = job
        if q.get('resolver') is not None:
            q['resolver']['job'] = str(job)
            source = {k: q[k] for k in ('id', 'sourceHex', 'start', 'limit', 'budget', 'countBudget', 'job')}
            q['shaRows'] = block_reference.sha_rows(source)
        else:
            q['shaRows'] = []
        out.append(q)
    return out


def _changes(root, fault):
    module, before, after, *_ = FAULTS[fault]
    path = root / 'lean' / Closure.relative(module)
    source = path.read_text()
    count = 2 if fault == 'unknown-variant-zero' else 1
    _require(source.count(before) == count, 'non-unique mutation anchor: ' + fault)
    changes = {module: source.replace(before, after)}
    if fault == 'coupled-expiry-strict':
        spec = (root / 'lean' / Closure.relative(LIMIT_SPEC)).read_text()
        _require(spec.count(before) == 1, 'non-unique independent expiry source anchor')
        changes[LIMIT_SPEC] = spec.replace(before, after)
    return changes


def _process(argv, cwd, env, payload=None):
    p = subprocess.run(argv, cwd=cwd, env=env, input=payload, capture_output=True, timeout=180)
    return {'code': p.returncode, 'stdout': p.stdout.decode(), 'stderr': p.stderr.decode()}


def _observations(process, count):
    _require(set(process) == {'code', 'stdout', 'stderr'} and process['code'] == 0,
             'failed probe process')
    responses = [json.loads(x) for x in process['stdout'].splitlines()]
    _require(len(responses) == count and all(isinstance(x, dict) for x in responses),
             'wrong probe response count')
    # PQ trace is raw JSONL; retain it exactly, including an empty transcript.
    for line in process['stderr'].splitlines():
        json.loads(line)
    return responses


def _matches(value, wanted):
    return all((value.get('dynamic') == v if k == 'events' else k in value and value[k] == v)
               for k, v in wanted.items())


def _proof_changes(root, altered):
    source = (root / 'lean' / Closure.relative(ADMISSION)).read_text()
    if altered:
        before = 'def activeKey (k : Envelope.Key) : Bool := k.typeId ≤ 6 && k.variant == 0'
        _require(source.count(before) == 1, 'non-unique activation proof anchor')
        source = source.replace(before, 'def activeKey (k : Envelope.Key) : Bool := knownKey k')
    source += (
        '\n-- Independent fixed registry observations, not an imported proof.\n'
        'example : Zcash.Experimental.NU8.Policy.activeKey ⟨2, 0⟩ = true := by decide\n'
        'example : Zcash.Experimental.NU8.Policy.activeKey ⟨2, 1⟩ = false := by decide\n')
    return {ADMISSION: source}


def _proof_result(result, altered):
    _require(set(result) == {'code', 'stdout', 'stderr'} and
             isinstance(result['stdout'], str) and isinstance(result['stderr'], str),
             'invalid proof process')
    diagnostic = result['stdout'] + result['stderr']
    if altered:
        errors = [line for line in diagnostic.splitlines() if 'error:' in line]
        _require(result['code'] == 1 and len(errors) == 1 and
                 'Tactic `decide`' in diagnostic and '= false' in diagnostic and
                 'typeId := 2' in diagnostic and 'variant := 1' in diagnostic,
                 'activation witness did not fail for the intended proposition')
    else:
        _require(result['code'] == 0 and 'error:' not in diagnostic,
                 'positive activation witness failed')


def _proof_commands():
    return {'terminal': ['<lean>', '-R', '<overlay>', '<overlay>/' + Closure.relative(ADMISSION)],
            'cwd': 'lean'}


def _commands(modules):
    return {'root': PROBE, 'correspondenceProofBuild': False,
            'compile': ['<lean>', '-R', '<overlay>', '-o', '<overlay>/<module>.olean', '<overlay>/<module>.lean'],
            'modules': modules, 'native': ['<probe>', '<legacy>', '<native>', '<native-sha256>', '<lock-sha256>'],
            'interpreted': ['<lean>', '-R', '<overlay>', '--run', '<overlay>/Zcash/Runtime/NU8PolicyProbe.lean',
                            '<legacy>', '<native>', '<native-sha256>', '<lock-sha256>'],
            'cwd': 'lean', 'stdin': 'rows-derived requests as JSONL', 'stderr': 'raw PQ exchange JSONL'}


def run(root: Path, directory: Path, rows, probe: Path, native: Path, legacy: Path):
    root, directory = Path(root).resolve(), Path(directory).absolute()
    probe, native, legacy = (Path(p).resolve() for p in (probe, native, legacy))
    cases = _rows(rows)
    directory.mkdir(parents=True, exist_ok=False)
    identity = {'probe': _digest(probe), 'native': _digest(native), 'legacy': _digest(legacy),
                'lock': _digest(root / LOCK)}
    _save(directory / 'identity.json', identity)
    summary = []
    with tempfile.TemporaryDirectory(prefix='nu8-policy-mutation-') as tmp:
        temp = Path(tmp).resolve()
        closure = Closure(root, [PROBE], temp / 'pristine')
        closure.retain(closure.directory, directory / 'module-artifacts', closure.order, closure.inventory)
        for name, (_, _, _, challenge, positive, altered) in FAULTS.items():
            dst = directory / name
            dst.mkdir()
            requests = _requests(cases, [challenge, positive])
            payload = (''.join(json.dumps(q, sort_keys=True, separators=(',', ':')) + '\n' for q in requests)).encode()
            args = [str(legacy), str(native), identity['native'], identity['lock']]
            native_result = _process([str(probe), *args], root / 'lean', closure.env, payload)
            pristine = _process([str(closure.lean), '-R', str(closure.directory), '--run',
                                 str(closure.directory / Closure.relative(PROBE)), *args], root / 'lean', closure.env, payload)
            baseline = _observations(native_result, 2)
            _require(_observations(pristine, 2) == baseline and native_result['stderr'] == pristine['stderr'] and
                     all(_matches(v, {**cases[k][1], 'id': k, 'job': cases[k][2]})
                         for v, k in zip(baseline, (challenge, positive))),
                     name + ': baseline disagrees with independent expectation')
            changes = _changes(root, name)
            affected = closure.affected(changes, [PROBE])
            _require(affected[-1] == PROBE, name + ': terminal is not affected')
            overlay = temp / name
            env, inventory = closure.overlay(overlay, affected)
            for module, text in changes.items():
                (overlay / Closure.relative(module)).write_text(text)
            logs = []
            for module in affected[:-1]:
                closure.check(overlay, inventory, changes)
                source = overlay / Closure.relative(module)
                result = _process([str(closure.lean), '-R', str(overlay), '-o',
                                   str(source.with_suffix('.olean')), str(source)], root / 'lean', env)
                result['stdout'] = result['stdout'].replace(str(overlay), '<overlay>').replace(str(root), '<root>')
                result['stderr'] = result['stderr'].replace(str(overlay), '<overlay>').replace(str(root), '<root>')
                _require(result['code'] == 0 and 'error:' not in result['stdout'] + result['stderr'],
                         name + ': invalid mutant compilation: ' + result['stdout'] + result['stderr'])
                logs.append({'module': module, **result})
                closure.produced(overlay, inventory, module)
            closure.check(overlay, inventory, changes)
            mutant = _process([str(closure.lean), '-R', str(overlay), '--run',
                               str(overlay / Closure.relative(PROBE)), *args], root / 'lean', env, payload)
            observed = _observations(mutant, 2)
            _require(_matches(observed[0], altered) and observed[0] != baseline[0] and
                     observed[1] == baseline[1], name + ': no targeted behavioral distinction')
            closure.retain(overlay, dst / 'module-artifacts', affected[:-1], inventory, changes, source_only=PROBE)
            for key, value in {'request-hash': sha256(payload).hexdigest(),
                               'native': native_result, 'pristine': pristine,
                               'mutant': mutant, 'compile': logs, 'commands': _commands(affected[:-1])}.items():
                _save(dst / (key + '.json'), value)
            summary.append({'id': 'm-' + name, 'family': 'policy-mutation', 'outcome': 'killed'})
        proof = directory / 'registration-as-activation'
        proof.mkdir()
        for altered in (False, True):
            label = 'mutant' if altered else 'positive'
            changes = _proof_changes(root, altered)
            overlay = temp / ('proof-' + label)
            affected = closure.affected(changes, [ADMISSION])
            _require(affected == [ADMISSION], 'unexpected proof closure')
            env, inventory = closure.overlay(overlay, affected)
            (overlay / Closure.relative(ADMISSION)).write_text(changes[ADMISSION])
            closure.check(overlay, inventory, changes)
            result = _process([str(closure.lean), '-R', str(overlay),
                               str(overlay / Closure.relative(ADMISSION))], root / 'lean', env)
            result['stdout'] = result['stdout'].replace(str(overlay), '<overlay>').replace(str(root), '<root>')
            result['stderr'] = result['stderr'].replace(str(overlay), '<overlay>').replace(str(root), '<root>')
            _proof_result(result, altered)
            closure.retain(overlay, proof / (label + '-artifacts'), [], inventory, changes, source_only=ADMISSION)
            _save(proof / (label + '.json'), result)
        _save(proof / 'commands.json', _proof_commands())
        summary.append({'id': 'm-registration-as-activation', 'family': 'policy-mutation', 'outcome': 'proof-failure'})
    return summary


def verify(root: Path, directory: Path, rows):
    root, directory = Path(root).resolve(), Path(directory).absolute()
    cases = _rows(rows)
    _require(directory.is_dir() and not directory.is_symlink() and
             {p.name for p in directory.iterdir()} == set(FAULTS) | {'identity.json', 'module-artifacts', 'registration-as-activation'},
             'mutation inventory mismatch')
    identity = _load(directory / 'identity.json')
    _require(set(identity) == {'probe', 'native', 'legacy', 'lock'} and
             identity['lock'] == _digest(root / LOCK) and
             all(isinstance(v, str) and len(v) == 64 and all(c in '0123456789abcdef' for c in v)
                 for v in identity.values()), 'invalid executable identity')
    closure = Closure(root, [PROBE], None)
    compiler, sysroot = closure.verify_retained(directory / 'module-artifacts', closure.order)
    summary = []
    for name, (_, _, _, challenge, positive, altered) in FAULTS.items():
        dst = directory / name
        _require(dst.is_dir() and not dst.is_symlink() and
                 {p.name for p in dst.iterdir()} == {'module-artifacts', 'request-hash.json', 'native.json',
                    'pristine.json', 'mutant.json', 'compile.json', 'commands.json'}, name + ': inventory')
        requests = _requests(cases, [challenge, positive])
        payload = (''.join(json.dumps(q, sort_keys=True, separators=(',', ':')) + '\n' for q in requests)).encode()
        _require(_load(dst / 'request-hash.json') == sha256(payload).hexdigest(), name + ': requests')
        native_result = _load(dst / 'native.json')
        pristine_result = _load(dst / 'pristine.json')
        baseline = _observations(native_result, 2)
        pristine = _observations(pristine_result, 2)
        observed = _observations(_load(dst / 'mutant.json'), 2)
        _require(pristine == baseline and native_result['stderr'] == pristine_result['stderr'] and
                 all(_matches(v, {**cases[k][1], 'id': k, 'job': cases[k][2]})
                     for v, k in zip(baseline, (challenge, positive)))
                 and _matches(observed[0], altered) and observed[0] != baseline[0] and observed[1] == baseline[1],
                 name + ': observations')
        changes = _changes(root, name)
        affected = closure.affected(changes, [PROBE])
        closure.verify_retained(dst / 'module-artifacts', affected[:-1], changes, compiler, sysroot, source_only=PROBE)
        logs = _load(dst / 'compile.json')
        _require(_load(dst / 'commands.json') == _commands(affected[:-1]) and isinstance(logs, list) and
                 len(logs) == len(affected) - 1 and all(set(x) == {'module', 'code', 'stdout', 'stderr'} and
                 x['module'] == module and x['code'] == 0 and isinstance(x['stdout'], str) and
                 isinstance(x['stderr'], str) and 'error:' not in x['stdout'] + x['stderr']
                 for x, module in zip(logs, affected[:-1])), name + ': compile evidence')
        summary.append({'id': 'm-' + name, 'family': 'policy-mutation', 'outcome': 'killed'})
    proof = directory / 'registration-as-activation'
    _require(proof.is_dir() and not proof.is_symlink() and
             {p.name for p in proof.iterdir()} == {'positive-artifacts', 'mutant-artifacts',
                                                   'positive.json', 'mutant.json', 'commands.json'} and
             _load(proof / 'commands.json') == _proof_commands(), 'proof inventory')
    for altered in (False, True):
        label = 'mutant' if altered else 'positive'
        changes = _proof_changes(root, altered)
        closure.verify_retained(proof / (label + '-artifacts'), [], changes, compiler, sysroot,
                                source_only=ADMISSION)
        _proof_result(_load(proof / (label + '.json')), altered)
    summary.append({'id': 'm-registration-as-activation', 'family': 'policy-mutation', 'outcome': 'proof-failure'})
    return summary
