"""Executable mutations against the full, fresh private module closure."""
from pathlib import Path
import shutil
import subprocess
import tempfile

from mutation_module_closure import Closure
from review_transport import require
from v7_digest_json import encoded, equal, loads

PROBE = 'Zcash.Runtime.WireV7.AuthorizationProbe'
PREFIX = 'Zcash.Experimental.NU8.Authorization.Shielded.'
# fault, affected source(s), witness, preserved, optional post-verification corruption
FAULTS = (
    ('transpose-pool', ((PREFIX + 'Exec', '.protocol ⟨pool, x, actions, last⟩',
                        '.protocol ⟨.ironwood, x, actions, last⟩'),), 'orchard', 'ironwood', None),
    ('coupled-source-omission', (
        (PREFIX + 'Spec', 'v.shielded.ironwood.toList.map (Required.protocol .ironwood)', '[]'),
        (PREFIX + 'Exec', '| [], _ :: _ => none', '| [], _ :: _ => some []')),
        'three-pool', 'orchard', None),
    ('ignore-false', ((PROBE, 'match finish plan answers with',
                       'match finish plan (answers.map fun a => {a with receipts := a.receipts.map fun r => {r with accepted := true}}) with'),),
        'late-ironwood-after-valid-pools', 'ironwood', None),
    ('trust-observer-row', ((PREFIX + 'Coverage', 'checkAction a.derived p a.receipts',
        'match actionReceiptRows a.receipts with\n    | none => false\n    | some rows => decide (a.receipts.map Receipt.call = p.calls (actionAdapterFromRows rows a.derived))'),),
        'ironwood', 'absent-bundles', 'foreign-field'),
    ('weaken-inventory', ((PREFIX + 'Coverage', 'checkAction a.derived p a.receipts',
        'match actionReceiptRows a.receipts with\n    | none => false\n    | some rows => decide (a.receipts.map Receipt.call = (p.calls (actionAdapterFromRows rows a.derived)).take a.receipts.length)'),),
        'ironwood', 'absent-bundles', 'missing-receipt'),
)


def execute(command, root, env, payload):
    result = subprocess.run(command, cwd=root / 'lean', env=env, input=payload, capture_output=True, timeout=180)
    require(result.returncode == 0 and not result.stderr, 'probe process failed: ' + result.stderr.decode()[-600:])
    return [loads(line) for line in result.stdout.splitlines()]


def challenge(name, baseline, mutant):
    require(len(baseline) == len(mutant) == 2 and equal(baseline[1], mutant[1]) and 'proposal' in baseline[1],
            name + ': preserved control changed')
    before, after = baseline[0], mutant[0]
    require(before['id'] == after['id'] and 'proposal' in after, name + ': did not reach proposal')
    if name == 'transpose-pool':
        require(before['native'][0]['request']['pool'] == 'orchard' and
                after['native'][0]['request']['pool'] == 'ironwood' and
                equal(before['native'][0]['calls'], after['native'][0]['calls']) and
                equal(before['proposal'], after['proposal']), name + ': not a pool substitution')
    elif name == 'coupled-source-omission':
        require(len(before['native']) == 3 and equal(before['native'][:2], after['native']) and
                equal(before['proposal'], after['proposal']), name + ': not a missing Ironwood job')
    else:
        require(before['error'] == ('invalid' if name == 'ignore-false' else 'provider') and
                before['native'] and equal(before['native'], after['native']), name + ': wrong rejection stage')


def run(root, output, cases, probe, native):
    output.mkdir()
    requests = {c['id']: c['request'] for c in cases}
    with tempfile.TemporaryDirectory(prefix='shielded-closure-') as tmp:
        directory = Path(tmp).resolve()
        closure = Closure(root, [PROBE], directory / 'pristine')
        closure.retain(closure.directory, output / 'pristine', closure.order, closure.inventory)
        closure.verify_retained(output / 'pristine', closure.order, compiler=closure.compiler, sysroot=closure.sysroot)
        for name, edits, witness, preserved, fault in FAULTS:
            dst = output / name
            dst.mkdir()
            overlay = directory / name
            modules = closure.affected([module for module, _, _ in edits], [PROBE])
            require(modules[-1] == PROBE, name + ': mutation is not in the live route')
            env, expected = closure.overlay(overlay, modules)
            changes = {}
            for module, old, new in edits:
                path = overlay / closure.relative(module)
                text = path.read_text()
                require(text.count(old) == 1, name + ': ambiguous mutation anchor')
                changes[module] = text.replace(old, new)
                path.write_text(changes[module])
                (dst / path.name).write_text(changes[module])
            for module in modules[:-1]:
                closure.check(overlay, expected, changes)
                path = overlay / closure.relative(module)
                result = subprocess.run([closure.lean, '-R', overlay, '-o', path.with_suffix('.olean'), path],
                                        cwd=root / 'lean', env=env, capture_output=True, timeout=180)
                require(result.returncode == 0, name + ': compile failure: ' + result.stdout.decode()[-800:])
                closure.produced(overlay, expected, module)
            payload = encoded(requests[witness]) + encoded(requests[preserved])
            (dst / 'requests.jsonl').write_bytes(payload)
            worker = root / 'tools/v7_authorization_faults.py' if fault else native
            extra = dict(ZPOON_V7_NATIVE=str(native), ZPOON_V7_FAULT=fault) if fault else {}
            baseline = execute([probe, worker], root, {**closure.env, **extra}, payload)
            def interpreted(base, environment):
                return execute([closure.lean, '-R', base, '--run', base / closure.relative(PROBE), worker],
                               root, {**environment, **extra}, payload)
            closure.check(closure.directory, closure.inventory)
            fresh = interpreted(closure.directory, closure.env)
            closure.check(closure.directory, closure.inventory)
            require(equal(fresh, baseline), name + ': fresh closure differs from compiled baseline')
            closure.check(overlay, expected, changes)
            mutant = interpreted(overlay, env)
            closure.check(overlay, expected, changes)
            challenge(name, baseline, mutant)
            (dst / 'execution.json').write_bytes(encoded(dict(baseline=baseline, fresh=fresh, mutant=mutant,
                edits=edits, fault=fault, witness=witness, preserved=preserved)))
            closure.retain(overlay, dst / 'modules', modules[:-1], expected, changes, source_only=PROBE)
            closure.verify_retained(dst / 'modules', modules[:-1], changes, closure.compiler, closure.sysroot, PROBE)
            shutil.rmtree(overlay)
