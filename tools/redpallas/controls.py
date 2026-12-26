#!/usr/bin/env python3
"""Compile isolated RedPallas mutations and challenge their actual outputs."""

import argparse
import difflib
from hashlib import blake2b
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import primitive
from history_source import action_receipts, hash_bytes, identity, load, raw_block, require, same, wire
from lean_artifacts import PROJECT_MODULES, module_files
from lean_header import read_header
from lean_owners import module_source

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / 'lean'
PRIM = Path('Zcash/Primitives/RedPallas')
ADOPT = Path('Zcash/Validation/Historical/RedPallas')
SPEC, RELATION, EXEC, PROOFS = [PRIM / f'{module}.lean' for module in ('Spec', 'Relation', 'Exec', 'Proofs')]
BUNDLE, ROUTE = [ADOPT / f'{module}.lean' for module in ('Bundle', 'Route')]
VECTORS = LEAN / 'Tests/RedPallas.lean'
DRIVER = Path(__file__).with_name('Controls.lean')

# Each executable mutant has a surviving positive and a changed verdict.
# The separate spec-only observations target the model's challenge scalar.
CASES = ('literal-spendAuth', 'literal-binding', 'role-binding-value-base',
         'scalar-spendAuth-r', 'scalar-spendAuth-r-plus-one', 'scalar-spendAuth-q',
         'message-spendAuth-binary', 'challenge-spendAuth-strip-message-nuls',
         'challenge-spendAuth-personalization')
PRIMITIVE = {
    'bytes-pristine': (),
    'wrong-binding-base': ('literal-binding', 'role-binding-value-base'),
    'reduce-encoded-S': ('scalar-spendAuth-r', 'scalar-spendAuth-r-plus-one'),
    'strip-message': ('message-spendAuth-binary', 'challenge-spendAuth-strip-message-nuls'),
    'coupled-domain': ('literal-spendAuth', 'literal-binding', 'message-spendAuth-binary',
                       'challenge-spendAuth-personalization'),
}
BUNDLE_CASES = {'original': 'accepted', 'late-action': 'disagreement:spend:1',
                'binding': 'disagreement:binding', 'identity-rk': 'context:identity-rk'}
GATES = {'gate-pristine': (), 'omit-action': ('late-action',), 'omit-binding': ('binding',),
         'bypass-local': ('late-action', 'binding')}
SPEC_CASES = ('spec-pristine', 'spec-short-hash')


def bundle_requests(history):
    activation = json.loads(history.profile)['consensus']['activations']
    require(activation['nu6_3'] <= 428 < activation['nu7'], 'H428 NU6.3 deployment')
    source = history.original(428)
    raw = raw_block(source)
    bundle = history.bundles[428][-1]
    actions = bundle.source_spans['actions']
    job = action_receipts(source)[-1]['job']
    same({k: job[k] for k in bundle.job}, bundle.job, 'H428 complete owning job')
    require(len(actions) == 2 and bundle.job['txIndex'] == 2, 'H428 late Action prerequisites')
    for case in BUNDLE_CASES:
        changed = bytearray(raw)
        if case in ('late-action', 'binding'):
            lo, hi = actions[1]['signature'] if case == 'late-action' else bundle.source_spans['bindingSignature']
            value = int.from_bytes(raw[lo + 32:hi], 'little')
            require(hi == lo + 64 and value < primitive.R, 'original admitted signature')
            changed[lo + 32:hi] = primitive.le((value + 1) % primitive.R)
        elif case == 'identity-rk':
            for field in ('rk', 'signature'):
                lo, hi = actions[1][field]
                require(raw[lo:hi].hex() == bundle.observation['actions'][1][field], 'identity control site')
                changed[lo:hi] = bytes(hi - lo)
            # This primitive equation is true for every message, including the
            # new digest induced by changing rk. The plan must still reject it.
            require(primitive.verify('spendAuth', bytes(32), b'', bytes(64)), 'raw identity admission')
        yield wire({'id': case, 'raw': changed.hex(), 'job': {**job, 'rawSha256': hash_bytes(changed)}})


def observations(data):
    frozen = {row.id: row for row in primitive.vectors(data / 'primitive/issued')}
    rows = [frozen[key] for key in CASES]
    inputs = b''.join(row.request() for row in rows)
    for name, changes in PRIMITIVE.items():
        replies = []
        for row in rows:
            valid = (row.stage == 'valid') != (row.id in changes)
            msg, person = row.message, primitive.PERSON
            if name == 'strip-message':
                msg = msg.strip(b'\x00')
            if name == 'coupled-domain':
                person = b'Zcash_RedPallasX'
            digest = blake2b(row.signature[:32] + row.key + msg, person=person).digest()
            c = int.from_bytes(digest, 'little') % primitive.R
            replies.append(f'{row.id}\t{str(valid).lower()}\t{c}\n'.encode())
        yield name, inputs, b''.join(replies), changes
    # Observe the mathematical hash-to-scalar model itself. The unmodified
    # executable must still give the same *verdict* under the spec-only edit.
    for name in SPEC_CASES:
        replies, changed = [], []
        for row in rows:
            digest = primitive.digest(row.signature[:32], row.key, row.message)
            retained = digest if name == 'spec-pristine' else digest[:32]
            scalar = int.from_bytes(retained, 'little') % primitive.R
            line = row.reply('lean').rsplit(b'\t', 1)[0] + f'\t{scalar}\n'.encode()
            if line != row.reply('lean'):
                changed.append(row.id)
            replies.append(line)
        require(bool(changed) == (name == 'spec-short-hash'), 'distinguishing specification challenge')
        yield name, inputs, b''.join(replies), changed
    inputs = b''.join(bundle_requests(load(data / 'history')))
    for name, changes in GATES.items():
        expected = {**BUNDLE_CASES, **dict.fromkeys(changes, 'accepted')}
        yield name, inputs, ''.join(f'{key}\t{result}\n' for key, result in expected.items()).encode(), changes


def patch(text, old, new):
    require(text.count(old) == 1, f'not a unique mutation site: {old}')
    return text.replace(old, new)


def sources(name):
    if name in GATES:
        # For omission controls, compile the executable prefix on its own:
        # unlike the pristine build there is intentionally no refinement proof.
        paths = [BUNDLE, ROUTE] if name.startswith('omit-') else [ROUTE] if name == 'bypass-local' else []
        driver = DRIVER.read_text()
    else:
        paths = [SPEC, RELATION, EXEC, PROOFS] if name == 'coupled-domain' else [EXEC]
        driver = VECTORS.read_text().replace('import Zcash.Primitives.RedPallas\n',
                                            'import Zcash.Primitives.RedPallas.Exec\n')
        if name in SPEC_CASES:
            paths = [SPEC, RELATION, EXEC]
            driver = patch(driver, 'toString (challenge ', 'toString (challengeSpec ')
    modules = {path: (LEAN / path).read_text() for path in paths}
    if name == 'wrong-binding-base':
        modules[EXEC] = patch(modules[EXEC], 'role.base', '(if role == .binding then Pallas.valueBase else role.base)')
    elif name == 'reduce-encoded-S':
        modules[EXEC] = patch(modules[EXEC], 'signature 32 32', 'signature 32 32 % pallasR')
    elif name == 'strip-message':
        modules[EXEC] = patch(modules[EXEC], 'r ++ key ++ message',
                              'r ++ key ++ (if message[0]? == some 0 && message[message.size - 1]? == some 0 '
                              'then message.extract 1 (message.size - 1) else message)')
    elif name == 'coupled-domain':
        # The model and the implementation share this named parameter. Change
        # the explicit statement about it too: the *wrong* world still refines.
        for path in (SPEC, PROOFS):
            modules[path] = patch(modules[path], 'Zcash_RedPallasH', 'Zcash_RedPallasX')
    elif name == 'spec-short-hash':
        modules[SPEC] = patch(modules[SPEC], '.val 0 64 % pallasR', '.val 0 32 % pallasR')
    elif name.startswith('omit-'):
        prefix, mark, _ = modules[BUNDLE].partition('private theorem verifySpends_iff')
        require(mark, 'bundle executable boundary')
        if name == 'omit-action':
            prefix = patch(prefix, 'inputs.sighash.val inputs.actions', 'inputs.sighash.val (inputs.actions.take 1)')
        else:
            prefix = patch(prefix, 'if verify .binding inputs.bindingKey.toWireBytes inputs.sighash.val inputs.bindingSignature then',
                           'if true then')
        modules[BUNDLE] = prefix + 'end Zcash.Validation.Historical.RedPallas\n'
    elif name == 'bypass-local':
        modules[ROUTE] = patch(modules[ROUTE], 'match verifyInputs row.inputs with',
                               'match (Except.ok () : Except Failure Unit) with')
    return modules, driver


def delta(name):
    modules, driver = sources(name)
    originals = {path: (LEAN / path).read_text() for path in modules}
    # Record the full effective inputs by hash; a reviewer can reconstruct the
    # overlay without retaining copies of every unchanged module in the bundle.
    return {'driver': hash_bytes(driver.encode()), 'compiled': {str(p): hash_bytes(text.encode()) for p, text in modules.items()},
            'diff': ''.join(''.join(difflib.unified_diff(originals[p].splitlines(True), text.splitlines(True),
                                                        str(p), str(p))) for p, text in modules.items())}


def copy_inputs(built, root, modules, driver):
    """Use only the five-file groups in the actual import graph. Never let a
    pristine implementation, private artifact or IR shadow an edited module."""
    seen = set(modules)
    def visit(text):
        for edge in read_header(text).imports:
            if edge.module.partition('.')[0] not in PROJECT_MODULES:
                continue
            path = Path(*edge.module.split('.')).with_suffix('.lean')
            if path in seen:
                continue
            seen.add(path)
            visit(module_source(LEAN, edge.module).read_text())
            (root / path.parent).mkdir(parents=True, exist_ok=True)
            for part in module_files(path.with_suffix('.olean')).values():
                shutil.copyfile(built / part, root / part)
    visit(driver)
    for path, text in modules.items():
        (root / path.parent).mkdir(parents=True, exist_ok=True)
        visit(text)


def compile_case(name, request):
    modules, driver = sources(name)
    built = LEAN / '.lake/build/lib/lean'
    paths = [Path(p).resolve() for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    require([p for p in paths if (p / 'Zcash').exists()] == [built], 'run under the selected lake env')
    compiler = Path(shutil.which('lean')).resolve(strict=True)
    with TemporaryDirectory() as work:
        root = Path(work)
        env = {**os.environ, 'LEAN_PATH': os.pathsep.join(str(root if p == built else p) for p in paths)}
        env.pop('LEAN_SRC_PATH', None)
        copy_inputs(built, root, modules, driver)
        groups = {}
        def execute(*args, stdin=b''):
            return subprocess.run([compiler, *args], env=env, cwd=root, input=stdin, capture_output=True, timeout=120)
        for path, text in modules.items():
            (root / path).write_text(text)
            result = execute('-R', '.', '-o', str(path.with_suffix('.olean')), str(path))
            log = result.stdout + result.stderr
            require(result.returncode == 0, f'{name} {path}: {log[:1500]!r}')
            groups[str(path)] = {ext: identity(file) for ext, file in module_files(root / path.with_suffix('.olean')).items()}
        (root / 'Observe.lean').write_text(driver)
        result = execute('--run', 'Observe.lean', stdin=request)
        require(result.returncode == 0 and not result.stderr, f'{name} process failure: {(result.stdout + result.stderr)[:1500]!r}')
        return result.stdout, groups


def campaign(data, run=False):
    out = data / 'controls'
    if run:
        out.mkdir()
    result = {}
    def observe(name, request):
        if run:
            raw, groups = compile_case(name, request)
            (out / f'{name}.input').write_bytes(request)
            (out / f'{name}.output').write_bytes(raw)
            (out / f'{name}.json').write_bytes(wire({**delta(name), 'artifacts': groups}))
        recipe = primitive.frame((out / f'{name}.json').read_bytes())
        groups = recipe.pop('artifacts')
        same(recipe, delta(name), f'{name}: altered build recipe')
        expected = set(recipe['compiled'])
        require(set(groups) == expected, f'{name}: mutation artifact coverage')
        for path, parts in groups.items():
            require(set(parts) == module_files(Path(path).with_suffix('.olean')).keys(), f'{name}: partial build')
            for info in parts.values():
                require(set(info) == {'sha256', 'bytes'} and type(info['bytes']) is int and info['bytes'] > 0
                        and len(bytes.fromhex(info['sha256'])) == 32, f'{name}: bad artifact identity')
        require((out / f'{name}.input').read_bytes() == request, f'{name}: inputs')
        return (out / f'{name}.output').read_bytes()
    for name, request, expected, changes in observations(data):
        actual = observe(name, request)
        require(actual == expected, f'{name}: unexpected behavioral result {actual[:650]!r}')
        stage = 'model challenge' if name in SPEC_CASES else 'verdict'
        result[name] = {'stage': stage if changes else 'pristine', 'distinguishing': list(changes)}
    same(sorted(p.name for p in out.iterdir()), sorted(f'{key}.{suffix}' for key in result
         for suffix in ('input', 'output', 'json')), 'mutation evidence inventory')
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('run', 'verify'))
    parser.add_argument('data', type=Path)
    args = parser.parse_args()
    print(json.dumps(campaign(args.data.resolve(), args.mode == 'run'), sort_keys=True))
