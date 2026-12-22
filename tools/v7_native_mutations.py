"""Genuine V7 primitive mutations, built and executed in isolated Rust copies.

The input cases contain independent expected primitive inventories. This module
never treats a build failure, a malformed request, or a changed receipt shape as
a successful cryptographic rejection. Evidence contains no local pathnames.
"""

import difflib
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from v7_digest_json import equal, load
from v7_action_observer import RECOVERY, stage_recovery


FAULTS = (
    ('sapling-common-message', 'sapling', 'output-only'),
    ('sapling-omit-binding', 'sapling-binding-index-zero-message', 'sapling'),
    ('disabled-action-signatures', 'coinbase-ironwood', 'orchard'),
    ('binding-balance-sign', 'coinbase-ironwood', 'ironwood'),
    ('wrong-circuit-revision', 'orchard', 'sapling'),
)


# Association faults take the other balance from the original combined case.
BALANCE_FAULTS = (
    ('sapling-balance-sign', 'sapling-positive-balance', 'sapling', 'sapling', 'sign', None),
    ('orchard-balance-sign-positive', 'orchard-positive-balance', 'orchard', 'orchard', 'sign', None),
    ('ironwood-balance-sign-negative', 'ironwood-negative-balance', 'ironwood', 'ironwood', 'sign', None),
    ('ironwood-balance-sign', 'ironwood-positive-balance', 'ironwood', 'ironwood', 'sign', None),
    ('sapling-balance-zero', 'sapling-positive-balance', 'sapling', 'sapling', 'zero', None),
    ('orchard-balance-zero-positive', 'orchard-positive-balance', 'orchard', 'orchard', 'zero', None),
    ('ironwood-balance-zero-negative', 'ironwood-negative-balance', 'ironwood', 'ironwood', 'zero', None),
    ('ironwood-balance-zero', 'ironwood-positive-balance', 'ironwood', 'ironwood', 'zero', None),
    ('sapling-balance-from-orchard', 'three-pool-nonzero', 'sapling', 'sapling', 'other', 'orchard'),
    ('orchard-balance-from-ironwood', 'three-pool-nonzero', 'orchard', 'orchard', 'other', 'ironwood'),
    ('ironwood-balance-from-sapling', 'three-pool-nonzero', 'ironwood', 'ironwood', 'other', 'sapling'),
)
FLAG_FAULTS = (
    ('orchard-flags-ignored', 'orchard-proof-flags-only', 'orchard', 'orchard', 'ignored'),
    ('orchard-flags-constant', 'orchard-proof-flags-only', 'orchard', 'orchard', 'constant'),
    ('orchard-flags-misinterpreted', 'orchard-proof-flags-only', 'ironwood', 'orchard', 'misinterpreted'),
    ('ironwood-flags-ignored', 'ironwood-proof-flags-only', 'ironwood', 'ironwood', 'ignored'),
    ('ironwood-flags-constant', 'ironwood-proof-flags-only', 'ironwood', 'ironwood', 'constant'),
    ('ironwood-flags-misinterpreted', 'ironwood-proof-flags-only', 'orchard', 'ironwood', 'misinterpreted'),
)
# Change one actual verification, not the receipt, transaction or circuit input.
SCHEME_FAULTS = (
    ('orchard-action-as-binding', 'orchard', 'ironwood', 'actionSignature', 0),
    ('orchard-binding-as-spendauth', 'orchard', 'ironwood', 'binding', None),
    ('ironwood-action-as-binding', 'ironwood', 'orchard', 'actionSignature', 0),
    ('ironwood-binding-as-spendauth', 'ironwood', 'orchard', 'binding', None),
)
SCHEMES = {ident: (pool, role, index) for ident, pool, _, role, index in SCHEME_FAULTS}
FAULTS += tuple((ident, witness, preserved) for ident, witness, preserved, *_ in
                BALANCE_FAULTS + FLAG_FAULTS + SCHEME_FAULTS)
BALANCE = {row[0]: row for row in BALANCE_FAULTS}
FLAGS = {row[0]: row for row in FLAG_FAULTS}
POOL_SELECTION = {
    'sapling': 'sapling', 'output-only': 'sapling',
    'sapling-binding-index-zero-message': 'sapling',
    'coinbase-ironwood': 'ironwood', 'orchard': 'orchard', 'ironwood': 'ironwood',
}


def _replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('mutation anchor is missing or ambiguous: ' + old[:100])
    return text.replace(old, new, 1)


def _wrong_scheme(ident, text):
    pool, role, index = SCHEMES[ident]
    test = 'ironwood' if pool == 'ironwood' else '!ironwood'
    if role == 'actionSignature':
        test += f' && index == {index}'
        variable, raw, original, swapped, indent = 'rk', 'rk_raw', 'SpendAuth', 'Binding', '        '
    else:
        variable, raw, original, swapped, indent = 'key', 'key_bytes', 'Binding', 'SpendAuth', '    '
    old = (f'let accepted = {variable}\n'
           f'{indent}    .verify(&message, &RedSignature::<{original}>::from(signature))\n'
           f'{indent}    .is_ok();')
    new = f'''let accepted = if {test} {{
{indent}    VerificationKey::<{swapped}>::try_from({raw}).map_err(|_| "invalid swapped key")?
{indent}        .verify(&message, &RedSignature::<{swapped}>::from(signature)).is_ok()
{indent}}} else {{
{indent}    {variable}.verify(&message, &RedSignature::<{original}>::from(signature)).is_ok()
{indent}}};'''
    return _replace_once(text, old, new)


def _mutate(ident, src, context=None):
    if ident == 'sapling-common-message':
        name = 'sapling.rs'
        text = src[name]
        text = _replace_once(text, '    let (svk, ovk) = keys()?;',
            '    let common = bundle.spends.first().map(|s| s.auth.message.as_str())\n'
            '        .unwrap_or(bundle.binding.message.as_str());\n'
            '    let (svk, ovk) = keys()?;')
        text = _replace_once(text, '            &spend.auth,',
            '            &Signature { message: common.to_owned(), signature: spend.auth.signature.clone() },')
        text = _replace_once(text, '        &bundle.binding,',
            '        &Signature { message: common.to_owned(), signature: bundle.binding.signature.clone() },')
    elif ident == 'sapling-omit-binding':
        name = 'sapling.rs'
        text = _replace_once(src[name],
            '    let accepted = key.verify(&message, &signature.into()).is_ok();',
            '    let accepted = role == "binding" || key.verify(&message, &signature.into()).is_ok();')
    elif ident == 'disabled-action-signatures':
        name = 'protocol.rs'
        text = _replace_once(src[name],
            '    for (index, (rk, rk_raw)) in keys.into_iter().enumerate() {',
            '    for (index, (rk, rk_raw)) in keys.into_iter().enumerate() {\n'
            '        if !flags.spends_enabled() { continue; }')
    elif ident == 'binding-balance-sign':
        name = 'protocol.rs'
        text = _replace_once(src[name],
            '    let key_bytes = (sum - *VALUE_BASE * value).to_bytes();',
            '    let key_bytes = (sum + *VALUE_BASE * value).to_bytes();')
    elif ident == 'wrong-circuit-revision':
        name = 'protocol.rs'
        text = _replace_once(src[name],
            'VerifyingKey::build(OrchardCircuitVersion::PostNu6_3)',
            'VerifyingKey::build(OrchardCircuitVersion::FixedPostNu6_2)')
    elif ident in SCHEMES:
        name = 'protocol.rs'
        text = _wrong_scheme(ident, src[name])
    elif ident in BALANCE:
        _, _, _, pool, kind, _ = BALANCE[ident]
        name = 'sapling.rs' if pool == 'sapling' else 'protocol.rs'
        text = src[name]
        if kind == 'sign':
            old = ('sum - VALUE_COMMITMENT_VALUE_GENERATOR * balance' if pool == 'sapling'
                   else 'sum - *VALUE_BASE * value')
            text = _replace_once(text, old, old.replace('sum -', 'sum +'))
        else:
            value = ('0i64' if kind == 'zero' else
                     'std::env::var("V7_OTHER_BALANCE").unwrap().parse::<i64>().unwrap()')
            anchor = ('    let magnitude = jubjub::Scalar::from(bundle.balance.unsigned_abs());'
                      if pool == 'sapling' else
                      '    let magnitude = pallas::Scalar::from(bundle.balance.unsigned_abs());')
            scalar = 'jubjub' if pool == 'sapling' else 'pallas'
            text = _replace_once(text, anchor,
                '    let mutant_balance = ' + value + ';\n'
                '    let magnitude = ' + scalar + '::Scalar::from(mutant_balance.unsigned_abs());')
            old_sign = 'bundle.balance.is_negative()' if pool == 'sapling' else 'bundle.balance < 0'
            new_sign = 'mutant_balance.is_negative()' if pool == 'sapling' else 'mutant_balance < 0'
            text = _replace_once(text, old_sign, new_sign)
    elif ident in FLAGS:
        if context is None:
            raise ValueError(ident + ': missing flag context')
        _, _, _, pool, kind = FLAGS[ident]
        original, changed = context['originalFlags'], context['witnessFlags']
        mask = original ^ changed
        if not mask:
            raise ValueError(ident + ': flag witness does not differ from healthy control')
        if kind == 'ignored':
            bit = mask & -mask
            expression = f'(bundle.flags & !{bit}u8) | {original & bit}u8'
        elif kind == 'constant':
            expression = f'{original}u8'
        else:
            expression = f'bundle.flags ^ {mask}u8'
        applies = 'ironwood' if pool == 'ironwood' else '!ironwood'
        name = 'protocol.rs'
        text = _replace_once(src[name],
            'Flags::from_byte(bundle.flags, version)',
            f'Flags::from_byte(if {applies} {{ {expression} }} else {{ bundle.flags }}, version)')
    else:
        raise ValueError('unknown fault ' + ident)
    return name, text


def _exchange(binary, requests, other_balance=None):
    data = ''.join(json.dumps(q, separators=(',', ':')) + '\n' for q in requests)
    env = os.environ.copy()
    if other_balance is not None:
        env['V7_OTHER_BALANCE'] = str(other_balance)
    proc = subprocess.run([str(binary)], input=data, text=True, capture_output=True, timeout=600, env=env)
    if proc.returncode:
        raise RuntimeError('native execution failed: exit ' + str(proc.returncode))
    lines = proc.stdout.splitlines()
    if len(lines) != len(requests):
        raise RuntimeError('native execution returned wrong number of responses')
    try:
        replies = [json.loads(line) for line in lines]
    except json.JSONDecodeError as exc:
        raise RuntimeError('native execution returned invalid JSON') from exc
    if any('error' in reply for reply in replies):
        raise RuntimeError('native returned an operational or representation error: ' +
                           json.dumps([r.get('error') for r in replies]))
    return replies


def _plan(row, pool):
    plans = [p for p in row['native'] if p['request']['pool'] == pool]
    if len(plans) != 1:
        raise ValueError(row['id'] + ': expected exactly one ' + pool + ' plan')
    return plans[0]


def select(target, ident):
    """Return the exact independently expected native job for this fault and case."""
    if ident in BALANCE:
        _, witness, preserved, pool, _, _ = BALANCE[ident]
        if target['id'] not in (witness, preserved):
            raise ValueError(ident + ': unexpected target ' + target['id'])
    elif ident in FLAGS:
        _, witness, preserved, pool, _ = FLAGS[ident]
        if target['id'] == preserved and preserved != pool:
            pool = preserved
        elif target['id'] not in (witness, preserved):
            raise ValueError(ident + ': unexpected target ' + target['id'])
    else:
        matching = [f for f in FAULTS if f[0] == ident]
        if len(matching) != 1 or target['id'] not in matching[0][1:]:
            raise ValueError(ident + ': unexpected target ' + target['id'])
        pool = POOL_SELECTION[target['id']]
    return _plan(target, pool)


def _call(reply, role, index):
    matches = [c for c in reply['calls'] if c['role'] == role and c['index'] == index]
    if len(matches) != 1:
        raise AssertionError('missing or duplicate ' + role + ' receipt')
    return matches[0]


def _except_calls(reply, roles):
    return [c for c in reply['calls'] if c['role'] not in roles]


def _kill(ident, before, after):
    if before['request'] != after.get('request'):
        raise AssertionError(ident + ': mutant changed request or failed to execute')
    if ident in SCHEMES:
        pool, role, index = SCHEMES[ident]
        target = _call(before, role, index)
        changed = [dict(call, accepted=False) if call is target else call for call in before['calls']]
        if not (before['request']['pool'] == pool and _call(before, 'aggregateProof', None)['accepted'] and
                all(c['accepted'] is True for c in before['calls']) and equal(after, dict(before, calls=changed))):
            raise AssertionError(ident + ': expected only the swapped RedPallas verifier to reject')
        correct, swapped = ('SpendAuth', 'Binding') if role == 'actionSignature' else ('Binding', 'SpendAuth')
        return dict(pool=pool, stage=role, index=index, baseline=True, mutant=False,
                    expectedVerifier=correct, mutantVerifier=swapped)
    if ident == 'sapling-common-message':
        first = _call(before, 'spendSignature', 0)
        late = _call(before, 'spendSignature', 1)
        mutated_first = _call(after, 'spendSignature', 0)
        mutated_late = _call(after, 'spendSignature', 1)
        if not (first['accepted'] and late['accepted'] and mutated_first == first and
                not mutated_late['accepted'] and
                mutated_late['args']['message'] == first['args']['message'] and
                late['args']['message'] != first['args']['message'] and
                _except_calls(before, {'spendSignature', 'binding'}) ==
                _except_calls(after, {'spendSignature', 'binding'}) and
                before['derived'] == after['derived']):
            raise AssertionError(ident + ': late per-site signature was not separated')
        return {'stage': 'spendSignature', 'index': 1, 'baseline': True, 'mutant': False}
    if ident == 'sapling-omit-binding':
        b = _call(before, 'binding', None)
        m = _call(after, 'binding', None)
        if not (not b['accepted'] and m['accepted'] and b['args'] == m['args'] and
                before['derived'] == after['derived'] and
                _except_calls(before, {'binding'}) == _except_calls(after, {'binding'})):
            raise AssertionError(ident + ': invalid binding was not accepted by the omission')
        return {'stage': 'binding', 'index': None, 'baseline': False, 'mutant': True}
    if ident == 'disabled-action-signatures':
        actions = [c for c in before['calls'] if c['role'] == 'actionSignature']
        if not (len(actions) >= 2 and all(c['accepted'] for c in actions) and
                not any(c['role'] == 'actionSignature' for c in after['calls']) and
                _except_calls(before, {'actionSignature'}) == after['calls'] and
                before['derived'] == after['derived']):
            raise AssertionError(ident + ': disabled Action signatures were not omitted')
        return {'stage': 'actionSignature', 'baselineCount': len(actions), 'mutantCount': 0}
    if ident == 'binding-balance-sign':
        b, m = _call(before, 'binding', None), _call(after, 'binding', None)
        if not (before['request']['bundle']['balance'] != 0 and b['accepted'] and not m['accepted'] and
                b['args']['key'] != m['args']['key'] and before['derived'] != after['derived'] and
                b['args']['message'] == m['args']['message'] and
                b['args']['signature'] == m['args']['signature'] and
                _except_calls(before, {'binding'}) == _except_calls(after, {'binding'})):
            raise AssertionError(ident + ': signed binding balance was not separated')
        return {'stage': 'binding', 'index': None, 'baseline': True, 'mutant': False}
    if ident == 'wrong-circuit-revision':
        b, m = _call(before, 'aggregateProof', None), _call(after, 'aggregateProof', None)
        if not (b['accepted'] and not m['accepted'] and b['args'] == m['args'] and
                before['derived'] == after['derived'] and
                _except_calls(before, {'aggregateProof'}) == _except_calls(after, {'aggregateProof'})):
            raise AssertionError(ident + ': old key did not reject only the aggregate proof')
        return {'stage': 'aggregateProof', 'index': None, 'baseline': True, 'mutant': False}
    if ident in BALANCE:
        b, m = _call(before, 'binding', None), _call(after, 'binding', None)
        if not (before['request']['bundle']['balance'] != 0 and b['accepted'] and not m['accepted'] and
                b['args']['key'] != m['args']['key'] and before['derived'] != after['derived'] and
                b['args']['message'] == m['args']['message'] and
                b['args']['signature'] == m['args']['signature'] and
                _except_calls(before, {'binding'}) == _except_calls(after, {'binding'}) and
                all(c['accepted'] for c in before['calls'])):
            raise AssertionError(ident + ': nonzero balance did not isolate binding verification')
        return {'stage': 'binding', 'index': None, 'baseline': True, 'mutant': False}
    if ident in FLAGS:
        b, m = _call(before, 'aggregateProof', None), _call(after, 'aggregateProof', None)
        other = _except_calls(before, {'aggregateProof'})
        if not (not b['accepted'] and m['accepted'] and
                b['args']['proof'] == m['args']['proof'] and
                b['args']['instances'] != m['args']['instances'] and
                before['derived'] == after['derived'] and
                other == _except_calls(after, {'aggregateProof'}) and
                other and all(c['accepted'] for c in other)):
            raise AssertionError(ident + ': flag fault did not isolate aggregate proof verification')
        return {'stage': 'aggregateProof', 'index': None, 'baseline': False, 'mutant': True}
    raise ValueError('unknown fault ' + ident)


def _build(root, work, ident, source_name, mutant):
    source = root / 'crates' / 'shielded-native'
    clone = work / ident
    shutil.copytree(source, clone, ignore=shutil.ignore_patterns('target', '.git'))
    (clone / 'src' / source_name).write_text(mutant)
    env = os.environ.copy()
    # Cargo fingerprints the distinct source root; require a newly compiled
    # executable below rather than accepting a cached executable as evidence.
    env['CARGO_TARGET_DIR'] = str(work / 'target')
    cmd = ['cargo', 'build', '--offline', '--locked', '--message-format=json',
           '--manifest-path', str(clone / 'Cargo.toml')]
    proc = subprocess.run(cmd, text=True, capture_output=True, env=env, timeout=1200)
    if proc.returncode:
        raise RuntimeError(ident + ': isolated offline build failed\n' + proc.stderr[-6000:])
    artifacts = [json.loads(line) for line in proc.stdout.splitlines() if line.startswith('{')]
    bins = [a for a in artifacts if a.get('reason') == 'compiler-artifact' and
            a.get('target', {}).get('name') == 'shielded-native' and a.get('executable')]
    if len(bins) != 1 or bins[0].get('fresh'):
        raise RuntimeError(ident + ': no newly built isolated native executable')
    binary = clone / 'mutant-native'
    shutil.copy2(bins[0]['executable'], binary)
    return binary


def _inputs(cases):
    by_id = {row['id']: row for row in cases}
    if len(by_id) != len(cases):
        raise ValueError('duplicate case id')
    return by_id


def _context(ident, by_id):
    if ident not in FLAGS:
        return None
    _, witness, _, pool, _ = FLAGS[ident]
    return {'originalFlags': _plan(by_id[pool], pool)['request']['bundle']['flags'],
            'witnessFlags': select(by_id[witness], ident)['request']['bundle']['flags']}


def _auxiliary(ident, target):
    if ident not in BALANCE or BALANCE[ident][4] != 'other':
        return None
    _, witness, _, pool, _, other = BALANCE[ident]
    if target['id'] == witness:
        source = _plan(target, other)['request']['bundle']['balance']
        own = _plan(target, pool)['request']['bundle']['balance']
        if not source or not own or source == own:
            raise ValueError(ident + ': original balances must be distinct and nonzero')
        return {'sourceCase': witness, 'sourcePool': other, 'balance': source}
    # The preserved single-pool case has no occurrence of the other pool.
    if any(p['request']['pool'] == other for p in target['native']):
        raise ValueError(ident + ': preserved case unexpectedly contains other pool')
    return {'sourceCase': target['id'], 'sourcePool': other, 'balance': 0, 'absent': True}


def _edit(ident, source, by_id):
    filename, mutant = _mutate(ident, source, _context(ident, by_id))
    diff = ''.join(difflib.unified_diff(source[filename].splitlines(keepends=True),
                   mutant.splitlines(keepends=True), fromfile='a/src/' + filename,
                   tofile='b/src/' + filename))
    return filename, mutant, diff


def _rationale(ident):
    if ident in SCHEMES:
        return ('Only the signature verifier base changes at the selected role. The same bytes must fail '
                'there, preserving the proof, every other signature, and the other pool control.')
    if ident in BALANCE:
        return ('The unchanged, nonzero original and signatures pass normally; the altered '
                'balance derivation changes only the binding key and makes its signature fail.')
    if ident in FLAGS:
        return ('The original request has valid signatures but a proof for different flags; '
                'the flag fault changes the proof statement and incorrectly accepts that proof.')
    return {
        'sapling-common-message': 'A shared message breaks the second per-site spend signature.',
        'sapling-omit-binding': 'Omitting binding verification accepts the invalid binding signature.',
        'disabled-action-signatures': 'Disabled spends still require every Action signature.',
        'binding-balance-sign': 'The nonzero signed balance changes the binding key.',
        'wrong-circuit-revision': 'The old circuit key rejects the valid aggregate proof.',
    }[ident]


def _commands(ident):
    # ROOT is this source checkout, EVIDENCE is this mutant JSON, WORK is empty.
    return {
        'build': ('cp -R "$ROOT/crates/shielded-native" "$WORK/crate" && '
                  'rm -rf "$WORK/crate/target" && '
                  f'mkdir -p "$WORK/{RECOVERY.parent}" && '
                  f'cp "$ROOT/crates/{RECOVERY}" "$WORK/{RECOVERY}" && '
                  'jq -r .mutation "$EVIDENCE" | (cd "$WORK/crate" && git apply -) && '
                  'CARGO_TARGET_DIR="$WORK/target" cargo build --offline --locked --message-format=json '
                  '--manifest-path "$WORK/crate/Cargo.toml"'),
        'witness': ('jq -c .witnessTrace.expected.request "$EVIDENCE" | '
                    'env V7_OTHER_BALANCE="$(jq -r \'.witnessAuxiliary.balance // 0\' "$EVIDENCE")" '
                    '"$WORK/target/debug/shielded-native"'),
        'preserved': ('jq -c .preservedTrace.expected.request "$EVIDENCE" | '
                      'env V7_OTHER_BALANCE="$(jq -r \'.preservedAuxiliary.balance // 0\' "$EVIDENCE")" '
                      '"$WORK/target/debug/shielded-native"'),
    }


def run(root: Path, output: Path, cases: list[dict], native: Path) -> list[dict]:
    root, output, native = Path(root).resolve(), Path(output).resolve(), Path(native).resolve()
    output.mkdir(parents=True, exist_ok=True)
    by_id = _inputs(cases)
    source_root = root / 'crates' / 'shielded-native'
    source = {name: (source_root / 'src' / name).read_text() for name in ('sapling.rs', 'protocol.rs')}
    hashes = {name: hashlib.sha256((source_root / name).read_bytes()).hexdigest()
              for name in ('Cargo.toml', 'Cargo.lock')}
    plans = {}
    for ident, witness, preserved in FAULTS:
        for label in (witness, preserved):
            job = select(by_id[label], ident)
            plans[(label, job['request']['pool'])] = job
    keys = list(plans)
    observed = _exchange(native, [plans[key]['request'] for key in keys])
    baseline = dict(zip(keys, observed, strict=True))
    for key in keys:
        if baseline[key] != plans[key]:
            raise AssertionError(str(key) + ': production does not match independent expected inventory')
    # Resolve the full selection before compiling any overlay. A missing
    # location is a harness failure, not a verifier refusal.
    edits = {ident: _edit(ident, source, by_id) for ident, _, _ in FAULTS}
    results = []
    with tempfile.TemporaryDirectory(prefix='v7-native-mutations-') as tmp:
        work = Path(tmp)
        recovery_hash = stage_recovery(root, work)
        for ident, witness, preserved in FAULTS:
            witness_job, control_job = select(by_id[witness], ident), select(by_id[preserved], ident)
            witness_key = (witness, witness_job['request']['pool'])
            control_key = (preserved, control_job['request']['pool'])
            witness_aux, control_aux = _auxiliary(ident, by_id[witness]), _auxiliary(ident, by_id[preserved])
            filename, mutant, diff = edits[ident]
            binary = _build(root, work, ident, filename, mutant)
            changed, = _exchange(binary, [witness_job['request']],
                                 witness_aux['balance'] if witness_aux else None)
            control, = _exchange(binary, [control_job['request']],
                                 control_aux['balance'] if control_aux else None)
            if control != baseline[control_key]:
                raise AssertionError(ident + ': preserved control changed')
            kill = _kill(ident, baseline[witness_key], changed)
            evidence = {'id': ident, 'witness': witness, 'preserved': preserved,
                        'stage': kill, 'rationale': _rationale(ident), 'commands': _commands(ident),
                        'witnessAuxiliary': witness_aux, 'preservedAuxiliary': control_aux,
                        'build': {'mode': 'cargo build --offline --locked', 'exitCode': 0, 'fresh': True,
                        'manifestSha256': hashes['Cargo.toml'], 'lockSha256': hashes['Cargo.lock'],
                        'sharedRecoverySha256': recovery_hash,
                        'originalSourceSha256': hashlib.sha256(source[filename].encode()).hexdigest(),
                        'mutantSourceSha256': hashlib.sha256(mutant.encode()).hexdigest(),
                        'mutantBinarySha256': hashlib.sha256(binary.read_bytes()).hexdigest()},
                        'run': {'witnessExitCode': 0, 'preservedExitCode': 0},
                        'mutation': diff,
                        'witnessTrace': {'expected': witness_job,
                                         'production': baseline[witness_key], 'mutant': changed},
                        'preservedTrace': {'expected': control_job,
                                           'production': baseline[control_key], 'mutant': control}}
            (output / (ident + '.json')).write_text(json.dumps(evidence, sort_keys=True, indent=2) + '\n')
            results.append({'id': ident, 'witness': witness, 'preserved': preserved,
                            'stage': kill, 'evidence': ident + '.json'})
    (output / 'index.json').write_text(json.dumps(results, sort_keys=True, indent=2) + '\n')
    return results


def verify(root: Path, directory: Path, targets: list[dict]) -> list[dict]:
    """Reconstruct edits and recheck all retained traces without executing a mutant."""
    root, directory = Path(root), Path(directory)
    by_id = _inputs(targets)
    source_root = root / 'crates' / 'shielded-native'
    source = {name: (source_root / 'src' / name).read_text() for name in ('sapling.rs', 'protocol.rs')}
    hashes = {name: hashlib.sha256((source_root / name).read_bytes()).hexdigest()
              for name in ('Cargo.toml', 'Cargo.lock')}
    recovery_hash = hashlib.sha256((root / 'crates' / RECOVERY).read_bytes()).hexdigest()
    index = load(directory / 'index.json')
    if len(index) != len(FAULTS):
        raise ValueError('native mutation index has wrong length')
    for item, (ident, witness, preserved) in zip(index, FAULTS, strict=True):
        evidence = load(directory / (ident + '.json'))
        filename, mutant, diff = _edit(ident, source, by_id)
        build = evidence['build']
        expected_build = {'mode': 'cargo build --offline --locked', 'exitCode': 0, 'fresh': True,
                          'manifestSha256': hashes['Cargo.toml'], 'lockSha256': hashes['Cargo.lock'],
                          'sharedRecoverySha256': recovery_hash,
                          'originalSourceSha256': hashlib.sha256(source[filename].encode()).hexdigest(),
                          'mutantSourceSha256': hashlib.sha256(mutant.encode()).hexdigest()}
        if (any(build.get(k) != v for k, v in expected_build.items()) or
                len(build.get('mutantBinarySha256', '')) != 64 or
                any(c not in '0123456789abcdef' for c in build['mutantBinarySha256']) or
                evidence['mutation'] != diff or evidence['commands'] != _commands(ident) or
                evidence['rationale'] != _rationale(ident) or
                evidence['run'] != {'witnessExitCode': 0, 'preservedExitCode': 0} or
                (evidence['id'], evidence['witness'], evidence['preserved']) != (ident, witness, preserved)):
            raise ValueError(ident + ': mutation metadata mismatch')
        for label, trace_name, auxiliary_name in ((witness, 'witnessTrace', 'witnessAuxiliary'),
                                                  (preserved, 'preservedTrace', 'preservedAuxiliary')):
            expected = select(by_id[label], ident)
            trace = evidence[trace_name]
            if (not equal(trace['expected'], expected) or not equal(trace['production'], expected) or
                    not equal(evidence[auxiliary_name], _auxiliary(ident, by_id[label]))):
                raise ValueError(ident + ': trace or balance source mismatch')
        if not equal(evidence['preservedTrace']['mutant'], evidence['preservedTrace']['expected']):
            raise ValueError(ident + ': preserved control changed')
        kill = _kill(ident, evidence['witnessTrace']['expected'], evidence['witnessTrace']['mutant'])
        expected_item = {'id': ident, 'witness': witness, 'preserved': preserved,
                         'stage': kill, 'evidence': ident + '.json'}
        if not equal(evidence['stage'], kill) or not equal(item, expected_item):
            raise ValueError(ident + ': index or failure stage mismatch')
    return index
