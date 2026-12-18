"""Genuine V7 primitive mutations, built and executed in isolated Rust copies.

The input cases contain independent expected primitive inventories. This module
never treats a build failure, a malformed request, or a changed receipt shape as
a successful cryptographic rejection. Evidence contains no local pathnames.
"""

from copy import deepcopy
import difflib
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


FAULTS = (
    ('sapling-common-message', 'sapling', 'output-only'),
    ('sapling-omit-binding', 'sapling-binding-index-zero-message', 'sapling'),
    ('disabled-action-signatures', 'coinbase-ironwood', 'orchard'),
    ('binding-balance-sign', 'coinbase-ironwood', 'ironwood'),
    ('wrong-circuit-revision', 'orchard', 'sapling'),
)


def _replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('mutation anchor is missing or ambiguous: ' + old[:100])
    return text.replace(old, new, 1)


def _mutate(ident, src):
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
    else:
        raise ValueError('unknown fault ' + ident)
    return name, text


def _request(plan):
    return {'scope': {}, **{key: deepcopy(plan[key]) for key in ('pool', 'revision', 'bundle')}}


def _exchange(binary, requests):
    data = ''.join(json.dumps(q, separators=(',', ':')) + '\n' for q in requests)
    proc = subprocess.run([str(binary)], input=data, text=True, capture_output=True, timeout=600)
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


def _expected(plan):
    calls = plan['calls']
    if not calls or calls[-1]['role'] != 'binding':
        raise ValueError('independent inventory lacks terminal binding')
    return {'request': _request(plan), 'derived': calls[-1]['args']['key'], 'calls': calls}


def _plan(row, pool):
    plans = [p for p in row['native'] if p['pool'] == pool]
    if len(plans) != 1:
        raise ValueError(row['id'] + ': expected exactly one ' + pool + ' plan')
    return plans[0]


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


def run(root: Path, output: Path, cases: list[dict], native: Path) -> list[dict]:
    root, output, native = Path(root).resolve(), Path(output).resolve(), Path(native).resolve()
    output.mkdir(parents=True, exist_ok=True)
    by_id = {row['id']: row for row in cases}
    if len(by_id) != len(cases):
        raise ValueError('duplicate case id')
    selections = {
        'sapling': ('sapling', 'sapling'),
        'output-only': ('output-only', 'sapling'),
        'sapling-binding-index-zero-message': ('sapling-binding-index-zero-message', 'sapling'),
        'coinbase-ironwood': ('coinbase-ironwood', 'ironwood'),
        'orchard': ('orchard', 'orchard'),
        'ironwood': ('ironwood', 'ironwood'),
    }
    plans = {label: _plan(by_id[row], pool) for label, (row, pool) in selections.items()}
    labels = list(plans)
    observed = _exchange(native, [_request(plans[label]) for label in labels])
    baseline = dict(zip(labels, observed, strict=True))
    for label in labels:
        if baseline[label] != _expected(plans[label]):
            raise AssertionError(label + ': production does not match independent expected inventory')
    source_root = root / 'crates' / 'shielded-native'
    source = {name: (source_root / 'src' / name).read_text() for name in ('sapling.rs', 'protocol.rs')}
    hashes = {name: hashlib.sha256((source_root / name).read_bytes()).hexdigest()
              for name in ('Cargo.toml', 'Cargo.lock')}
    results = []
    with tempfile.TemporaryDirectory(prefix='v7-native-mutations-') as tmp:
        work = Path(tmp)
        for ident, witness, preserved in FAULTS:
            filename, mutant = _mutate(ident, source)
            binary = _build(root, work, ident, filename, mutant)
            changed, control = _exchange(binary, [_request(plans[witness]), _request(plans[preserved])])
            if control != baseline[preserved]:
                raise AssertionError(ident + ': preserved control changed')
            kill = _kill(ident, baseline[witness], changed)
            diff = ''.join(difflib.unified_diff(source[filename].splitlines(keepends=True),
                            mutant.splitlines(keepends=True), fromfile='a/src/' + filename,
                            tofile='b/src/' + filename))
            evidence = {'id': ident, 'witness': witness, 'preserved': preserved,
                        'stage': kill, 'build': {'mode': 'cargo build --offline --locked',
                        'manifestSha256': hashes['Cargo.toml'], 'lockSha256': hashes['Cargo.lock'],
                        'originalSourceSha256': hashlib.sha256(source[filename].encode()).hexdigest(),
                        'mutantSourceSha256': hashlib.sha256(mutant.encode()).hexdigest(),
                        'mutantBinarySha256': hashlib.sha256(binary.read_bytes()).hexdigest()},
                        'mutation': diff,
                        'witnessTrace': {'expected': _expected(plans[witness]),
                                         'production': baseline[witness], 'mutant': changed},
                        'preservedTrace': {'expected': _expected(plans[preserved]),
                                           'production': baseline[preserved], 'mutant': control}}
            (output / (ident + '.json')).write_text(json.dumps(evidence, sort_keys=True, indent=2) + '\n')
            results.append({'id': ident, 'witness': witness, 'preserved': preserved,
                            'stage': kill, 'evidence': ident + '.json'})
    (output / 'index.json').write_text(json.dumps(results, sort_keys=True, indent=2) + '\n')
    return results
