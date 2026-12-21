"""Compile independent owned adapter faults, then replay the unchanged complete selection.

This never edits the selected adapter, dependency sources or the expected corpus.
Only behavioral differences at the exact intended calls count as kills.
"""
from __future__ import annotations

import argparse
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import modern_build as build
import modern_cargo as cargo
import modern_conformance as mc
from observations import sha256

SAPLING_SIG = 'let accepted = key.verify(&message, &signature.into()).is_ok();'
MUTATIONS = {
    'proof': ('shielded', [
        ('verify_proof(svk, &parsed, &input).is_ok()', 'true'),
        ('verify_proof(ovk, &parsed, &input).is_ok()', 'true'),
        ('proof.verify(&VK, &instances).is_ok()', 'true')]),
    'binding': ('shielded', [
        (SAPLING_SIG, 'let accepted = role == "binding" || key.verify(&message, &signature.into()).is_ok();'),
        ('key\n            .verify(&message, &RedSignature::<Binding>::from(signature))\n            .is_ok()', 'true')]),
    'stale': ('shielded', [(SAPLING_SIG, '''static FIRST: std::sync::OnceLock<[u8; 32]> = std::sync::OnceLock::new();
        let consumed = if role == "binding" { FIRST.get_or_init(|| message) } else { &message };
        let accepted = key.verify(consumed, &signature.into()).is_ok();''')]),
    'coordinate': ('state', [('(ValueBalance::from_transparent_amount(amount) + (-tx.nsm_value_balance()))?',
                              'ValueBalance::from_transparent_amount(amount)')]),
}


def overlay(root, dest):
    """One new dev build, four bin targets, no compiled artifacts from the reference run."""
    crate = dest / cargo.CRATE
    original = root / cargo.CRATE
    shutil.copytree(original / 'src', crate / 'src')
    shutil.copyfile(original / 'build.rs', crate / 'build.rs')
    shutil.copyfile(original / 'Cargo.lock', crate / 'Cargo.lock')
    (dest / '.cargo').mkdir()
    shutil.copyfile(root / '.cargo/config.toml', dest / '.cargo/config.toml')
    (dest / 'artifacts').mkdir()
    (dest / 'artifacts/modern-zebra').symlink_to(root / 'artifacts/modern-zebra', target_is_directory=True)
    (dest / 'decisions').mkdir()
    shutil.copyfile(root / 'decisions/modern-conformance.json', dest / 'decisions/modern-conformance.json')
    manifest = (original / 'Cargo.toml').read_text().replace('[package]', '[package]\nautobins = false')
    entry = (original / 'src/main.rs').read_text()
    for name, (module, changes) in MUTATIONS.items():
        source = (original / 'src' / (module + '.rs')).read_text()
        for before, after in changes:
            if source.count(before) != 1:
                raise ValueError(f'invalid mutation site: {name}')
            source = source.replace(before, after)
        (crate / 'src' / f'fault-{name}.rs').write_text(source)
        decl = f'mod {module};'
        (crate / 'src' / f'{name}.rs').write_text(entry.replace(decl, f'#[path = "fault-{name}.rs"]\n{decl}'))
        manifest += f'\n[[bin]]\nname = "{name}"\npath = "src/{name}.rs"\n'
    (crate / 'Cargo.toml').write_text(manifest)
    return {str(p.relative_to(crate)): sha256(p) for p in crate.rglob('*') if p.is_file()}


def assess(name, rows, observed):
    expected = list(mc.replies(rows))
    try:
        mc.compare(rows, (r for r, _ in rows), expected, observed)
    except ValueError as error:
        mismatch = str(error)
    else:
        raise ValueError(f'surviving mutation: {name}')
    # Require the *entire* mutation-specific delta and no other difference,
    # including no parse, revision, or early refusal substituted for a call.
    deltas = []
    for (request, _), good, bad in zip(rows, expected, observed, strict=True):
        result = good['result']
        if result.get('status') != 'ok':
            mc.require_equal(good, bad, 'nonapplicable result')
            continue
        if name == 'coordinate' and result.get('native_tx_nsm_delta'):
            good = deepcopy(good)
            before = result['balances'][6]
            parent = request['input']['balances'][6]
            good['result']['balances'][6] = parent
            deltas.append([request['id'], 'nsm', 6, before, parent])
        if request['op'] == 'shielded' and name != 'coordinate':
            for i, call in enumerate(result['calls']):
                role = call['role']
                applies = ((name == 'proof' and role.endswith('Proof')) or
                           (name == 'binding' and role == 'binding') or
                           (name == 'stale' and role == 'binding' and result['pool'] == 'sapling'))
                if applies and call['accepted'] is False:
                    good = deepcopy(good)
                    good['result']['calls'][i]['accepted'] = True
                    deltas.append([request['id'], result['pool'], role, call['index'], False, True])
        mc.require_equal(good, bad, f'{name}: exact mutation delta at {request["id"]}')
    if not deltas:
        raise ValueError(f'no applicable mutation witness: {name}')
    return dict(classification='behavioral kill', firstMismatch=mismatch, differences=deltas)


def reconsume(root, run, seal, output):
    report = json.loads((output / 'mutations.json').read_bytes())
    mc.require_equal(report['baseline'], seal, 'baseline receipt')
    mc.require_equal(report['requests'], sha256(run / 'requests.jsonl'), 'unchanged corpus')
    mc.require_equal(sorted(MUTATIONS), sorted(report['experiments']), 'experiment inventory')
    record = report['build']
    mc.require_equal(cargo.select(root, build.PIN, record['packages']), record['selection'], 'resolved packages')
    mc.require_equal(record['compilation'], cargo.events(output, record['configuration'], MUTATIONS), 'experiment build')
    rows = mc.checked_corpus(root)
    for name in MUTATIONS:
        actual = list(mc.frames(output / f'{name}.jsonl'))
        mc.require_equal(assess(name, rows, actual), report['experiments'][name]['effect'], name)
    return report


def run_all(root, run, seal, output):
    mc.readback(root, run, seal)
    rows = mc.checked_corpus(root)
    output.mkdir(parents=True, exist_ok=False)
    # An output below a checkout has its own Cargo ancestors. Compile from a
    # private working tree, so only the copied, authenticated config applies.
    with tempfile.TemporaryDirectory(prefix='modern-mutants-') as tmp:
        experiment = Path(tmp).resolve()
        changes = overlay(root, experiment)
        record = build.compile_bins(root, output, MUTATIONS, experiment)
    experiments = {}
    for name in MUTATIONS:
        binary = Path(record['compilation']['adapters'][name])
        path = output / f'{name}.jsonl'
        stamp = sha256(binary)
        with (run / 'requests.jsonl').open('rb') as sent, path.open('xb') as out, (output / f'{name}.log').open('xb') as err:
            subprocess.run([binary], stdin=sent, stdout=out, stderr=err, timeout=180, env={}, cwd=output, check=True)
        mc.require_equal(stamp, sha256(binary), 'unchanged experiment executable')
        effect = assess(name, rows, list(mc.frames(path)))
        experiments[name] = dict(effect=effect, binary=stamp, exit=0,
            architecture=subprocess.check_output(['/usr/bin/file', '-b', binary], text=True).strip())
        print(name, effect['classification'], effect['differences'], flush=True)
    mc.readback(root, run, seal)
    report = dict(baseline=seal, requests=sha256(run / 'requests.jsonl'), sourceFiles=changes,
                  build=record, experiments=experiments)
    (output / 'mutations.json').write_bytes(mc.encoded(report))
    reconsume(root, run, seal, output)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run', type=Path, required=True)
    parser.add_argument('--receipt-sha256', required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    run_all(mc.ROOT, args.run.resolve(), args.receipt_sha256, args.output.resolve())
