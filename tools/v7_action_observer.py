"""Observe the pinned Orchard verifier's actual Halo2 instance arguments."""
from __future__ import annotations

import difflib
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tomllib

import orchard_action_reference as action


# recovery.rs imports this sibling by relative path. Preserve the same layout
# for the observer and every isolated Cargo mutant, outside the real checkout.
RECOVERY = Path('offline-native/src/historical/ironwood_recovery.rs')


def stage_recovery(root, workspace):
    target = workspace / RECOVERY
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(root / 'crates' / RECOVERY, target)
    return _hash(target.read_bytes())


_PREFIX = 'V7_ACTION_ROWS:'
_MARKER = '''        let mut transcript = Blake2bRead::init(&self.0[..]);
        plonk::verify_proof(&vk.params, &vk.vk, strategy, &instances, &mut transcript)'''
_INJECTION = '''        let mut transcript = Blake2bRead::init(&self.0[..]);
        {
            use alloc::string::String;
            use ff::PrimeField as _;
            use std::eprintln;
            let rows: Vec<String> = instances.iter().map(|instance| {
                instance[0].iter().map(|field| {
                    field.to_repr().as_ref().iter().map(|b| format!("{:02x}", b)).collect::<String>()
                }).collect::<Vec<_>>().join(",")
            }).collect();
            eprintln!("V7_ACTION_ROWS:{}", rows.join(";"));
        }
        plonk::verify_proof(&vk.params, &vk.vk, strategy, &instances, &mut transcript)'''


def _hash(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _json(path: Path, value) -> None:
    path.write_text(json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n')


def _run(args, *, cwd=None, input=None, env=None):
    p = subprocess.run(args, cwd=cwd, input=input, text=True, capture_output=True, env=env)
    if p.returncode:
        raise RuntimeError(f'{args[0]} failed ({p.returncode}): {p.stderr[-12000:]}')
    return p


def _independent_rows(bundle):
    anchor = action._base(bytes.fromhex(bundle['anchor']), 'anchor')
    flags = bundle['flags']
    rows = []
    for item in bundle['actions']:
        cv = action._point(bytes.fromhex(item['cv']), 'cv', identity=True)
        rk = action._point(bytes.fromhex(item['rk']), 'rk')
        values = (anchor, *(cv or (0, 0)), action._base(bytes.fromhex(item['nf']), 'nf'),
                  *rk, action._base(bytes.fromhex(item['cmx']), 'cmx'),
                  flags & 1, (flags >> 1) & 1, 1 - ((flags >> 2) & 1))
        rows.append([action._field_hex(x) for x in values])
    return rows


def _run_exchange(binary: Path, requests):
    payload = ''.join(json.dumps(q, separators=(',', ':')) + '\n' for q in requests)
    result = _run([str(binary)], input=payload)
    replies = [json.loads(line) for line in result.stdout.splitlines()]
    if len(replies) != len(requests):
        raise ValueError('native reply count differs from request count')
    return replies, result.stderr


def observe(root: Path, output: Path, cases: list[dict], native: Path) -> dict:
    root, output, native = Path(root).resolve(), Path(output).resolve(), Path(native)
    if not native.is_absolute() or not native.is_file():
        raise ValueError('native must be an absolute path to the executable')
    output.mkdir(parents=True, exist_ok=True)
    crate = root / 'crates/shielded-native'
    lock_bytes = (crate / 'Cargo.lock').read_bytes()
    locked = tomllib.loads(lock_bytes.decode())
    orchard = [p for p in locked['package'] if p['name'] == 'orchard']
    if len(orchard) != 1 or orchard[0]['version'] != '0.16.0' or not orchard[0].get('checksum'):
        raise ValueError('expected exactly one locked registry orchard 0.16.0')

    plans = []
    for case in cases:
        for evidence in case['native']:
            plan = evidence['request']
            if plan['pool'] not in ('orchard', 'ironwood'):
                continue
            proofs = [c for c in evidence['calls'] if c['role'] == 'aggregateProof']
            if len(proofs) != 1:
                raise ValueError('Action case must contain exactly one aggregate proof')
            rows = _independent_rows(plan['bundle'])
            if rows != proofs[0]['args']['instances']:
                raise ValueError(f"{case['id']}: independent rows differ from case expectation")
            plans.append({'id': case['id'], 'pool': plan['pool'], 'request': plan,
                          'expectedRows': rows, 'expectedCalls': evidence['calls']})
    if not plans:
        raise ValueError('no genuine Action cases supplied')
    requests = [p['request'] for p in plans]
    _json(output / 'input.json', plans)
    (output / 'original-Cargo.lock').write_bytes(lock_bytes)

    # Cargo's own locked resolution locates the actual source used by the native crate.
    metadata = json.loads(_run(['cargo', 'metadata', '--offline', '--locked', '--format-version', '1'], cwd=crate).stdout)
    matches = [p for p in metadata['packages'] if p['name'] == 'orchard' and p['version'] == '0.16.0']
    if len(matches) != 1 or matches[0]['source'] != orchard[0]['source']:
        raise ValueError('locked Orchard source differs from Cargo metadata')
    source = Path(matches[0]['manifest_path']).parent
    cargo_home = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo'))
    archives = list((cargo_home / 'registry/cache').glob('*/orchard-0.16.0.crate'))
    archives = [p for p in archives if _hash(p.read_bytes()) == orchard[0]['checksum']]
    if len(archives) != 1:
        raise ValueError('missing or ambiguous checksum-matching Orchard crate archive')
    archive = archives[0]

    workspace = output / 'instrumented'
    workspace.mkdir()
    package = workspace / 'orchard'
    package.mkdir()
    with tarfile.open(archive, 'r:gz') as tar:
        for member in tar.getmembers():
            path = Path(member.name)
            if not member.isfile() or not path.parts or path.parts[0] != 'orchard-0.16.0' or '..' in path.parts:
                raise ValueError('unexpected Orchard archive member')
            relative = Path(*path.parts[1:])
            data = tar.extractfile(member).read()
            if (source / relative).read_bytes() != data:
                raise ValueError(f'locked source differs from crate archive: {relative}')
            dest = package / relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
    circuit = package / 'src/circuit.rs'
    original = circuit.read_text()
    if original.count(_MARKER) != 1:
        raise ValueError('pinned Proof::verify instrumentation anchor changed')
    modified = original.replace(_MARKER, _INJECTION)
    circuit.write_text(modified)
    patch = ''.join(difflib.unified_diff(original.splitlines(True), modified.splitlines(True),
                                         fromfile='a/src/circuit.rs', tofile='b/src/circuit.rs'))
    (output / 'orchard-instance-observer.patch').write_text(patch)

    driver = workspace / 'driver'
    driver.mkdir()
    shutil.copytree(crate / 'src', driver / 'src')
    recovery_hash = stage_recovery(root, workspace)
    manifest = (crate / 'Cargo.toml').read_text()
    manifest += '\n[patch.crates-io]\norchard = { path = "../orchard" }\n\n[[bin]]\nname = "shielded-action-observer"\npath = "src/main.rs"\n'
    (driver / 'Cargo.toml').write_text(manifest)
    (driver / 'Cargo.lock').write_bytes(lock_bytes)
    # The explicit path override necessarily changes the single Orchard lock entry.
    # First let Cargo make that local-only edit offline, then reject any other change.
    _run(['cargo', 'metadata', '--offline', '--format-version', '1'], cwd=driver)
    patched_bytes = (driver / 'Cargo.lock').read_bytes()
    patched = tomllib.loads(patched_bytes.decode())
    old_other = [p for p in locked['package'] if p['name'] != 'orchard']
    new_other = [p for p in patched['package'] if p['name'] != 'orchard']
    changed = [p for p in patched['package'] if p['name'] == 'orchard']
    old_orchard = {k: v for k, v in orchard[0].items() if k not in ('source', 'checksum')}
    if old_other != new_other or len(changed) != 1 or changed[0] != old_orchard or any(
            locked.get(k) != patched.get(k) for k in set(locked) | set(patched) if k != 'package'):
        raise ValueError('offline path override changed locked dependencies beyond Orchard source identity')
    (output / 'instrumented-Cargo.lock').write_bytes(patched_bytes)
    env = os.environ.copy()
    env['CARGO_TARGET_DIR'] = str(crate / 'target')
    _run(['cargo', 'build', '--offline', '--locked', '--release', '--bin', 'shielded-action-observer'], cwd=driver, env=env)
    instrumented = Path(env['CARGO_TARGET_DIR']) / 'release/shielded-action-observer'
    original_replies, original_stderr = _run_exchange(native, requests)
    observed_replies, observed_stderr = _run_exchange(instrumented, requests)
    if original_replies != observed_replies:
        raise ValueError('native and instrumented responses differ')
    if original_stderr.strip():
        raise ValueError('native emitted unexpected stderr')
    lines = observed_stderr.splitlines()
    if len(lines) != len(plans) or any(not line.startswith(_PREFIX) for line in lines):
        raise ValueError('instrumented verifier did not emit exactly one matrix per request')
    observations = []
    for p, reply, line in zip(plans, observed_replies, lines, strict=True):
        rows = [r.split(',') for r in line[len(_PREFIX):].split(';')]
        if rows != p['expectedRows']:
            raise ValueError(f"{p['id']} {p['pool']}: SDK-consumed matrix differs from independent rows")
        if reply.get('request') != p['request'] or reply.get('calls') != p['expectedCalls']:
            raise ValueError(f"{p['id']} {p['pool']}: native calls differ from independent expected calls")
        observations.append({'id': p['id'], 'ordinal': p['request']['scope']['ordinal'],
                             'pool': p['pool'], 'instances': rows})
    _json(output / 'native-output.json', original_replies)
    _json(output / 'instrumented-output.json', observed_replies)
    _json(output / 'observed-matrices.json', observations)
    identity = {
        'orchardVersion': orchard[0]['version'], 'orchardArchiveSha256': orchard[0]['checksum'],
        'originalCircuitSha256': _hash(original.encode()), 'instrumentedCircuitSha256': _hash(modified.encode()),
        'instrumentationPatchSha256': _hash(patch.encode()), 'originalLockSha256': _hash(lock_bytes),
        'instrumentedLockSha256': _hash(patched_bytes), 'nativeSha256': _hash(native.read_bytes()),
        'instrumentedNativeSha256': _hash(instrumented.read_bytes()),
        'nativeManifestSha256': _hash((crate / 'Cargo.toml').read_bytes()),
        'sharedRecoverySha256': recovery_hash,
        'driverSourcesSha256': {p.name: _hash(p.read_bytes()) for p in sorted((crate / 'src').glob('*.rs'))},
        'rustc': _run(['rustc', '--version']).stdout.strip(),
        'cargo': _run(['cargo', '--version']).stdout.strip(),
    }
    summary = {'cases': len(plans), 'pools': {pool: sum(p['pool'] == pool for p in plans) for pool in ('orchard', 'ironwood')},
               'identities': identity, 'input': 'input.json', 'nativeOutput': 'native-output.json',
               'instrumentedOutput': 'instrumented-output.json', 'observedMatrices': 'observed-matrices.json',
               'patch': 'orchard-instance-observer.patch', 'originalLock': 'original-Cargo.lock',
               'instrumentedLock': 'instrumented-Cargo.lock'}
    _json(output / 'summary.json', summary)
    shutil.rmtree(workspace)
    return summary
