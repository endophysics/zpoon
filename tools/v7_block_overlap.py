"""Source-bound old-format production overlap and NU8 refusal evidence.

This is parsing and commitment construction evidence, not block acceptance.
Verification consumes retained observations without running any executable.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess

import mixed_block_cases as cases
import mixed_block_reference as old
import nu8_capability_qualification as cutoff
import v7_block_reference as reference
from v7_digest_json import load, loads

PROFILE = 'profiles/configured-regtest-nu7.json'
RAW_PROBE = 'lean/.lake/build/bin/historical_nu8_raw_probe'
PARENT = '0123456789abcdef' * 4
SELECTED = ('mixed-count-1-v1', 'mixed-count-2-pre-v5', 'mixed-count-3-pre-v5',
            'mixed-count-5-all-formats', 'mixed-count-1-v6', 'mixed-v5-v6',
            'mixed-legacy-v5-v6', 'mixed-v6-offset-exact')


def require(value, message):
    if not value:
        raise ValueError(message)


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def identity(path):
    with path.open('rb') as stream:
        return {'size': path.stat().st_size, 'sha256': hashlib.file_digest(stream, 'sha256').hexdigest()}


def sources(root):
    paths = sorted((root / 'tools').glob('*.py'))
    paths += sorted((root / 'lean').rglob('*.lean'))
    paths += [root / PROFILE, root / 'requirements/vendor-zebra.json',
              root / 'crates/offline-native/Cargo.lock',
              root / 'crates/offline-native/src/bin/mixed-block-zebra-observe.rs',
              root / 'vendor/zebra/zebra-test/src/vectors/block-test-1-842-421.txt']
    return {str(p.relative_to(root)): identity(p) for p in paths if '.lake' not in p.parts}


def requests(root):
    rows = {r['id']: r for r in cases.cases() if 'request' in r}
    picked = [rows[name]['request'] for name in SELECTED]
    picked += [cases.native_overlap_cases(root)[0]['request']]
    raw = bytes.fromhex(single_v5(root))
    picked += [{'id': 'pinned-v5-coinbase', 'job': 0, 'sourceHex': raw.hex(),
                'start': 0, 'limit': len(raw), 'parentHistoryRoot': None}]
    result = []
    for i, original in enumerate(picked):
        q = dict(original, job=i + 1, parentHistoryRoot=PARENT)
        n = {k: q[k] for k in ('id', 'job', 'sourceHex', 'start', 'limit', 'parentHistoryRoot')}
        b = {k: n[k] for k in ('id', 'job', 'sourceHex', 'start', 'limit')}
        b.update(countBudget=1000, budget=2000000)
        result.append((n, b))
    return result


def invoke(root, output, label, command, input_bytes):
    (output / (label + '.stdin')).write_bytes(input_bytes)
    result = subprocess.run(command, cwd=root, input=input_bytes, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, check=False)
    (output / (label + '.stdout')).write_bytes(result.stdout)
    (output / (label + '.stderr')).write_bytes(result.stderr)
    require(result.returncode == 0 and not result.stderr, label + ': command failed or wrote stderr')
    def portable_arg(arg):
        path = Path(arg)
        return path.relative_to(root).as_posix() if path.is_absolute() and path.is_relative_to(root) else str(arg)
    return {'argv': [portable_arg(x) for x in command], 'cwd': '.', 'exit': result.returncode}


def frames(path):
    data = path.read_bytes()
    require(data.endswith(b'\n') and all(data.splitlines()), 'invalid JSONL frames')
    return [loads(line) for line in data.splitlines()]


def single_v5(root):
    request = cases.native_overlap_cases(root)[0]['request']
    observed = old.evaluate(request)
    occurrence = observed['occurrences'][0]
    require(occurrence['format'] == 'v5', 'pinned first transaction is not V5')
    source = bytes.fromhex(request['sourceHex'])
    return (source[request['start']:observed['headerSpan'][1]] + b'\x01' +
            source[occurrence['span'][0]:occurrence['span'][1]]).hex()


def run(root, output, probe, native):
    root = Path(root).resolve(strict=True)
    output = Path(output).resolve()
    probe, native = Path(probe).resolve(strict=True), Path(native).resolve(strict=True)
    raw = (root / RAW_PROBE).resolve(strict=True)
    stable = (root / 'lean/.lake/build/bin/mixed_block_commitments_probe').resolve(strict=True)
    sha = (root / 'target/release/sha256-batch').resolve(strict=True)
    blake = (root / 'target/release/blake2b256-batch').resolve(strict=True)
    require(not output.exists() and not output.is_relative_to(root), 'fresh external output required')
    binding = sources(root)
    binaries = (probe, native, raw, stable, sha, blake)
    executables = {p.relative_to(root).as_posix(): identity(p) for p in binaries}
    output.mkdir(parents=True)
    selected = requests(root)
    old_input = b''.join(encode(n) for n, _ in selected)
    new_input = b''.join(encode(dict(b, shaRows=reference.sha_rows(b))) for _, b in selected)
    commands = {}
    commands['native'] = invoke(root, output, 'native', [native], old_input)
    commands['stable'] = invoke(root, output, 'stable', [stable, sha, blake], old_input)
    for route in ('pure', 'staged', 'local'):
        commands[route] = invoke(root, output, route, [probe, root / PROFILE, route], new_input)
    commands['refusal'] = invoke(root, output, 'refusal', [raw, 'old-format'],
                                 (single_v5(root) + '\n').encode())
    commands['cutoff'] = invoke(root, output, 'cutoff', [raw], b'')
    require(binding == sources(root) and executables == {p.relative_to(root).as_posix(): identity(p) for p in binaries},
            'inputs changed while capturing evidence')
    (output / 'capture.json').write_bytes(encode({'sources': binding, 'executables': executables,
                                                   'commands': commands}))
    return verify(root, output)


def verify(root, output):
    root, output = Path(root).resolve(strict=True), Path(output).resolve(strict=True)
    commands = {'native', 'stable', 'pure', 'staged', 'local', 'refusal', 'cutoff'}
    files = {f'{name}.{suffix}' for name in commands for suffix in ('stdin', 'stdout', 'stderr')}
    require({p.name for p in output.iterdir()} == files | {'capture.json'}, 'wrong overlap inventory')
    capture = load(output / 'capture.json')
    require(set(capture) == {'sources', 'executables', 'commands'} and set(capture['commands']) == commands,
            'command inventory differs')
    require(capture['sources'] == sources(root), 'source identity changed')
    executables = capture['executables']
    require(len(executables) == 6 and all(isinstance(k, str) and
            set(v) == {'size', 'sha256'} and isinstance(v['size'], int) and v['size'] > 0 and
            isinstance(v['sha256'], str) and len(v['sha256']) == 64
            for k, v in executables.items()), 'invalid captured executable identities')
    commands = capture['commands']
    probe = 'lean/.lake/build/bin/v7_block_probe'
    native = 'target/release/mixed-block-zebra-observe'
    stable_path = 'lean/.lake/build/bin/mixed_block_commitments_probe'
    sha = 'target/release/sha256-batch'
    blake = 'target/release/blake2b256-batch'
    require(set(executables) == {probe, native, RAW_PROBE, stable_path, sha, blake} and
            commands['native']['argv'] == [native] and
            commands['stable']['argv'] == [stable_path, sha, blake] and
            commands['refusal']['argv'] == [RAW_PROBE, 'old-format'] and
            commands['cutoff']['argv'] == [RAW_PROBE] and
            all(commands[r]['argv'] == [probe, PROFILE, r] for r in ('pure', 'staged', 'local')),
            'capture executable roles differ')
    for name, record in commands.items():
        require(set(record) == {'argv', 'cwd', 'exit'} and record['cwd'] == '.' and
                type(record['exit']) is int and record['exit'] == 0 and
                not (output / (name + '.stderr')).read_bytes(), 'invalid retained command: ' + name)
        argv = record['argv']
        require(argv[0] in capture['executables'], 'unbound executable')
        if name in ('pure', 'staged', 'local'):
            require(argv[1:] == [PROFILE, name], 'wrong block probe command')
        elif name == 'stable':
            require(len(argv) == 3 and all(arg in executables for arg in argv), 'wrong stable probe command')
        else:
            require(argv[1:] == (['old-format'] if name == 'refusal' else []), 'wrong command')
    selected = requests(root)
    require((output / 'native.stdin').read_bytes() == b''.join(encode(n) for n, _ in selected), 'native requests changed')
    require((output / 'stable.stdin').read_bytes() == (output / 'native.stdin').read_bytes(),
            'stable requests changed')
    stable = frames(output / 'stable.stdout')
    require(len(stable) == len(selected), 'stable reply count differs')
    fields = ('block', 'span', 'headerSpan', 'countSpan', 'occurrences', 'transactionRoot',
              'authorizationRoot', 'legacyTailMutated', 'duplicateTxids')
    for (n, _), reply in zip(selected, stable, strict=True):
        expected = old.evaluate(n)
        want = {'request': n, 'provider': 'lean-staged', 'status': 'ok',
                **{field: expected[field] for field in fields},
                'combined': expected['combinedCommitment'], 'trace': old.expected_trace(n, expected)}
        require(reference.compare(want, reply), n['id'] + ': stable projection mismatch')
    new_input = b''.join(encode(dict(b, shaRows=reference.sha_rows(b))) for _, b in selected)
    for route in ('pure', 'staged', 'local'):
        require((output / (route + '.stdin')).read_bytes() == new_input, 'block requests changed')
        actual = frames(output / (route + '.stdout'))
        expected = [reference.expected(b) for _, b in selected]
        require(reference.compare(expected, actual), route + ': independent comparison failed')
    native = frames(output / 'native.stdout')
    require(len(native) == len(selected), 'native reply count differs')
    positives = []
    for (n, b), reply in zip(selected, native, strict=True):
        expected = old.evaluate(n)
        new = reference.expected(b)
        require(new['status'] == 'ok', 'new reference refused old case')
        for key in ('transactionRoot', 'authorizationRoot', 'span', 'headerSpan', 'countSpan'):
            require(reference.compare(new[key], expected[key]), n['id'] + ': old/new oracle disagreement: ' + key)
        for x, y in zip(new['occurrences'], expected['occurrences'], strict=True):
            for key in ('ordinal', 'format', 'span', 'txid', 'authorizationLeaf'):
                require(reference.compare(x[key], y[key]), n['id'] + ': occurrence disagreement')
        require(reference.compare(reply.get('request'), n) and reply.get('provider') == 'zebra-production', 'foreign native reply')
        if reply.get('status') != 'ok':
            require(reply.get('status') == 'refused' and
                    set(reply) == {'request', 'provider', 'status', 'kind', 'code'} and
                    isinstance(reply['kind'], str) and isinstance(reply['code'], str),
                    'invalid native outcome')
            continue
        block = dict(expected['block'])
        block['transactions'] = [{'consensusBranchId': None, 'authDigest': None, 'orchard': None,
                                  'ironwood': None, **t} for t in expected['block']['transactions']]
        want = {'request': n, 'provider': 'zebra-production', 'status': 'ok', 'block': block,
                'transactionRoot': expected['transactionRoot'], 'authorizationRoot': expected['authorizationRoot'],
                'combined': expected['combinedCommitment']}
        require(reference.compare(want, reply), n['id'] + ': native mismatch')
        positives.append(n['id'])
    require('mixed-native-zebra-test-842421' in positives and 'pinned-v5-coinbase' in positives,
            'pinned production positives missing')
    require((output / 'refusal.stdin').read_text() == single_v5(root) + '\n', 'refusal input changed')
    below = dict(stage='decode', kind='provider', code='unexpected-sha', stateUnchanged=True,
                 shaCalls=1, blakeCalls=0, providerCalls=1)
    staged = dict(stage='prepare', kind='capability', code='nu8', stateUnchanged=True,
                  shaCalls=0, blakeCalls=0, providerCalls=0)
    want = [dict(id=f'old-format-{h+1}', below=below, parentHeight=h,
                 pure='unsupportedNu8', staged=staged) for h in (599, 600)]
    require(reference.compare(want, frames(output / 'refusal.stdout')), 'NU8 refusal differs')
    ids = [*cutoff.RAW_CASES, 'draft-registries']
    require(not (output / 'cutoff.stdin').read_bytes() and
            [r['id'] for r in frames(output / 'cutoff.stdout')] == ids and
            list(cutoff.raw_cases(output / 'cutoff.stdout')) == ids, 'wrong NU8 raw cutoff inventory')
    return {'status': 'passed', 'cases': [n['id'] for n, _ in selected], 'nativePositive': positives,
            'nativeRefused': [n['id'] for (n, _), r in zip(selected, native, strict=True) if r['status'] != 'ok'],
            'routes': ['pure', 'staged', 'local', 'stable-staged'], 'refusal': ['pure', 'staged'], 'cutoff': ids,
            'scope': 'original old-format parsing and commitments; not acceptance or V7 Zebra verdict'}
