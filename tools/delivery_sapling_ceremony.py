#!/usr/bin/env python3
"""Bind retained native Sapling setup observations to the original public inputs.

This is readback, not a pairing checker or a Lean certificate. In particular
paired platform observations corroborate execution; they are not proof terms.
"""

import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import runpy


HOSTS = ('darwin-arm64', 'linux-x86_64')
FORMAT = 'zpoon-sapling-setup-origin-v1'
PRODUCER_REVISION = 'ae879f2315624961881637e154aeb22d8bf1e609'
PRODUCER_FILES = {
    'Cargo.lock': 'ae83045d20e74b23de9cc32836917dea002c0259a71403d2412a6ec2531fabbf',
    'Cargo.toml': '0f57e24796fc95ad696b8f026e0bad4738db6ac39b796482b1204decc8bb5608',
    'src/main.rs': 'b5e71fd05dfb948c8874563b075103380c55247338ea73b59377951584307b9a',
    'src/check.rs': '4e407af164d7b0ed29ce431ca14c09289e59ec10d64195a40120c057d2454f29',
    'src/wire.rs': 'dcd6a601f7c26a1d058459cde73ee71d09578ef9079d4900da5d7a39253ecd1e',
    'src/tests.rs': 'a00223c54104a15b642fde7abf6ecf16151c3d0ee666c736b7d35bcc4eb6ed8d',
}
BASIS = {
    1: (1_440, '0cd121e4f5656b3ba00a1f6d997a4f8b0ebb4876d5671c4db77d37cba7afb2e0'),
    13: (4_718_880, 'a20e6c6a9934dc43f7d77121ee6214c7ee564789d1b9736174d881091da11387'),
    17: (75_497_760, '1bb2de121836af52ab572d16a4310f2d6ef7bf1015398266786dd123ef1ca1e2'),
}
# Matrix byte length, ordered normalized term count, ordered sparse A, B counts.
SIZE = {'spend': (24_295_049, 564_018, 85_390, 61_300),
        'output': (1_480_629, 35_777, 6_298, 4_850)}
CONTRIBUTIONS = 97
RECORD_BYTES = 544
RECORD_SUFFIX = 64 + 4 + CONTRIBUTIONS * RECORD_BYTES
FP = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab


def require(ok, label):
    if not ok:
        raise ValueError(f'Sapling ceremony readback: {label}')


def load(path):
    def unique(items):
        result = dict(items)
        require(len(items) == len(result), f'{path.name}: duplicate JSON key')
        return result
    require(path.resolve() == path and path.is_file(), f'missing or indirect input {path}')
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def identity(path, byte_count, pin):
    require(path.resolve() == path and path.is_file(), f'missing or indirect input {path}')
    require(path.stat().st_size == byte_count, f'{path.name}: wrong byte length')
    with path.open('rb') as f:
        actual = hashlib.file_digest(f, 'sha256').hexdigest()
    require(actual == pin, f'{path.name}: differs from pinned SHA256')
    return {'bytes': byte_count, 'sha256': pin}


def g2_wire_hex(value):
    require(isinstance(value, str) and re.fullmatch('[0-9a-f]{384}', value), 'invalid G2 hexadecimal framing')
    wire = bytes.fromhex(value)
    require(wire[0] & 0xe0 == 0 and all(int.from_bytes(wire[i:i+48], 'big') < FP for i in range(0, 192, 48)),
            'noncanonical G2 wire framing')


def bind_phase2(observed, path):
    require(type(observed) is dict and observed.keys() == {'initialCoreBlake2b512', 'records'},
            'phase2 observation schema')
    with path.open('rb') as f:
        f.seek(-RECORD_SUFFIX, 2)
        root = f.read(64)
        count = int.from_bytes(f.read(4), 'big')
        require(count == CONTRIBUTIONS, 'wrong original contribution framing')
        require(observed['initialCoreBlake2b512'] == root.hex(), 'transcript root is not the selected suffix')
        records = observed['records']
        require(type(records) is list and len(records) == count, 'incomplete observed contribution inventory')
        chain = hashlib.blake2b(root)
        for i, observation in enumerate(records):
            raw = f.read(RECORD_BYTES)
            digest = chain.copy()
            digest.update(raw[96:288])
            require(len(raw) == RECORD_BYTES and digest.digest() == raw[480:], f'original challenge digest[{i}]')
            require(type(observation) is dict and observation.keys() == {
                'index', 'digest', 'challengeG2', 'recordBlake2b512'
            } and type(observation['index']) is int and observation['index'] == i
                and observation['digest'] == raw[480:].hex()
                and observation['recordBlake2b512'] == hashlib.blake2b(raw).hexdigest(),
                f'observed contribution does not match original ordered occurrence[{i}]')
            g2_wire_hex(observation['challengeG2'])
            chain.update(raw)
        require(f.read(1) == b'', 'trailing original contribution bytes')


def same_file(a, b):
    with a.open('rb') as left, b.open('rb') as right:
        while chunk := left.read(1 << 20):
            if chunk != right.read(1 << 20):
                return False
        return right.read(1) == b''


def observed_identity(path, observed):
    require(type(observed) is dict and observed.keys() == {'bytes', 'sha256'}
            and type(observed['bytes']) is int and observed['bytes'] >= 0
            and isinstance(observed['sha256'], str) and re.fullmatch('[0-9a-f]{64}', observed['sha256']),
            f'{path.name}: malformed observed artifact identity')
    return identity(path, observed['bytes'], observed['sha256'])


def producer_source(packet):
    prefix = 'tools/sapling-setup/'
    mounts = packet / 'producer'
    return {prefix + name: identity(path, path.stat().st_size, pin)
            for name, pin in PRODUCER_FILES.items()
            for path in [mounts / (prefix + name)]}


def inspect_actor(path, host):
    with path.open('rb') as f:
        header = f.read(20)
    if host == 'darwin-arm64':
        return (header[:8] == b'\xcf\xfa\xed\xfe\x0c\x00\x00\x01'
                and header[12:16] == b'\x02\x00\x00\x00')  # MH_EXECUTE, CPU_TYPE_ARM64
    return (header[:6] == b'\x7fELF\x02\x01'
            and header[16:18] in (b'\x02\x00', b'\x03\x00')  # ET_EXEC or PIE
            and header[18:20] == b'\x3e\x00')  # EM_X86_64


def timing(value, *, positive):
    return type(value) in (float, int) and math.isfinite(value) and (value > 0 if positive else value >= 0)


def producer(packet, host, source_id):
    directory = packet / host
    seen = load(directory / 'producer.json')
    require(type(seen) is dict and seen.keys() == {
        'revision', 'source', 'architecture', 'actor', 'executable',
        'rust', 'cargo', 'host', 'parallelism', 'invocations',
    } and seen['revision'] == PRODUCER_REVISION and seen['source'] == source_id,
            f'{host}: native producer revision or source inventory')
    executable = seen['executable']
    require(isinstance(executable, str) and Path(executable).is_absolute(), f'{host}: native executable path')
    actor = directory / 'sapling-setup'
    observed_identity(actor, seen['actor'])
    require(inspect_actor(actor, host), f'{host}: retained executable format or architecture')
    architecture, host_string = seen['architecture'], seen['host']
    require(isinstance(architecture, str) and isinstance(host_string, str), f'{host}: platform observation schema')
    if host == 'darwin-arm64':
        triple = 'aarch64-apple-darwin'
        require('Mach-O 64-bit executable arm64' in architecture and 'arm64' in host_string
                and host_string.startswith(('macOS-', 'Darwin-')), f'{host}: observed Darwin architecture')
    else:
        triple = 'x86_64-unknown-linux-gnu'
        require('ELF 64-bit' in architecture and 'x86-64' in architecture
                and host_string.startswith('Linux-') and 'x86_64' in host_string, f'{host}: observed Linux architecture')
    rust, cargo = seen['rust'], seen['cargo']
    require(isinstance(rust, str) and rust.startswith('rustc 1.91.0 (') and f'host: {triple}' in rust.splitlines()
            and 'release: 1.91.0' in rust.splitlines() and isinstance(cargo, str)
            and cargo.startswith('cargo 1.91.0 ('), f'{host}: wrong Rust pin or native target triple')
    parallelism = seen['parallelism']
    require(isinstance(parallelism, str) and re.fullmatch('[1-9][0-9]*', parallelism), f'{host}: invalid parallelism')
    runs = seen['invocations']
    require(type(runs) is dict and runs.keys() == SIZE.keys(), f'{host}: incomplete role invocations')
    common = None
    for role, run in runs.items():
        require(type(run) is dict and run.keys() == {
            'argv', 'cwd', 'exit', 'seconds', 'rssBytes', 'user', 'system', 'stderr', 'result',
        }, f'{host} {role}: invocation schema')
        argv = run['argv']
        require(type(argv) is list and len(argv) == 5 and argv[:3] == [executable, 'verify', role]
                and all(isinstance(p, str) and Path(p).is_absolute() for p in (run['cwd'], *argv[3:])),
                f'{host} {role}: command is not the selected native actor invocation')
        context = (run['cwd'], *argv[3:])
        require(common is None or common == context, f'{host}: roles were run with different inputs or cwd')
        common = context
        require(type(run['exit']) is int and run['exit'] == 0 and timing(run['seconds'], positive=True)
                and type(run['rssBytes']) is int and run['rssBytes'] > 0
                and timing(run['user'], positive=False) and timing(run['system'], positive=False),
                f'{host} {role}: failed or unmeasured invocation')
        observed_identity(directory / f'{role}-native.json', run['result'])
        observed_identity(directory / f'{role}-native.stderr', run['stderr'])
    return seen


def check(root, packet, source):
    root = Path(root).resolve()
    packet = root / packet
    source = root / source
    require(packet.resolve() == packet and packet.is_relative_to(root), 'ceremony packet must be bundle-local')
    require(source.resolve() == source and source.is_relative_to(root), 'source must be bundle-local')
    baseline = runpy.run_path(str(source / 'tools/delivery_sapling_setup.py'))
    pinned = baseline['PINS']
    setup = packet.parent / 'sapling-setup'
    basis = {m: identity(packet / 'basis' / f'phase1radix2m{m}', *pin) for m, pin in BASIS.items()}
    source_id = producer_source(packet)
    producers = {host: producer(packet, host, source_id) for host in HOSTS}
    tau = None
    roles = {}
    for role, m in [('output', 13), ('spend', 17)]:
        _, primary, aux, rows = baseline['SHAPES'][role]
        cells, normalized, a, b = SIZE[role]
        domain = 1 << m
        matrix = setup / f'{role}.r1cs'
        historical = packet / 'historical' / f'{role}.r1cs'
        raw = setup / f'sapling-{role}.params'
        matrix_id = identity(matrix, cells, pinned[role]['matrix'])
        historical_id = identity(historical, cells, pinned[role]['matrix'])
        require(same_file(matrix, historical), f'{role} historical matrix is not literally the selected matrix')
        params_id = identity(raw, pinned[role]['bytes'], pinned[role]['parameters'])
        key = setup / f'{role}.vk'
        key_id = identity(key, 864 + 4 + 96 * primary, pinned[role]['vkSha256'])
        with raw.open('rb') as stream:
            require(stream.read(key_id['bytes']) == key.read_bytes(), f'{role} exact original key prefix')
        matrix_observation = load(packet / f'{role}-matrix.json')
        require(matrix_observation == {
            'format': FORMAT, 'check': 'historical-matrix-comparison', 'role': role,
            'matrix': matrix_id, 'historicalCapture': historical_id,
            'byteIdentical': True, 'orderedNormalizedTerms': normalized,
        } and matrix_observation['byteIdentical'] is True, f'{role} historical matrix observation')
        native = load(packet / HOSTS[0] / f'{role}-native.json')
        require(native == load(packet / HOSTS[1] / f'{role}-native.json'), f'{role} cross-host native observations differ')
        other = dict(native)
        native_basis = other.pop('basis')
        phase2 = other.pop('phase2')
        require(other == {'format': FORMAT, 'check': 'full-native-association', 'role': role,
            'matrix': matrix_id, 'parameters': params_id, 'key': key_id,
            'matrixShape': {'primaryIncludingConstant': primary, 'aux': aux, 'rowsIncludingDensity': rows,
                            'densityRows': primary, 'paddedRows': domain - rows},
            'orderedCore': {'fixedKey': 6, 'ic': primary, 'h': domain - 1, 'l': aux, 'a': a, 'bG1': b, 'bG2': b},
        }, f'{role} native full-file selection and inventory')
        tau_g2 = native_basis.get('tauG2')
        g2_wire_hex(tau_g2)
        require(native_basis == {'file': f'phase1radix2m{m}', 'identity': basis[m], 'auxiliary': basis[1],
                                 'tauG2': tau_g2, 'evaluationsPerBasis': domain, 'h': domain - 1},
                f'{role} native basis population/identity')
        require(tau is None or tau == tau_g2, 'role observations disagree on auxiliary tau commitment')
        tau = tau_g2
        bind_phase2(phase2, raw)
        roles[role] = {'historicalMatrix': matrix_observation, 'nativeObservation': native}
    return {'scope': 'retained native public verification observations, not proof checking',
            'identicalObservationHosts': list(HOSTS), 'producers': producers, 'roles': roles}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('packet', type=Path)
    parser.add_argument('source', type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.root, args.packet, args.source), indent=2, sort_keys=True))
