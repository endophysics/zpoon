"""Read exact historical Sapling setup files and selected SDK matrices, offline.

Usage: python3 -I -S -B tools/delivery_sapling_setup.py ROOT PACKET SOURCE

This lane covers selected bytes, public equations and complete compiled
HistoricalSetup.check observations. It does not certify the QAP association
or make any inference about ceremony honesty or knowledge extraction.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
from struct import Struct
import tomllib


FR = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
FP = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
# Standard BLS12-381 G2 generator (Fp2 coordinates, c1 before c0).
G2_GENERATOR = bytes.fromhex(
    '13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e'
    '024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8'
    '0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be'
    '0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801'
)
G1, G2, LIMB = 96, 192, 48
VK = (('alphaG1', G1), ('betaG1', G1), ('betaG2', G2), ('gammaG2', G2),
      ('deltaG1', G1), ('deltaG2', G2))
RECORD_BYTES = 3 * G1 + G2 + 64
CONTRIBUTIONS = 97
MATRIX_HEADER = Struct('<8sBIII')
TERM = Struct('<BI32s')
LE_COUNT, BE_COUNT = Struct('<I'), Struct('>I')
SHAPES = {'output': (1, 6, 7821, 7833), 'spend': (0, 8, 98638, 98785)}
PINS = {
    'output': {
        'matrix': '007721a9218fbe9fc4108a9bcc1838cdeab1fbd75e03168fd1d54c1523f267a4',
        'vkSha256': 'd7a655f6f58745f17bf5344682d25d15967e39b575d072335e14ace0a871bd0c',
        'parameters': '2f0ebbcbb9bb0bcffe95a397e7eba89c29eb4dde6191c339db88570e3f3fb0e4',
        'bytes': 3_592_860,
        'blake2b512': '657e3d38dbb5cb5e7dd2970e8b03d69b4787dd907285b5a7f0790dcc8072f60bf593b32cc2d1c030e00ff5ae64bf84c5c3beb84ddc841d48264b4a171744d028',
    },
    'spend': {
        'matrix': '40df6ee9d33970dd05acdeb817715e910c806c751a4110dbad45f26c33938c6b',
        'vkSha256': 'e0e847a3937ce78989e3416e908439a1d853287863645095d5e2bbadeeec9869',
        'parameters': '8e48ffd23abb3a5fd9c5589204f32d9c31285a04b78096ba40a79b75677efc13',
        'bytes': 47_958_396,
        'blake2b512': '8270785a1a0d0bc77196f000ee6d221c9c9894f55307bd9357c3f0105d31ca63991ab91324160d8f53e2bbd3c2633a6eb8bdf5205d822e7f3f73edac51b2b70c',
    },
}
CEREMONY_REVISION = '7934d34502745f3a8c03a7f98355a990d42930b7'
CEREMONY_SAPLING = 'eb409fa3cf8df215ae8d35f5e385751a0c5ffb85'
RECORDER = 'crates/offline-native/src/bin/sapling-circuit-capture.rs'
RECORDER_SHA256 = 'b4b63cfc91c0954c8b433dbc937136a606c615b54bbc7ab50893be3242ee9828'
AUDITED_FILES = {
    'upstream/Cargo.toml': '92e609de0ba615dd43e2866a2eb34505a19164bf48cca2250860093dfc37bcaa',
    'upstream/Cargo.lock': '1317e82bdba7e7fe91195619803cbd12488ec589304198d8c20774f3b9ef0d1a',
    'upstream/phase2-0.2.2.crate': '606ceb505d6e61f0dfbbc1cd1df498c3e58ad17001f06cb874c3324dd5700e77',
    'upstream/split_params.rs': 'ba80ae3ef719aad5cfb4b971af4f8276bbab7752f0516926dd72ba625f5ccc1c',
    'upstream/verify.rs': '7d61288c703098372038c30069dd8abb068ebfeded4f6935ff53c41fe01438af',
    'upstream/sapling-circuit-2018.rs': '3cda97193cbcc0981234a8f87f8b260fccd318963ce7fc6574c2da6ffc1d57e9',
    'sdk/groth16-0.2.2.crate': '851ec45dbdc0596107a882c30604daa15bff232e42e3fd0947793adcc6a677ea',
    'sdk/sapling-crypto-0.9.0.crate': '4a2cbdcfeef20006adf72699cd466f21fe349674277cc05d3fc9b7302db7b182',
    'sdk/zcash_proofs-0.31.0.crate': 'f2ec0c92cb3bca94f8d875260b09eaad8f97eb8ebe7b5ca099ad0ae10eb19d84',
    'sdk/bls12_381-0.9.2.crate': 'eeb89aafc396dc9e6c71d3eb4dc884b7d8b0d2618626c885deebe3e5b6f6d876',
}


def require(condition, label):
    if not condition:
        raise ValueError(f'Sapling setup: {label}')


def read_pinned(root, name, pin, size=None):
    path = root / name
    require(path.resolve() == path and path.is_file(), f'missing or indirect input {name}')
    if size is not None:
        require(path.stat().st_size == size, f'{name} selected byte length')
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == pin, f'{name} selected SHA-256')
    return data


class Cursor:
    def __init__(self, data, name):
        self.data = memoryview(data)
        self.name = name
        self.pos = 0

    def take(self, n):
        stop = self.pos + n
        require(stop <= len(self.data), f'{self.name} truncated at byte {self.pos}')
        data = self.data[self.pos:stop]
        self.pos = stop
        return data

    def unpack(self, layout):
        return layout.unpack(self.take(layout.size))

    def end(self):
        require(self.pos == len(self.data), f'{self.name} trailing bytes at byte {self.pos}')


def _matrix(kind, raw):
    """Return the sparse A/B Lagrange-basis columns, in input then aux order."""
    reader = Cursor(raw, f'{kind} matrix')
    code, primary, aux, rows = SHAPES[kind]
    require(reader.unpack(MATRIX_HEADER) == (b'ZPR1CS01', code, primary, aux, rows),
            f'{kind} matrix header')
    a, b = ([[] for _ in range(primary + aux)] for _ in range(2))
    active = bytearray(aux)
    for i in range(rows):
        for col, columns in enumerate((a, b, None)):
            n, = reader.unpack(LE_COUNT)
            if i >= rows - primary:
                # The recorder already appended these rows, including one.
                expected = col == 0
                require(n == expected and (not expected or reader.unpack(TERM) ==
                        (0, i - (rows - primary), (1).to_bytes(32, 'little'))),
                        f'{kind} ordered public density row {i}, matrix column {col}')
                if expected:
                    a[i - (rows - primary)].append((i, 1))
                continue
            sums = {}
            for _ in range(n):
                slot, index, encoded = reader.unpack(TERM)
                coefficient = int.from_bytes(encoded, 'little')
                if slot not in (0, 1) or index >= (aux if slot else primary) or coefficient >= FR:
                    raise ValueError(f'Sapling setup: {kind} matrix row {i}, column {col}: invalid term')
                wire = index + slot * primary
                sums[wire] = sums.get(wire, 0) + coefficient
            for wire, coefficient in sums.items():
                coefficient %= FR
                if coefficient:
                    if columns is not None:
                        columns[wire].append((i, coefficient))
                    if wire >= primary:
                        active[wire - primary] = 1
    reader.end()
    require(all(active), f'{kind} identically-zero auxiliary QAP wire')
    return a, b


def _point_ok(point):
    # The uncompressed flags must all be zero: no compression, infinity or
    # sort flag. Range-check all limbs independently, then check the curve.
    if point[0] & 0xe0:
        return False
    coords = tuple(int.from_bytes(point[i:i + LIMB], 'big') for i in range(0, len(point), LIMB))
    if max(coords) >= FP:
        return False
    if len(point) == G1:
        x, y = coords
        return (y*y - x*x*x - 4) % FP == 0
    xi, xr, yi, yr = coords  # Fp2 = Fp[u]/(u²+1), twist y² = x³ + 4(1+u)
    xxr, xxi = xr*xr - xi*xi, 2*xr*xi
    return ((yr*yr - yi*yi - xxr*xr + xxi*xi - 4) % FP == 0 and
            (2*yr*yi - xxr*xi - xxi*xr - 4) % FP == 0)


def _points(reader, label, count, width):
    points = reader.take(count * width)
    for i in range(count):
        if not _point_ok(points[i * width:(i + 1) * width]):
            raise ValueError(f'Sapling setup: {reader.name} {label}[{i}]: not a canonical finite curve point')
    return points


def _vector(reader, name, expected, width):
    count, = reader.unpack(BE_COUNT)
    require(count == expected, f'{reader.name} {name} vector length: {count} != {expected}')
    return _points(reader, name, count, width)


def _transcript(reader, delta):
    start = reader.pos
    cs_hash = reader.take(64)
    count, = reader.unpack(BE_COUNT)
    require(count == CONTRIBUTIONS, f'{reader.name} contribution count')
    chain = hashlib.blake2b(cs_hash)
    for i in range(count):
        before = reader.pos
        points = _points(reader, f'contribution {i} G1', 3, G1)  # delta_after, s, s_delta
        _points(reader, f'contribution {i} r_delta', 1, G2)
        stored = reader.take(64)
        expected = chain.copy()
        expected.update(points[G1:])  # s || s_delta only for this challenge
        if stored != expected.digest():
            raise ValueError(f'Sapling setup: {reader.name} contribution {i} transcript hash')
        record = reader.data[before:reader.pos]
        chain.update(record)  # all prior complete records for the next challenge
    reader.end()
    require(points[:G1] == delta, f'{reader.name} final contribution deltaG1')
    first = start + 64 + BE_COUNT.size
    return dict(offset=start, bytes=reader.pos - start, count=count, recordBytes=RECORD_BYTES,
                sha256=hashlib.sha256(reader.data[start:]).hexdigest(),
                storedInitialParametersBlake2b512=cs_hash.hex(),
                firstContributionBlake2b512=hashlib.blake2b(reader.data[first:first + RECORD_BYTES]).hexdigest(),
                lastContributionBlake2b512=hashlib.blake2b(record).hexdigest(),
                challengeHashChainChecked=True, finalDeltaG1Matches=True)


def _negative(left, right):
    middle = len(left) // 2
    return left[:middle] == right[:middle] and all(
        (int.from_bytes(left[i:i + LIMB], 'big') + int.from_bytes(right[i:i + LIMB], 'big')) % FP == 0
        for i in range(middle, len(left), LIMB))


def _query_relations(kind, a, b, vectors):
    """Check equal/up-to-minus-one polynomial columns without knowing tau.

    Equality of canonical sparse Lagrange coefficients is exact, not a hash
    comparison. A and B_G1 use the same G1 basis; B_G2 uses its own G2 basis.
    Dense support counts justify the filtered ordinal-to-wire map *if* these
    bytes arise from this matrix: a zero column cannot yield a finite point,
    and any extra cancellation at tau would make the vector too short.
    """
    totals = {}
    for queries in ((('A', a, G1), ('B_G1', b, G1)), (('B_G2', b, G2),)):
        representatives = {}
        for name, columns, width in queries:
            vector = vectors[name]
            j = 0
            for wire, column in enumerate(columns):
                if not column:
                    continue
                minus = column[0][1] > FR // 2
                canonical = tuple((row, FR - coefficient) for row, coefficient in column) if minus else tuple(column)
                point = vector[j:j + width]
                j += width
                previous = representatives.get(canonical)
                if previous is None:
                    representatives[canonical] = name, wire, minus, point
                    continue
                ref_name, ref_wire, ref_minus, ref_point = previous
                equal = minus == ref_minus
                label = f'{ref_name}/{name} ' + ('equal' if equal else 'opposite')
                if not (point == ref_point if equal else _negative(point, ref_point)):
                    raise ValueError(f'Sapling setup: {kind} ordered {label} query commitments '
                                     f'(wires {ref_wire}, {wire})')
                totals[label] = totals.get(label, 0) + 1
    return totals


def _check_role(kind, matrix, parameters, key):
    """Evaluate the public predicates independently of the selection hashes."""
    a, b = _matrix(kind, matrix)
    _, primary, aux, rows = SHAPES[kind]
    domain = 1 << (rows - 1).bit_length()
    a_count, b_count = sum(map(bool, a)), sum(map(bool, b))
    a_primary = sum(bool(a[i]) for i in range(primary))
    b_primary = sum(bool(b[i]) for i in range(primary))
    counts = dict(IC=primary, H=domain - 1, L=aux, A=a_count, B_G1=b_count, B_G2=b_count)
    reader = Cursor(parameters, f'{kind} parameters')
    fixed = {name: _points(reader, name, 1, width) for name, width in VK}
    require(fixed['gammaG2'] == G2_GENERATOR, f'{kind} historical gammaG2 generator')
    _vector(reader, 'IC', counts['IC'], G1)
    require(reader.data[:reader.pos] == key, f'{kind} exact verifying-key prefix')
    vectors = {name: _vector(reader, name, counts[name], width) for name, width in
               (('H', G1), ('L', G1), ('A', G1), ('B_G1', G1), ('B_G2', G2))}
    transcript = _transcript(reader, fixed['deltaG1'])
    relations = _query_relations(kind, a, b, vectors)
    return dict(matrix=dict(primaryIncludingOne=primary, auxiliary=aux, rowsIncludingDensity=rows,
                            densitySuffixRows=primary, radix2Domain=domain, paddedZeroRows=domain - rows),
                parameters=dict(vectors=counts, fixedKeyFields=list(fixed),
                                encodedFiniteCurvePoints=len(fixed) + sum(counts.values()) + 4 * CONTRIBUTIONS,
                                standardGammaG2=True),
                key=dict(bytes=len(key), exactParameterPrefix=True),
                querySupport=dict(order='primary then auxiliary, filtered in place',
                                  A=dict(primary=a_primary, auxiliary=a_count - a_primary),
                                  B=dict(primary=b_primary, auxiliary=b_count - b_primary)),
                exactPointComparisons=relations, transcript=transcript)


def _source_audit(packet, source):
    for name, pin in AUDITED_FILES.items():
        read_pinned(packet, name, pin)
    read_pinned(source, RECORDER, RECORDER_SHA256)
    lock = tomllib.loads((source / 'crates/offline-native/Cargo.lock').read_text(encoding='utf-8'))
    registry = {(p['name'], p['version']): p['checksum'] for p in lock['package']
                if p.get('source') == 'registry+https://github.com/rust-lang/crates.io-index'}
    for name, pin in AUDITED_FILES.items():
        if name.startswith('sdk/'):
            library, version = Path(name).stem.rsplit('-', 1)
            require(registry.get((library, version)) == pin, f'capture provider lock: {name}')
    return dict(
        ceremony=dict(repository='https://github.com/zcash/sapling-mpc', revision=CEREMONY_REVISION,
                      sources=['src/bin/split_params.rs', 'src/bin/verify.rs', 'Cargo.lock'],
                      historicalCircuitRevision=CEREMONY_SAPLING, phase2='0.2.2', bellman='0.1.0', pairing='0.14.2',
                      basisFiles=['phase1radix2m13', 'phase1radix2m17'],
                      sourceNotes={
                          'split_params': 'Writes each circuit with the trailing MPC records intact.',
                          'MPCParameters::new': 'Allocates one before synthesis, appends x_i * 0 = 0 for each input, and reads the radix-2 Lagrange basis. A/B filter infinity in input-then-aux order; IC and L do not filter.',
                          'MPCParameters::verify': 'Reconstructs initial parameters from the circuit and phase-1 basis, checks contribution pairings, and checks H/L updates with randomized merge_pairs; not replayed here.',
                          'MPCParameters::write': 'Serializes ordinary Groth16 parameters, the initial-parameter BLAKE2b-512, and a u32-BE count followed by PublicKey records.',
                          'zcash_proofs::parse_parameters': 'The current loader consumes the suffix for the full file digest, not for ceremony verification.',
                      }),
        recorder=dict(path=RECORDER, sha256=RECORDER_SHA256, matrixFormat='ZPR1CS01',
                      captureFidelityCheckedHere=False),
        filesSha256=AUDITED_FILES,
    )


ADMISSION_TARGET = 'sapling_setup_admission'
HOSTS = {'darwin-arm64': ('Darwin', 'arm64'), 'linux-x86_64': ('Linux', 'x86_64')}


def _measurements(path, system):
    if system == 'Linux':
        row = json.loads(path.read_bytes())
        require(row['exit'] == 0, 'admission did not complete')
        seconds, rss = row['seconds'], row['rssBytes']
    else:
        text = path.read_text()
        elapsed = re.search(r'^\s*([0-9.]+) real ', text)
        size = re.search(r'^\s*(\d+) +maximum resident set size$', text, re.M)
        require(elapsed and size, 'missing admission measurements')
        seconds, rss = float(elapsed[1]), int(size[1])
    require(type(seconds) in (float, int) and 0 < seconds < float('inf') and
            type(rss) is int and rss > 0, 'invalid admission measurements')
    return dict(seconds=seconds, rssBytes=rss)


def _admissions(directory, source):
    historical = runpy.run_path(str(source / 'tools/delivery_historical.py'))
    identity = runpy.run_path(str(source / 'tools/delivery_read.py'))['identity']
    # The admission actors predate the added lagrange_factor proof. Bind
    # both revisions and check that all executable declarations are unchanged.
    qap = 'lean/Zcash/Pools/Sapling/Circuit/BellmanQAP.lean'
    producer_files = {}
    if (directory / 'producer').is_dir():
        before = historical['source_path'](directory / 'producer', qap)
        after = historical['source_path'](source, qap)
        require(identity(before)['sha256'] == 'a8f67eb4822172dea1d417575fadecffa098c19973b03945678324d1897fbf4d'
                and identity(after)['sha256'] == 'fcb9745d6a7354d4e0b27a1bc1a3c4197217ae9672ba71b7d2211c63087f5ba3',
                'unreviewed admission source delta')
        current = after.read_bytes()
        start = current.index(b'/-- The barycentric numerator')
        end = current.index(b'/-- Bellman accumulates every term', start)
        require(current[:start] + current[end:] == before.read_bytes(), 'different admission implementation')
        producer_files[qap] = directory / 'producer'
    result = {}
    for host, (system, arch) in HOSTS.items():
        path = directory / host
        environment = (path / 'environment').read_text().splitlines()
        build = historical['load'](path / 'build.json')
        info = build['build']
        require(environment[:2] == [f'{system} {arch}', build['toolchain']] and
                historical['platform'](info['architecture']) == system and
                historical['architecture'](info['architecture']) == arch and
                info['module'] == 'Tests.SaplingSetupCertificate' and
                info['argv'] == ['lake', '--offline', '--no-ansi', '--fail-fast', 'build', ADMISSION_TARGET],
                f'{host} admission platform or build')
        cwd = Path(info['cwd'])
        actor = cwd / '.lake/build/bin' / ADMISSION_TARGET
        sha, filename = (path / 'actor.sha256').read_text().rstrip('\n').split('  ')
        require(cwd / filename == actor, 'admission actor path')
        link = historical['linked'](path, source, {'actor': {'sha256': sha}}, identity,
                                    lanes=(), target=ADMISSION_TARGET, producer_files=producer_files)
        inputs = historical['unique']((name, digest) for digest, name in
                                     (line.split('  ') for line in environment[4:]))
        runs = {}
        for role, pins in PINS.items():
            argv = (path / f'{role}.argv').read_text().splitlines()
            title = role.title()
            require(len(argv) == 4 and argv[:2] == [str(actor), role] and
                    Path(argv[2]).name == f'{role}.r1cs' and Path(argv[3]).name == f'sapling-{role}.params' and
                    inputs.get(argv[2]) == pins['matrix'] and inputs.get(argv[3]) == pins['parameters'],
                    f'{host} selected {title} invocation')
            expected = (f'Historical {title}: {SHAPES[role][-1]} rows, {pins["bytes"]} parameter bytes; '
                        'matrix and complete parameter digest, exact key prefix, H/L sizes, query headers, '
                        'density rows and fixed key equations checked\n'
                        'Last suffix byte changed, with the entire parameter core intact: selected digest rejected\n')
            require((path / f'{role}.stdout').read_bytes() == expected.encode() and
                    not (path / f'{role}.stderr').stat().st_size, f'{host} {title} admission or suffix control')
            runs[role] = dict(matrix=pins['matrix'], parameters=pins['parameters'], suffixMutation='rejected',
                              **_measurements(path / f'{role}.time', system))
        for label, message in [('foreign', 'invalid Spend matrix'), ('swapped', 'selected Output admission failed'),
                               ('role', f'usage: {ADMISSION_TARGET} (spend|output) MATRIX PARAMETERS')]:
            require(not (path / f'{label}.stdout').stat().st_size and
                    (path / f'{label}.stderr').read_text() == f'uncaught exception: {message}\n',
                    f'{host} {label} negative control')
        result[host] = dict(link=link, runs=runs)
    require(len({row['link']['actor']['sha256'] for row in result.values()}) == len(HOSTS),
            'same admission executable on different architectures')
    return result


def check(root, packet, source):
    """Return deterministic observations on the bundle-local setup packet."""
    root = Path(root).resolve()
    packet, source = (root / packet).resolve(), (root / source).resolve()
    require(packet.is_relative_to(root), 'setup packet must be bundle-local')
    audit = _source_audit(packet, source)
    observations = {}
    phase_one_key_fields = {}
    for kind, pins in PINS.items():
        matrix = read_pinned(packet, f'{kind}.r1cs', pins['matrix'])
        parameters = read_pinned(packet, f'sapling-{kind}.params', pins['parameters'], pins['bytes'])
        require(hashlib.blake2b(parameters).hexdigest() == pins['blake2b512'], f'{kind} SDK parameter BLAKE2b-512')
        key = read_pinned(packet, f'{kind}.vk', pins['vkSha256'])
        report = _check_role(kind, matrix, parameters, key)
        report['matrix'].update(bytes=len(matrix), sha256=pins['matrix'])
        report['parameters'].update(bytes=len(parameters), sha256=pins['parameters'], blake2b512=pins['blake2b512'])
        report['key']['sha256'] = pins['vkSha256']
        observations[kind] = report
        phase_one_key_fields[kind] = key[:2 * G1 + 2 * G2]  # alpha, beta (both groups), gamma
    require(phase_one_key_fields['spend'] == phase_one_key_fields['output'], 'Spend/Output common alpha, beta, gamma')
    return dict(schemaVersion=2, scope='selected public consistency and compiled byte/key admission only',
                publicAdmission=_admissions(packet / 'admission', source),
                historicalSetupStatus='partially checked with named residual', roles=observations,
                sharedAlphaBetaGammaEncoding=True, sourceAudit=audit,
                residual=[
                    'Prime-order membership for every parameter and transcript point and cross-group pairing equations are not checked by this reader.',
                    'The hash chain does not recompute the initial-parameter hash; there are no phase-1 evaluation bases in this packet.',
                    'Contribution pairing equations and H/L inverse-delta updates are not checked.',
                    'Equal/opposite query checks do not establish all ordered A/B evaluations, H/L and IC commitments over the selected QAP, or historical circuit/capture fidelity.',
                    'No phase-1 or phase-2 honesty, erasure, secrecy, or Groth16 knowledge-extraction claim.',
                ])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('root', 'packet', 'source'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.root, args.packet, args.source), indent=2, sort_keys=True))
