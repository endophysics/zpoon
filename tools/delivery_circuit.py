"""Read the original Linux SDK capture without executing the producer or a prover."""

import argparse
import hashlib
import json
from pathlib import Path
from struct import Struct
import tarfile
import tomllib


FR = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
CAPTURE_SOURCE = Path('crates/offline-native/src/bin/sapling-circuit-capture.rs')
SHAPES = {
    'output': (1, 6, 7821, 7833, ('nominal', 'zero', 'max-high')),
    'spend': (0, 8, 98638, 98785, ('nominal', 'zero-waiver', 'max-high')),
}
IDENTITIES = {
    'output.r1cs': '007721a9218fbe9fc4108a9bcc1838cdeab1fbd75e03168fd1d54c1523f267a4',
    'spend.r1cs': '40df6ee9d33970dd05acdeb817715e910c806c751a4110dbad45f26c33938c6b',
    'output.names.tsv': '897b860da3103cd6227b036744a7292ca15f6a3770da00f45762fd9a22cfd0d7',
    'spend.names.tsv': 'eb74eb2360d08fcf703d4701e8c4680cbe4047b6624ea9712d7704669bfb4055',
    'output.projection.tsv': '04eb4b877a5af2deba23a319675f7c6e8f92d3556962ed2a8cc898f51f53ea3c',
    'spend.projection.tsv': 'effa972eab0fc7db1716eecf6b119e4fe2b8192e0ec4586c61ecdca3f89ac210',
}
PUBLIC_NAMES = {
    'output': ['cv.u', 'cv.v', 'epk.u', 'epk.v', 'cmu'],
    'spend': ['rk.u', 'rk.v', 'cv.u', 'cv.v', 'anchor', 'nf.lo254', 'nf.hi2'],
}
RELEASES = {
    'sapling-crypto': '0.9.0', 'bellman': '0.15.0', 'groth16': '0.2.2',
    'bls12_381': '0.9.2', 'jubjub': '0.11.1', 'zcash_proofs': '0.31.0',
}
REGISTRY = 'registry+https://github.com/rust-lang/crates.io-index'
TERM = Struct('<BI')
COUNT = Struct('<I')


def require(condition, label):
    if not condition:
        raise ValueError(label)


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def integer(value):
    return int.from_bytes(value, 'little')


def hex_field(value):
    return value.to_bytes(32, 'little').hex()


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8'))


def check_hashes(packet):
    seen = {}
    for line in (packet / 'SHA256SUMS').read_text(encoding='ascii').splitlines():
        digest, relative = line.split('  ', 1)
        path = (packet / relative).resolve()
        require(path.is_relative_to(packet), f'hash outside packet: {relative}')
        name = path.relative_to(packet).as_posix()
        require(name not in seen and sha(path) == digest, f'packet SHA-256: {name}')
        seen[name] = digest
    for name, digest in IDENTITIES.items():
        require(seen.get(name) == digest, f'not the selected SDK artifact: {name}')
    return seen


def check_sdk(packet, source, hashes):
    sdk = read_json(packet / 'SDK.json')
    require(sdk['format'] == 'zpoon-sapling-sdk-capture-v1', 'SDK receipt type')
    require(sdk['producerFeatures'] == ['default', 'fixture-factory'], 'producer feature selection')
    require(sdk['target'] == 'x86_64-unknown-linux-gnu' and sdk['rustRelease'] == '1.91.0', 'SDK toolchain')
    require(sdk['source'] == {'path': CAPTURE_SOURCE.as_posix(), 'sha256': sha(source / CAPTURE_SOURCE)}, 'capture source identity')
    require(all(sdk[k] is False for k in ('historicalParametersReadByCapture', 'setupGenerated', 'proverInvoked')), 'capture scope')
    for key, name in (
        ('producerLockSha256', 'producer-Cargo.lock'), ('producerManifestSha256', 'producer-Cargo.toml'),
        ('captureLockSha256', 'capture-Cargo.lock'), ('captureManifestSha256', 'capture-Cargo.toml'),
        ('captureBinarySha256', 'bin/sapling-circuit-capture'),
    ):
        require(sdk[key] == hashes[name], f'SDK receipt identity: {name}')
    with (packet / 'bin/sapling-circuit-capture').open('rb') as stream:
        elf = stream.read(20)
    require(elf[:6] == b'\x7fELF\x02\x01' and elf[18:20] == b'\x3e\x00', 'capture executable architecture')
    for suffix in ('toml', 'lock'):
        require(sha(source / 'crates' / 'offline-native' / f'Cargo.{suffix}') == hashes[f'producer-Cargo.{suffix}'],
                f'original offline-native Cargo.{suffix}')

    def lock(name):
        with (packet / name).open('rb') as stream:
            entries = tomllib.load(stream)['package']
        return {(p['name'], p['version'], p['source']): p['checksum'] for p in entries if 'source' in p}

    producer_lock = lock('producer-Cargo.lock')
    capture_lock = lock('capture-Cargo.lock')
    require(capture_lock.items() <= producer_lock.items(), 'capture package versions and registry checksums')
    for name, version in RELEASES.items():
        stem = f'{name}-{version}'
        entry = sdk['sdkArchives'][stem]
        expected = producer_lock[name, version, REGISTRY]
        path = f'sdk/{stem}.crate'
        require(entry['archive'] == path and hashes[path] == entry['sha256'] == expected, f'locked SDK archive {stem}')
        with tarfile.open(packet / path, 'r:gz') as archive:
            source_files = {}
            for member in archive:
                relative = member.name.removeprefix(stem + '/')
                if member.isfile() and (relative.startswith('src/') or relative == 'Cargo.toml'):
                    source_files[relative] = hashlib.file_digest(archive.extractfile(member), 'sha256').hexdigest()
        require(source_files == entry['sourceFilesSha256'], f'SDK source digests {stem}')

    # --unit-graph records target and host feature contexts separately, unlike
    # a union of the features printed by `cargo metadata` across all contexts.
    producer = read_json(packet / 'producer-units.json')
    capture = read_json(packet / 'capture-units.json')

    def layout(graph, i):
        u = graph['units'][i]
        return (u['pkg_id'], u['target']['name'], u['mode'], u['platform'], tuple(u['features']))

    def unit(graph, i):
        deps = graph['units'][i]['dependencies']
        return layout(graph, i), frozenset((d['extern_crate_name'], layout(graph, d['index'])) for d in deps)

    selected = {unit(producer, i) for i in range(len(producer['units']))}
    captured = {unit(capture, i) for i in range(len(capture['units'])) if i not in capture['roots']}
    require(captured <= selected, 'capture has a different SDK unit or dependency edge')
    targeted = {}
    for (pkg, _, mode, platform, features), _ in captured:
        if platform == sdk['target'] and mode == 'build':
            name_version = pkg.rsplit('#', 1)[-1]
            for name in RELEASES:
                if name_version == f'{name}@{RELEASES[name]}':
                    targeted[name] = list(features)
    require(set(targeted) == RELEASES.keys() - {'zcash_proofs'}, 'selected captured SDK crates')
    return {
        'target': sdk['target'], 'rustRelease': sdk['rustRelease'],
        'producerLockSha256': sdk['producerLockSha256'], 'captureLockSha256': sdk['captureLockSha256'],
        'captureBinarySha256': sdk['captureBinarySha256'], 'captureSourceSha256': sdk['source']['sha256'],
        'matchingDependencyUnits': len(captured), 'targetSdkFeatures': targeted,
        'historicalParameterIdentitiesOnly': sdk['historicalParameterIdentitiesOnly'],
        'historicalSetupAssociationChecked': False, 'setupGenerated': False, 'proverInvoked': False,
    }


def field_values(path, header, n):
    data = path.read_bytes()
    require(data.startswith(header) and len(data) == len(header) + 32 * n, f'{path.name}: header or length')
    values = tuple(integer(data[i:i + 32]) for i in range(len(header), len(data), 32))
    require(all(v < FR for v in values), f'{path.name}: noncanonical field element')
    return values


def project(packet, kind, sizes):
    names = {slot: [] for slot in sizes}
    for line in (packet / f'{kind}.names.tsv').read_text(encoding='utf-8').splitlines():
        slot, index, diagnostic = line.split('\t', 2)
        require(int(index) == len(names[slot]), f'{kind}: nonsequential {slot}')
        names[slot].append(diagnostic)
    require(all(len(names[k]) == v for k, v in sizes.items()), f'{kind}: missing diagnostic events')
    projections = {}
    for line in (packet / f'{kind}.projection.tsv').read_text(encoding='ascii').splitlines():
        tag, slot, index = line.split('\t')
        index = int(index)
        require(0 <= index < sizes[slot], f'{kind}: projection index {tag}')
        projections.setdefault(tag, []).append((slot, index))
    require(projections['primary'] == [('input', i) for i in range(sizes['input'])], f'{kind}: primary projection')
    return projections, names["row"]


def check_witness(kind, case, obs, values, n_input, n_aux, n_rows, projections):
    items = [hex_field(v) for v in values[:n_input]]
    require(values[0] == 1, f'{kind}-{case}: leading one')
    require(obs['kind'] == kind and obs['case'] == case, 'witness observation identity')
    require(obs['auxiliaryCount'] == n_aux and obs['rowCount'] == n_rows
            and obs['sdkSynthesisRowCount'] == n_rows - n_input, 'witness observation counts')
    require(obs['explicitNames'] == PUBLIC_NAMES[kind] and items == obs['primarySynthesized']
            and items[1:] == obs['explicitSdkNative'], f'{kind}-{case}: ordered SDK public inputs')
    w = obs['witnessSource']

    def projected(tag):
        return [values[n_input + i] for slot, i in projections[tag] if slot == 'aux']

    def bits(tag, n):
        bs = projected(tag)
        require(len(bs) == n and all(b in (0, 1) for b in bs), f'{kind}-{case}: projected {tag}')
        return sum(b << i for i, b in enumerate(bs))

    def encoding(u, v):
        return hex_field(v | ((u & 1) << 255))

    amount = {'nominal': 42, 'zero': 0, 'zero-waiver': 0, 'max-high': 2**64 - 1}[case]
    require(amount == int(w['value']) == bits('value_bits', 64), f'{kind}-{case}: UInt64 value')
    rr = ['rcv', 'rcm', 'esk'] if kind == 'output' else ['rcv', 'rcm', 'ar', 'nsk']
    for label in rr:
        scalar = bits(label + '_bits', 252)
        require(scalar == integer(bytes.fromhex(w[label])), f'{kind}-{case}: {label} bits')
        if case == 'max-high':
            require(scalar >> 251 == 1, f'{kind}-{case}: top randomness bit')
    require(hex_field(bits('gd_repr_bits', 256)) == encoding(*projected('gd_uv')), f'{kind}-{case}: g_d encoding')
    require(hex_field(bits('pkd_repr_bits', 256)) == w['paymentAddress'][22:], f'{kind}-{case}: pk_d encoding')
    require(hex_field(projected('cm_uv')[0]) == w['cmu'], f'{kind}-{case}: cmu projection')
    if kind == 'output':
        _, cvu, cvv, epku, epkv, _ = values[:n_input]
        require(encoding(cvu, cvv) == w['cv'] and encoding(epku, epkv) == w['epk'] and items[5] == w['cmu'],
                f'{kind}-{case}: source Output public input association')
    else:
        _, rku, rkv, cvu, cvv, anchor, lo, hi = values[:n_input]
        nf = integer(bytes.fromhex(w['nullifier']))
        require(encoding(rku, rkv) == w['rk'] and encoding(cvu, cvv) == w['cv'] and items[5] == w['anchor']
                and (lo, hi) == (nf % 2**254, nf >> 254), f'{kind}-{case}: source Spend public input association')
        require(bits('position_bits', 32) == w['position'] and [hex_field(v) for v in projected('path_siblings')] == w['siblingsBottomUp'],
                f'{kind}-{case}: path order and position')
        require(projected('anchor_aux') == [anchor] and [hex_field(v) for v in projected('root_aux')] == [w['computedRoot']],
                f'{kind}-{case}: root and anchor projection')
        require((w['anchor'] != w['computedRoot']) == (amount == 0), f'{kind}-{case}: exercised root guard')
    controls = obs['publicRowChecks']
    require(controls == {k: True for k in ('extraOneRejected', 'missingOneRejected', 'otherKindRejected',
            'swappedCoordinatesOrNullifierLimbsRejected', 'wrongOneRejected')}, f'{kind}-{case}: retained SDK public controls')
    require(obs['setupAndWitnessIdenticalLiteralShape'] is True and obs['allRowsSatisfied'] is True,
            f'{kind}-{case}: retained synthesis receipt')
    return {'case': case, 'value': w['value'], 'primary': items,
            'publicRowChecksFromRun': controls, 'allRetainedEvaluationsRecomputed': True}


def check_shape(packet, kind):
    code, n_input, n_aux, n_rows, cases = SHAPES[kind]
    bound = n_input + n_aux
    projections, row_names = project(packet, kind, {'input': n_input, 'aux': n_aux, 'row': n_rows})
    boundary_rows = {}
    if kind == 'spend':
        base = 'merkle tree hash 0/ul into bits/'
        pack = row_names.index(base + 'unpacking constraint')
        boundary_rows = {row: [[], [], []] for row in range(pack - 255, pack + 1)}
    tag = bytes((code,))
    counts = COUNT.pack(n_input) + COUNT.pack(n_aux)
    header = b'ZPR1CS01' + tag + counts + COUNT.pack(n_rows)
    data = memoryview((packet / f'{kind}.r1cs').read_bytes())
    require(data[:len(header)] == header, f'{kind}: R1CS header/counts')
    assignment, evaluations, observations = [], [], []
    for case in cases:
        name = f'{kind}-{case}'
        a = field_values(packet / (name + '.assignment'), b'ZPRASN01' + tag + counts, bound)
        e = field_values(packet / (name + '.eval'), b'ZPREVL01' + tag + COUNT.pack(n_rows), 3 * n_rows)
        observations.append(check_witness(kind, case, read_json(packet / (name + '.json')), a,
                                          n_input, n_aux, n_rows, projections))
        assignment.append(a)
        evaluations.append(e)

    pos = len(header)
    unpack_count, unpack_term = COUNT.unpack_from, TERM.unpack_from
    n_terms = 0
    for row in range(n_rows):
        start_eval = 3 * row
        product = [1] * len(assignment)
        for column in range(3):
            n, = unpack_count(data, pos)
            pos += COUNT.size
            n_terms += n
            if row >= n_rows - n_input:
                require(n == (column == 0), f'{kind}: density row length')
            sums = [0] * len(assignment)
            for _ in range(n):
                slot, index = unpack_term(data, pos)
                pos += TERM.size
                coeff = integer(data[pos:pos + 32])
                pos += 32
                if slot not in (0, 1) or index >= (n_aux if slot else n_input) or coeff >= FR:
                    raise ValueError(f'{kind}: illegal literal term at row {row}')
                if row >= n_rows - n_input:
                    require((slot, index, coeff) == (0, row - n_rows + n_input, 1), f'{kind}: density row term')
                if row in boundary_rows:
                    boundary_rows[row][column].append((slot, index, coeff))
                i = index + (n_input if slot else 0)
                for j, a in enumerate(assignment):
                    sums[j] += a[i] * coeff
            for j, total in enumerate(sums):
                result = total % FR
                if result != evaluations[j][start_eval + column]:
                    raise ValueError(f'{kind}: wrong {cases[j]} evaluation at row {row}, column {column}')
                if column == 2:
                    if product[j] % FR != result:
                        raise ValueError(f'{kind}: unsatisfied {cases[j]} assignment at row {row}')
                else:
                    product[j] *= result
    require(pos == len(data), f'{kind}: trailing or truncated R1CS bytes')
    result = {'sha256': IDENTITIES[f'{kind}.r1cs'], 'primaryCount': n_input, 'auxiliaryCount': n_aux,
              'rowCount': n_rows, 'literalTerms': n_terms, 'groth16DensityRows': n_input, 'cases': observations}
    if kind == 'spend':
        result['localNonStrictDecomposition'] = check_non_strict(boundary_rows, projections, assignment[0][n_input:])
    return result


def check_non_strict(rows, projections, aux):
    """Check the actual first left Merkle-input bit/pack equations only."""
    indices = [i for slot, i in projections['path_left_bits.0'] if slot == 'aux']
    start, end = min(rows), max(rows)
    require(len(indices) == 255 and end - start == 255, 'Merkle decomposition width')
    for row, i in zip(range(start, end), indices):
        require(rows[row] == [[(0, 0, 1), (1, i, FR - 1)], [(1, i, 1)], []],
                'actual first Merkle-input Boolean row')
    lhs, rhs, packed = rows[end]
    require(not lhs and not rhs and packed[:-1] == [(1, i, 1 << j) for j, i in enumerate(indices)],
            'actual first Merkle-input packing row')
    slot, packed_index, coeff = packed[-1]
    require(slot == 1 and coeff == FR - 1, 'Merkle packing result wire')
    value = aux[packed_index]
    # The nominal SDK witness takes the right branch at depth 0, so its
    # left packing input is the first sibling (1000).
    require(value == 1000 and sum(aux[i] << j for j, i in enumerate(indices)) == value,
            'nominal left Merkle representative')
    alternative = FR + value
    require(alternative.bit_length() <= 255 and (alternative - value) % FR == 0,
            'local noncanonical representative')
    return {'packingRow': end, 'bitWidth': 255, 'sameResidue': str(value),
            'differentBoundedRepresentatives': [str(value), str(alternative)],
            'scope': 'Actual local bit/packing equations only, not a second full Spend assignment.'}


def check_toy_boundaries():
    # These are toy rows, not omissions from the actual Sapling artifact.
    def failures(bit, root, anchor, randomness, commitment, public):
        residuals = {
            'range': bit * (1 - bit),
            'rootGuard': (root - anchor) * bit,
            'publicLink': public - commitment,
            'commitment': bit + 2 * randomness - commitment,
        }
        return [name for name, result in residuals.items() if result % FR]

    cases = {
        'unchangedPositive': ((1, 11, 11, 4, 9, 9), []),
        'zeroRootWaiver': ((0, 11, 13, 4, 8, 8), []),
        'rangeOmission': ((2, 11, 11, 4, 10, 10), ['range']),
        'rootGuardOmission': ((1, 7, 11, 4, 9, 9), ['rootGuard']),
        'publicLinkOmission': ((1, 11, 11, 4, 9, 8), ['publicLink']),
        'commitmentOmission': ((1, 11, 11, 5, 9, 9), ['commitment']),
    }
    observed = {}
    for case, (assignment, expected) in cases.items():
        failed = failures(*assignment)
        require(failed == expected, f'toy control {case}')
        observed[case] = {'failingRowsWithoutOmission': failed}
    return observed


def check(root, packet, source):
    """Return genuine SDK observations and independent bounded validation."""
    root, packet, source = map(lambda p: Path(p).resolve(), (root, packet, source))
    require(packet.is_relative_to(root), 'capture packet must be bundle-local')
    hashes = check_hashes(packet)
    sdk = check_sdk(packet, source, hashes)
    systems = {kind: check_shape(packet, kind) for kind in SHAPES}
    return {'sdk': sdk, 'systems': systems, 'toyControlsOnly': check_toy_boundaries(),
            'scope': 'Honest SDK assignments and exact byte identities; no arbitrary-assignment, setup, or extraction theorem.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet', type=Path)
    parser.add_argument('source', type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.packet.parent, args.packet, args.source), indent=2, sort_keys=True))
