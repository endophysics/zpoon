"""Check a locked Linux SDK capture without executing the producer or a prover."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
from posixpath import normpath
from struct import Struct
import tarfile
import tomllib
from urllib.parse import unquote


FR = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
PRODUCER_DIR = Path('crates/offline-native')
CAPTURE_SOURCE = PRODUCER_DIR / 'src/bin/sapling-circuit-capture.rs'
SHAPES = {
    'output': (1, 6, 7821, 7833, ('nominal', 'zero', 'max-high')),
    'spend': (0, 8, 98638, 98785, ('nominal', 'zero-waiver', 'max-high')),
}
IDENTITIES = {
    'output.r1cs': '007721a9218fbe9fc4108a9bcc1838cdeab1fbd75e03168fd1d54c1523f267a4',
    'spend.r1cs': '40df6ee9d33970dd05acdeb817715e910c806c751a4110dbad45f26c33938c6b',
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


def _recorder_root(graph, label, package, directory, bin_path, platform, features):
    roots = graph['roots']
    units = graph['units']
    require(len(roots) == 1 and type(roots[0]) is int and 0 <= roots[0] < len(units),
            f'{label} must have one recorder root')
    index = roots[0]
    root = units[index]
    location, _, fragment = root['pkg_id'].rpartition('#')
    prefix = 'path+file://'
    package_dir = PurePosixPath(unquote(location.removeprefix(prefix)))
    name, version = package['name'], package['version']
    require(location.startswith(prefix + '/') and package_dir.name == directory
            and fragment == (version if directory == name else f'{name}@{version}'),
            f'{label} recorder root package')
    target = root['target']
    require(root['platform'] == platform and root['mode'] == 'build' and root['features'] == features
            and target['name'] == CAPTURE_SOURCE.stem and target['kind'] == target['crate_types'] == ['bin']
            and target['edition'] == package['edition'], f'{label} recorder root build target')
    # The graph describes the producer's filesystem, not the reader's.
    require(normpath(target['src_path']) == normpath(package_dir / bin_path), f'{label} recorder root source')

    direct = {}
    for dep in root['dependencies']:
        alias, i = dep['extern_crate_name'], dep['index']
        require(alias not in direct and type(i) is int and 0 <= i < len(units),
                f'{label} recorder direct dependency: {alias}')
        direct[alias] = i
    return index, direct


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
        require(sha(source / PRODUCER_DIR / f'Cargo.{suffix}') == hashes[f'producer-Cargo.{suffix}'],
                f'original offline-native Cargo.{suffix}')

    def cargo(name):
        with (packet / name).open('rb') as stream:
            return tomllib.load(stream)

    def lock(name):
        return {(p['name'], p['version'], p['source']): p['checksum']
                for p in cargo(name)['package'] if 'source' in p}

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
    require({'producer-units.json', 'capture-units.json'} <= hashes.keys(), 'SDK unit graphs must be sealed')
    producer = read_json(packet / 'producer-units.json')
    capture = read_json(packet / 'capture-units.json')
    manifest = cargo('capture-Cargo.toml')
    bins = manifest['bin']
    bin_path = PurePosixPath('..') / CAPTURE_SOURCE.as_posix()
    require(manifest['package']['name'] == CAPTURE_SOURCE.stem and len(bins) == 1
            and bins[0]['name'] == CAPTURE_SOURCE.stem and PurePosixPath(bins[0]['path']) == bin_path,
            'capture manifest recorder binary')
    capture_root, direct = _recorder_root(capture, 'capture', manifest['package'], 'capture-build',
                                         bin_path, sdk['target'], [])
    _, producer_direct = _recorder_root(producer, 'producer', cargo('producer-Cargo.toml')['package'],
                                       PRODUCER_DIR.name, CAPTURE_SOURCE.relative_to(PRODUCER_DIR),
                                       sdk['target'], sdk['producerFeatures'])

    # Only normal dependencies are linked into this binary; the manifest's
    # build-dependencies pin feature contexts without being recorder externs.
    declared = {name.replace('-', '_'): spec for name, spec in manifest['dependencies'].items()}
    require(direct.keys() == declared.keys(), 'capture recorder direct dependency inventory')
    for alias, i in direct.items():
        spec = declared[alias]
        name, version = spec['package'], spec['version'].removeprefix('=')
        u = capture['units'][i]
        require(spec['version'] == f'={version}' and (name, version, REGISTRY) in capture_lock
                and u['pkg_id'] == f'{REGISTRY}#{name}@{version}' and u['mode'] == 'build'
                and u['platform'] == sdk['target'] and u['target']['name'] == name.replace('-', '_')
                and u['target']['kind'] == u['target']['crate_types'] == ['lib']
                and set(u['features']) == set(spec['features']), f'capture recorder direct dependency: {alias}')

    def layout(graph, i):
        u = graph['units'][i]
        return (u['pkg_id'], u['target']['name'], u['mode'], u['platform'], tuple(u['features']))

    def unit(graph, i):
        deps = graph['units'][i]['dependencies']
        return layout(graph, i), frozenset((d['extern_crate_name'], layout(graph, d['index'])) for d in deps)

    selected = {unit(producer, i) for i in range(len(producer['units']))}
    captured = {unit(capture, i) for i in range(len(capture['units'])) if i != capture_root}
    require(captured <= selected, 'capture has a different SDK unit or dependency edge')
    require(all(pkg != f"{REGISTRY}#zcash_proofs@{RELEASES['zcash_proofs']}"
                for (pkg, _, mode, platform, _), _ in captured if platform == sdk['target'] and mode == 'build'),
            'capture must not build the historical parameter provider')
    targeted = {}
    for name, version in RELEASES.items():
        if name == 'zcash_proofs':
            continue
        alias = name.replace('-', '_')
        require(alias in direct and alias in producer_direct, f'recorder direct SDK dependency: {name}')
        capture_index, producer_index = direct[alias], producer_direct[alias]
        sdk_unit = capture['units'][capture_index]
        require(sdk_unit['pkg_id'] == f'{REGISTRY}#{name}@{version}'
                and unit(capture, capture_index) == unit(producer, producer_index),
                f'recorder direct SDK dependency: {name}')
        for target in (sdk_unit['target'], producer['units'][producer_index]['target']):
            dep_source = PurePosixPath(target['src_path'])
            require(dep_source.is_absolute() and dep_source.parts[-3:] == (f'{name}-{version}', 'src', 'lib.rs'),
                    f'recorder direct SDK source: {name}')
        targeted[name] = sdk_unit['features']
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
    # The packet pins the exact projection bytes. Independently validate the
    # shape needed by the reader, without opening the diagnostic names file.
    aux = {'value_bits': 64, 'rcv_bits': 252, 'rcm_bits': 252,
           'gd_uv': 2, 'gd_repr_bits': 256, 'cm_uv': 2, 'pkd_repr_bits': 256}
    rows = {'note_hash_rows': 982, 'density_rows': sizes['input']}
    if kind == 'output':
        aux['esk_bits'] = 252
        rows['epk_rows'] = 3265
    else:
        aux.update(ar_bits=252, nsk_bits=252, ak_uv=2, ak_repr_bits=256,
                   nk_repr_bits=256, rho_repr_bits=256, blake_ivk_raw_bits=256,
                   blake_nf_raw_bits=256, anchor_aux=1, root_aux=1,
                   position_bits=32, path_siblings=32)
        rows.update(blake_ivk_rows=21006, blake_nf_rows=21006,
                    pack_nullifier_rows=2, conditional_root=1)
        for depth in range(32):
            aux[f'path_left_bits.{depth}'] = aux[f'path_right_bits.{depth}'] = 255
            rows[f'path_rows.{depth}'] = 1382
    shape = {'primary': ('input', sizes['input']),
             **{k: ('aux', n) for k, n in aux.items()},
             **{k: ('row', n) for k, n in rows.items()}}
    projections = {tag: [] for tag in shape}
    for line in (packet / f'{kind}.projection.tsv').read_text(encoding='ascii').splitlines():
        tag, slot, index = line.split('\t')
        index = int(index)
        require(tag in shape and slot == shape[tag][0] and 0 <= index < sizes[slot],
                f'{kind}: projection slot/index {tag}')
        projections[tag].append(index)
    for tag, (_, n) in shape.items():
        indices = projections[tag]
        require(len(indices) == n and len(set(indices)) == n, f'{kind}: projection width/uniqueness {tag}')
        if tag in rows:
            require(all(i == indices[0] + j for j, i in enumerate(indices)), f'{kind}: row projection order {tag}')
    require(projections['primary'] == list(range(sizes['input'])), f'{kind}: primary projection')
    require(projections['density_rows'][0] == sizes['row'] - sizes['input'], f'{kind}: density projection')
    return projections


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
        return [values[n_input + i] for i in projections[tag]]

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


ONE = (0, 0, 1)


def aux_term(i, coeff=1):
    return (1, i, coeff % FR)


def bit_row(i):
    return ([ONE, aux_term(i, -1)], [aux_term(i)], [])


def packed_bits(indices):
    return [aux_term(i, 1 << j) for j, i in enumerate(indices)]


def pack_row(indices, out):
    return ([], [], packed_bits(indices) + [aux_term(out, -1)])


def public_link(slot, i):
    return ([(0, slot, 1)], [ONE], [aux_term(i)])


def addition_u(i):
    return ([ONE, aux_term(i - 1)], [aux_term(i)], [aux_term(i - 3), aux_term(i - 2)])


def literal_layout(kind, p):
    """Literal layout checks for the projected boundary wires and control rows."""
    bit_starts, public, gd_pack = {
        'output': ({'value_bits': 0, 'rcv_bits': 255, 'esk_bits': 2061,
                    'pkd_repr_bits': 5580, 'rcm_bits': 6818},
                   ((1263, 1261), (1264, 1262), (5578, 5573), (5579, 5574)), 1672),
        'spend': ({'value_bits': 27862, 'rcv_bits': 28117, 'ar_bits': 20,
                   'nsk_bits': 1030, 'rcm_bits': 31661},
                  ((1028, 1027), (1029, 1028), (29125, 29073), (29126, 29074)), 29514),
    }[kind]
    for tag, start in bit_starts.items():
        for j, i in enumerate(p[tag]):
            yield start + j, bit_row(i)
    for slot, (row, i) in enumerate(public, 1):
        yield row, public_link(slot, i)
    for slot, row in enumerate(p['density_rows']):
        yield row, ([(0, slot, 1)], [], [])

    def repr_rows(tag, row, u, v):
        *v_bits, sign = p[tag]
        # Both strict decompositions have the same allocation schedule. The
        # first LE u bit is the compression sign; helper bits are not packed.
        u_bits = [i - 387 for i in v_bits]
        require(u_bits[0] == sign and min(u_bits) >= 0, f'{kind}: representation sign {tag}')
        yield row, pack_row(u_bits, u)
        yield row + 388, pack_row(v_bits, v)

    yield from repr_rows('gd_repr_bits', gd_pack, *p['gd_uv'])
    if kind == 'output':
        cmu = p['cm_uv'][0]
        link = p['density_rows'][0] - 1
        yield link - 2, addition_u(cmu)
        yield link, public_link(5, cmu)
        return

    yield from repr_rows('ak_repr_bits', 2419, *p['ak_uv'])
    yield from repr_rows('nk_repr_bits', 3195, 2029, 2030)
    yield from repr_rows('pkd_repr_bits', 30290, 27810, 27811)
    yield from repr_rows('rho_repr_bits', 77380, 76902, 76903)
    root, = p['root_aux']
    anchor, = p['anchor_aux']
    root_row, = p['conditional_root']
    yield root_row, ([aux_term(root), aux_term(anchor, -1)], packed_bits(p['value_bits']), [])
    yield root_row + 1, public_link(5, anchor)

    # The final BLAKE XOR allocations are not all returned with positive
    # polarity. Check the literal LC (including each separate constant term).
    inverted = 0xbe87787b42b533b3b05688c910e527b5a54ff53a3c6ef372bb67ae856b08e647
    digest = p['blake_nf_raw_bits']
    for slot, row, start, stop in zip((6, 7), p['pack_nullifier_rows'], (0, 254), (254, 256)):
        terms = []
        for j in range(start, stop):
            weight = 1 << (j - start)
            if (inverted >> j) & 1:
                terms.extend([(0, 0, weight), aux_term(digest[j], -weight)])
            else:
                terms.append(aux_term(digest[j], weight))
        yield row, (terms, [ONE], [(0, slot, 1)])

    node = p['cm_uv'][0]
    for depth, (position, sibling) in enumerate(zip(p['position_bits'], p['path_siblings'])):
        path = p[f'path_rows.{depth}']
        start, end = path[0], path[-1]
        left, right = sibling + 1, sibling + 2
        yield start, bit_row(position)
        yield start + 1, ([aux_term(node), aux_term(sibling, -1)], [aux_term(position)],
                          [aux_term(node), aux_term(left, -1)])
        yield start + 2, ([aux_term(sibling), aux_term(node, -1)], [aux_term(position)],
                          [aux_term(sibling), aux_term(right, -1)])
        for offset, side, result in [(3, 'left', left), (259, 'right', right)]:
            indices = p[f'path_{side}_bits.{depth}']
            for j, i in enumerate(indices):
                yield start + offset + j, bit_row(i)
            yield start + offset + 255, pack_row(indices, result)
        node = p['position_bits'][depth + 1] - 2 if depth + 1 < 32 else root
        yield end - 1, addition_u(node)


def check_shape(packet, kind):
    code, n_input, n_aux, n_rows, cases = SHAPES[kind]
    bound = n_input + n_aux
    projections = project(packet, kind, {'input': n_input, 'aux': n_aux, 'row': n_rows})
    literal_rows = {}
    for row, literal in literal_layout(kind, projections):
        require(0 <= row < n_rows and row not in literal_rows, f'{kind}: projected literal row {row}')
        literal_rows[row] = literal
    if kind == 'output':
        link = projections['density_rows'][0] - 1
        controls = [('cmuPublicShift', (), [link]),
                    ('cmuLinkedShift', ('cm_uv',), [link - 2])]
    else:
        controls = [('anchorLinkedShift', ('anchor_aux',), projections['conditional_root'])]
    touches = {5: list(range(len(controls)))}
    for j, (_, aux_tags, _) in enumerate(controls):
        for name in aux_tags:
            touches.setdefault(n_input + projections[name][0], []).append(j)
    failed = [[[] for _ in cases] for _ in controls]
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
        literal = literal_rows.get(row)
        deltas = None
        for column in range(3):
            n, = unpack_count(data, pos)
            pos += COUNT.size
            n_terms += n
            if literal is not None:
                require(n == len(literal[column]), f'{kind}: literal length at row {row}, column {column}')
            sums = [0] * len(assignment)
            for t in range(n):
                slot, index = unpack_term(data, pos)
                pos += TERM.size
                coeff = integer(data[pos:pos + 32])
                pos += 32
                if slot not in (0, 1) or index >= (n_aux if slot else n_input) or coeff >= FR:
                    raise ValueError(f'{kind}: illegal literal term at row {row}')
                if literal is not None:
                    require((slot, index, coeff) == literal[column][t],
                            f'{kind}: literal term at row {row}, column {column}, term {t}')
                i = index + (n_input if slot else 0)
                hit = touches.get(i)
                if hit is not None:
                    if deltas is None:
                        deltas = [[0, 0, 0] for _ in controls]
                    for j in hit:
                        deltas[j][column] += coeff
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
        # By linearity, these deltas give the exact A/B/C evaluations after
        # changing a wire by +1. Rows not touching a changed wire retain the
        # satisfaction just checked above, including the input density tail.
        if deltas is not None:
            for j, (da, db, dc) in enumerate(deltas):
                for k, e in enumerate(evaluations):
                    a, b, c = e[start_eval:start_eval + 3]
                    if ((a + da) * (b + db) - c - dc) % FR:
                        failed[j][k].append(row)
    require(pos == len(data), f'{kind}: trailing or truncated R1CS bytes')
    actual_controls = {}
    for j, (name, aux_tags, expected) in enumerate(controls):
        for case, rows in zip(cases, failed[j]):
            require(rows == ([] if case == 'zero-waiver' else expected), f'{kind}-{case}: {name} rows: {rows}')
        actual_controls[name] = {
            'inputIncremented': 5,
            'auxiliariesIncremented': {tag: projections[tag][0] for tag in aux_tags},
            'failingRowsWithoutOmission': dict(zip(cases, failed[j])),
        }
    result = {'primaryCount': n_input, 'auxiliaryCount': n_aux, 'rowCount': n_rows, 'literalTerms': n_terms,
              'groth16DensityRows': n_input, 'cases': observations, 'selectedMatrixControls': actual_controls}
    if kind == 'spend':
        result['localNonStrictDecomposition'] = check_non_strict(literal_rows, projections, assignment[0][n_input:])
    return result


def check_non_strict(rows, projections, aux):
    """Exercise the checked first left Merkle-input bit/packing slice."""
    indices = projections['path_left_bits.0']
    start = projections['path_rows.0'][0] + 3
    pack = start + len(indices)
    out = rows[pack][2][-1][1]
    value = aux[out]
    # The nominal SDK witness takes the right branch at depth 0, so its
    # left packing input is the first sibling (1000).
    require(value == 1000 and sum(aux[i] << j for j, i in enumerate(indices)) == value,
            'nominal left Merkle representative')
    alternative = FR + value
    require(alternative.bit_length() <= 255, 'local noncanonical representative width')

    def failures(bits, packed):
        values = {**dict(zip(indices, bits)), out: packed}
        failed = []
        for r in range(start, pack + 1):
            a, b, c = (sum((values[i] if slot else 1) * coeff for slot, i, coeff in lc) for lc in rows[r])
            if (a * b - c) % FR:
                failed.append(r)
        return failed

    for represented in (value, alternative):
        bits = [(represented >> j) & 1 for j in range(len(indices))]
        require(not failures(bits, value), 'local Merkle decomposition equivalence')
    # Preserve the local packing equation while changing one bit to two.
    bits = [2, *((value >> j) & 1 for j in range(1, len(indices)))]
    failed = failures(bits, value + 2 - (value & 1))
    require(failed == [start], 'local Merkle range control')
    return {'packingRow': pack, 'bitWidth': 255, 'sameResidue': str(value),
            'differentBoundedRepresentatives': [str(value), str(alternative)],
            'rangeControlFailingRows': failed,
            'scope': 'Actual local bit/packing equations only, not a second full Spend assignment.'}


def check(root, packet, source):
    """Return genuine SDK observations and independent bounded validation."""
    root, packet, source = map(lambda p: Path(p).resolve(), (root, packet, source))
    require(packet.is_relative_to(root), 'capture packet must be bundle-local')
    hashes = check_hashes(packet)
    sdk = check_sdk(packet, source, hashes)
    systems = {kind: dict(check_shape(packet, kind), sha256=hashes[f'{kind}.r1cs']) for kind in SHAPES}
    return {'sdk': sdk, 'systems': systems,
            'scope': 'Honest SDK assignments, exact byte identities, and selected row controls; no arbitrary-assignment, setup, or extraction theorem.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet', type=Path)
    parser.add_argument('source', type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.packet.parent, args.packet, args.source), indent=2, sort_keys=True))
