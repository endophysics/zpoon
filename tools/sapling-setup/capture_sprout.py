#!/usr/bin/env python3
"""Generate public Sprout examples and check the actual capture without Rust.

From the repository root, with Python 3.12+ and Rust 1.91.0, use absolute
paths A (public archives), B (fresh build directory), F (fixture directory),
and H (capture directory). Omit --fetch when A already has all pinned inputs.

    T=tools/sapling-setup
    W=$(python3 -B "$T/prepare_historical_capture.py" "$A" "$B" --fetch)
    mkdir -p "$H"
    python3 -B "$T/capture_sprout.py" prepare "$F"
    (cd "$W" && cargo +1.91.0 run --offline --locked --release --jobs 2 \
        --features verification --bin historical_capture -- --sprout "$H" "$F")
    python3 -B "$T/capture_sprout.py" check "$H"

The optional independent SDK comparison takes the pinned zcash_proofs crate
archive (e.g. from a populated Cargo cache), a fresh scratch directory, and
the Rust toolchain compatible with the repository's modern SDK:

    python3 -B "$T/capture_sprout.py" compare-sdk "$H" \
        --sdk-archive "$SDK_CRATE" --sdk-build "$SDK_BUILD" --sdk-rust 1.100.1

The witness bytes are deterministic public test data, not extracted or inferred
from accepted transactions or ceremony transcripts. The checker interprets all
ordered terms from the saved matrix, not an in-memory circuit or row receipt.
"""

import argparse
import hashlib
import json
from mmap import ACCESS_READ, mmap
from pathlib import Path
import shutil
from struct import Struct
import subprocess
import sys
import tarfile
import tomllib

from prepare_historical_capture import BLAKE, CIRCUIT, MPC, digest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sprout_tree_reference import DEPTH, compress, empty_root

TAG = 2
FR = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
CAPACITY = FR.bit_length() - 1
MATRIX = Struct('<8sBIII')
ASSIGNMENT = Struct('<8sBII')
COUNT = Struct('<I')
TERM = Struct('<BI32s')
SYNTHESIS_ROWS = 1_989_085  # Original archived test_sprout_constraints.
PRIMARY_COUNT = 10
CASES = ('sprout-nonzero', 'sprout-zero-waiver')
PORTS = ('anchor', 'hSig', 'nf0', 'mac0', 'nf1', 'mac1', 'cm0', 'cm1',
         'vpubOldLE64', 'vpubNewLE64')


def require(condition, label):
    if not condition:
        raise ValueError(label)


def le64(amount):
    return amount.to_bytes(8, 'little')


def prf(domain, secret, suffix):
    return compress(bytes((domain << 4 | secret[0] & 15,)) + secret[1:], suffix)


def commitment(key, amount, rho, randomness):
    return hashlib.sha256(b'\xb0' + key + le64(amount) + rho + randomness).digest()


def root_on_path(leaf, path):
    for sibling, is_right in path:
        leaf = compress(sibling, leaf) if is_right else compress(leaf, sibling)
    return leaf


def example(case):
    waiver = case == 'sprout-zero-waiver'
    vpub_old, vpub_new = (0, 13) if waiver else (11, 0)
    old = (0, 42) if waiver else (23, 31)
    new = (9, 20) if waiver else (17, 48)
    require(vpub_old + sum(old) == vpub_new + sum(new) < 2**64, f'{case}: integer balance')

    def data(label):
        return hashlib.sha256(f'zpoon sprout capture v1/{case}/{label}'.encode()).digest()

    def u252(label):
        value = data(label)
        return bytes((value[0] & 15,)) + value[1:]

    h_sig, phi = data('h_sig'), u252('phi')
    sk = [u252(f'old/{i}/a_sk') for i in range(2)]
    rho = [data(f'old/{i}/rho') for i in range(2)]
    rand = [data(f'old/{i}/r') for i in range(2)]
    old_keys = [prf(0xc, key, bytes(32)) for key in sk]
    leaves = [commitment(old_keys[i], old[i], rho[i], rand[i]) for i in range(2)]
    upper = [(empty_root(level), False) for level in range(1, DEPTH)]
    paths = [[(leaves[1], False), *upper], [(leaves[0], True), *upper]]
    anchor = root_on_path(leaves[0], paths[0])
    if waiver:
        paths[0][0] = (data('waived-sibling'), False)
    roots = [root_on_path(leaves[i], paths[i]) for i in range(2)]
    membership = [root == anchor for root in roots]
    require(membership == [not waiver, True], f'{case}: independently reproduced membership/waiver')

    witness = bytearray(le64(vpub_old) + le64(vpub_new) + anchor + h_sig + phi)
    values = [anchor, h_sig]
    for i, path in enumerate(paths):
        witness.extend(le64(old[i]) + sk[i] + rho[i] + rand[i])
        for sibling, is_right in path:
            witness.extend(sibling + bytes((is_right,)))
        values.extend((prf(0xe, sk[i], rho[i]), prf(4 * i, sk[i], h_sig)))
    for i in range(2):
        pk, r = data(f'new/{i}/a_pk'), data(f'new/{i}/r')
        witness.extend(le64(new[i]) + pk + r)
        values.append(commitment(pk, new[i], prf(2 + 4 * i, phi, h_sig), r))
    values.extend((le64(vpub_old), le64(vpub_new)))
    packed_bytes = b''.join(values)
    require(len(packed_bytes) == 272, f'{case}: public-source size')
    return witness, packed_bytes, dict(
        ports={name: value.hex() for name, value in zip(PORTS, values, strict=True)},
        vpubOld=vpub_old, vpubNew=vpub_new, oldValues=old, newValues=new,
        pathRoots=[root.hex() for root in roots], pathMatchesAnchor=membership,
        historicalEnforcePath=[n != 0 for n in old], balancedTotal=vpub_old + sum(old))


def pack_ports(source):
    bits = [byte >> bit & 1 for byte in source for bit in range(7, -1, -1)]
    return [1, *(sum(bit << i for i, bit in enumerate(bits[start:start + CAPACITY]))
                 for start in range(0, len(bits), CAPACITY))]


def get_assignment(directory, case, primary, auxiliary):
    path = directory / f'{case}.assignment'
    _, source, facts = example(case)
    with path.open('rb') as f, mmap(f.fileno(), 0, access=ACCESS_READ) as data:
        header = ASSIGNMENT.pack(b'ZPRASN01', TAG, primary, auxiliary)
        require(data[:ASSIGNMENT.size] == header, f'{case}: assignment header')
        require(len(data) == ASSIGNMENT.size + (primary + auxiliary) * 32, f'{case}: assignment size')
        values = [int.from_bytes(data[i:i + 32], 'little') for i in range(ASSIGNMENT.size, len(data), 32)]
        require(all(v < FR for v in values), f'{case}: noncanonical assignment value')
        require(values[:primary] == pack_ports(source), f'{case}: exact ordered primary ports')
        facts.update(file=path.name, bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                     primary=[f'{v:064x}' for v in values[:primary]])
    return values, facts


def check_rows(data, assignments, primary, auxiliary, rows):
    pos = MATRIX.size
    get_count, get_term = COUNT.unpack_from, TERM.unpack_from
    first, second = assignments
    terms = 0
    for row in range(rows):
        product1 = product2 = 1
        for column in range(3):
            count, = get_count(data, pos)
            pos += COUNT.size
            terms += count
            density = row - SYNTHESIS_ROWS
            if density >= 0 and count != (column == 0):
                raise ValueError(f'wrong density count at row {row} column {column}')
            sum1 = sum2 = 0
            for _ in range(count):
                tag, index, encoded = get_term(data, pos)
                pos += TERM.size
                coeff = int.from_bytes(encoded, 'little')
                if coeff >= FR:
                    raise ValueError(f'noncanonical field coefficient at row {row} column {column}')
                if tag == 0 and index < primary:
                    wire = index
                elif tag == 1 and index < auxiliary:
                    wire = primary + index
                else:
                    raise ValueError(f'invalid variable index at row {row} column {column}')
                if density >= 0 and (tag, index, coeff) != (0, density, 1):
                    raise ValueError(f'wrong density term at row {row}')
                sum1 += coeff * first[wire]
                sum2 += coeff * second[wire]
            if column != 2:
                product1 *= sum1 % FR
                product2 *= sum2 % FR
            else:
                if (product1 - sum1) % FR:
                    raise ValueError(f'{CASES[0]} does not satisfy row {row}')
                if (product2 - sum2) % FR:
                    raise ValueError(f'{CASES[1]} does not satisfy row {row}')
    require(pos == len(data), 'trailing matrix bytes')
    return terms


def check(directory):
    path = directory / 'sprout.r1cs'
    with path.open('rb') as f, mmap(f.fileno(), 0, access=ACCESS_READ) as data:
        magic, tag, primary, auxiliary, rows = MATRIX.unpack_from(data)
        require((magic, tag, primary, rows) ==
                (b'ZPR1CS01', TAG, PRIMARY_COUNT, SYNTHESIS_ROWS + PRIMARY_COUNT), 'matrix header')
        assignments, observations = zip(*(get_assignment(directory, case, primary, auxiliary) for case in CASES))
        terms = check_rows(data, assignments, primary, auxiliary, rows)
        matrix = dict(file=path.name, bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                      tag=tag, primary=primary, auxiliary=auxiliary, wires=primary + auxiliary,
                      rows=rows, terms=terms, densityRows=primary, evaluationLog2=(rows - 1).bit_length())
    sources = [{"repository": slug, "revision": revision, "archiveSha256": digest}
               for _, slug, revision, digest in (MPC, CIRCUIT, BLAKE)]
    return dict(matrix=matrix, assignments=[dict(facts, checkedRows=rows) for facts in observations],
                sources=dict(archives=sources, verifier='src/bin/verify.rs', circuit='src/circuit/sprout',
                             bellman='0.1.0', pairing='0.14.2', phase2='0.2.2'),
                packing=dict(ports=PORTS, bytes=272, explicitScalars=9, chunkBits=CAPACITY,
                             lastChunkBits=272 * 8 % CAPACITY, sourceByteBits='MSB-first',
                             chunkWeights='little-endian', leadingOne=True))


def compare_sdk(directory, archive, build, rust):
    root = Path(__file__).resolve().parents[2]
    lock = root / 'crates/offline-native/Cargo.lock'
    selected = tomllib.loads(lock.read_text())['package']
    packages = {p['name']: p for p in selected if p['name'] in ('bellman', 'bls12_381', 'group', 'zcash_proofs')}
    sdk = packages.pop('zcash_proofs')
    require(digest(archive) == sdk['checksum'], 'not the pinned SDK crate archive')
    crate = f"zcash_proofs-{sdk['version']}"
    build = build.resolve()
    build.mkdir(parents=True)
    source = build / 'src'
    source.mkdir()
    prefix = f'{crate}/src/circuit/sprout/'
    with tarfile.open(archive, 'r:gz') as tar:
        tar.extractall(build, members=(member for member in tar if member.name.startswith(prefix)), filter='data')
    (build / prefix).rename(source / 'sprout')
    shutil.copyfile(Path(__file__).with_name('sdk_sprout_compare.rs'), source / 'main.rs')
    (build / 'Cargo.toml').write_text('''[package]
name = "sprout-sdk-compare"
version = "0.0.0"
edition = "2021"
[dependencies]
''' + ''.join(f'{name} = "={p["version"]}"\n' for name, p in packages.items()))
    shutil.copyfile(lock, build / 'Cargo.lock')
    cargo = ['cargo', f'+{rust}']
    # Select only the dependencies reachable from the unmodified Sprout module.
    # Require the reduced lock to use exactly the selected SDK's package identities.
    subprocess.run([*cargo, 'metadata', '--offline', '--format-version', '1'], cwd=build, check=True,
                   stdout=subprocess.DEVNULL)
    retained = tomllib.loads((build / 'Cargo.lock').read_text())['package']
    keys = ('name', 'version', 'source', 'checksum')
    old = {tuple(p.get(k) for k in keys) for p in selected}
    require(all(tuple(p.get(k) for k in keys) in old
                for p in retained if p['name'] != 'sprout-sdk-compare'), 'SDK dependency identities changed')
    print(f"{crate} SHA-256 {sdk['checksum']}", flush=True)
    subprocess.run([*cargo, 'run', '--offline', '--locked', '--release', '--jobs', '2', '--',
                    directory.resolve() / 'sprout.r1cs'], cwd=build, check=True)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument('action', choices=('prepare', 'check', 'compare-sdk'))
    cli.add_argument('directory', type=Path)
    cli.add_argument('--sdk-archive', type=Path)
    cli.add_argument('--sdk-build', type=Path)
    cli.add_argument('--sdk-rust')
    args = cli.parse_args()
    if args.action == 'prepare':
        args.directory.mkdir(parents=True, exist_ok=True)
        for name in CASES:
            witness, _, _ = example(name)
            (args.directory / f'{name}.witness').write_bytes(witness)
    elif args.action == 'check':
        print(json.dumps(check(args.directory), indent=2))
    else:
        if not (args.sdk_archive and args.sdk_build and args.sdk_rust):
            cli.error('compare-sdk requires --sdk-archive, --sdk-build and --sdk-rust')
        compare_sdk(args.directory, args.sdk_archive, args.sdk_build, args.sdk_rust)
