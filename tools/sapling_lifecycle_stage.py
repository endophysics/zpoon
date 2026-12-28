"""Select unchanged lines from prior captures; does not execute actors or native providers."""

import argparse
import ast
from collections import deque
from hashlib import sha256
import json
from pathlib import Path
import shutil
import tarfile

from sapling_lifecycle_controls import cases, rehash
from sapling_lifecycle_read import CASES, equal, identity, probe, serial
from sapling_lifecycle_witness import require

SOURCE = (
    'requirements/current-contract.json', 'requirements/vendor-zebra.json', 'toolchains.lock.toml',
    'Cargo.lock', 'crates/offline-native/Cargo.lock', 'lean/lean-toolchain', 'lean/lake-manifest.json',
    'crates/offline-native/src/historical/nu63_fixture.rs',
    'crates/offline-native/src/historical/nu5_sapling_tests.rs',
    'crates/offline-native/src/historical/nu5_sapling_adapter.rs',
    'lean/Zcash/Pools/Sapling/Statement/Spec.lean', 'lean/Zcash/Pools/Sapling/Statement/Concrete.lean',
    'lean/Zcash/Primitives/Pedersen/Protocol.lean', 'lean/Zcash/Primitives/SaplingPRF/Spec.lean',
    'lean/Tests/SaplingLifecycleCases.lean',
)


def copy(src, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dest)


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def line_slice(source, dest, mode, size):
    h = sha256()
    count = 0
    rows = [] if mode != 'last' else deque(maxlen=size)
    for i, line in enumerate(source):
        h.update(line)
        count += len(line)
        if (mode == 'first' and i < size or mode == 'last' or
                mode == 'selected' and any(b'"id":"' + key.encode() + b'"' in line for key in size)):
            rows.append((i + 1, line))
    require(rows and (mode != 'selected' or len(rows) == len(size)), 'missing original slice lines')
    write(dest, b''.join(line for _, line in rows))
    return dict(lines=[i for i, _ in rows], original=dict(bytes=count, sha256=h.hexdigest()))


def reader_sources(src, dest, names):
    """Copy the repository-local Python import closure; no installed modules."""
    pending = deque(names)
    read = set()
    while pending:
        name = pending.popleft()
        if name in read:
            continue
        path = src / name
        read.add(name)
        data = path.read_bytes()
        write(dest / name, data)
        for node in ast.walk(ast.parse(data, filename=name)):
            if isinstance(node, ast.Import):
                modules = [alias.name for alias in node.names]
            elif isinstance(node, ast.ImportFrom) and node.module:
                modules = [node.module, *(node.module + '.' + x.name for x in node.names)]
            else:
                continue
            for mod in modules:
                member = mod.replace('.', '/')
                for candidate in (member + '.py', member + '/__init__.py'):
                    if (src / candidate).is_file() and candidate not in read:
                        pending.append(candidate)


def stage(args):
    root = args.output.resolve()
    root.mkdir()
    original = root / 'original'
    slices = {}
    for name in ('blocks.jsonl', 'prefix.index.jsonl'):
        with (args.corpus / name).open('rb') as f:
            slices[name] = line_slice(f, original / name, 'first', 430)
    copy(args.corpus / 'manifest.json', original / 'prefix.producer.json')
    copy(args.corpus / 'profile.json', original / 'profile.json')
    mixed = args.revised / 'mixed'
    for version, caseset in CASES.items():
        key = f'v{version}'
        launch = json.loads((mixed / f'{key}.launch.json').read_bytes())
        for ext in ('stdin', 'stdout'):
            name = f'{key}.{ext}'
            with (mixed / f'{name}.raw').open('rb') as f:
                result = line_slice(f, original / f'{name}.jsonl', 'selected', caseset)
            equal(result['original'], launch['streams'][f'{name}.raw'], 'stale original actor stream ' + name)
            slices[name] = result
        for ext in ('launch.json', 'stderr.raw'):
            copy(mixed / f'{key}.{ext}', original / f'{key}.{ext}')
    # These are retained live captures; phase and build metadata need not be
    # rewritten to this reader revision. Neither tool is invoked by this packet.
    for name in ('standalone-build.json', 'native-compiler.json'):
        copy(args.revised / name, original / name)
    for name in ('initialize.jsonl', 'native.launch.json'):
        copy(mixed / name, original / name)
    with tarfile.open(args.historical, 'r:xz') as tar:
        launch = json.load(tar.extractfile('history.launch.json'))
        for name in ('history.launch.json', 'native-source-closure.json', 'native-compiler.json',
                     'native.launch.json', 'hash-backends.json', 'hash-build-inputs.json', 'inputs/initialize.jsonl'):
            write(original / 'reorg' / name, tar.extractfile(name).read())
        for ext, size in (('stdin', 7), ('stdout', 7), ('stderr', 5)):
            name = f'retained.{ext}.raw'
            result = line_slice(tar.extractfile(name), original / 'reorg' / f'{ext}.jsonl', 'last', size)
            equal(result['original'], launch['launch']['retained']['streams'][name], 'stale original branch stream ' + name)
            slices[f'reorg/{ext}'] = result
    write(original / 'slice-origins.json', serial(slices))
    for name in SOURCE:
        copy(args.source / name, root / 'basis' / name)
    for name in ('argv.json', 'compiler.json', 'stdout', 'stderr', 'exit'):
        copy(args.lean / name, root / 'lean-check' / name)
    reader_sources(args.source / 'tools', root / 'tools', ['sapling_lifecycle_read.py', 'sapling_lifecycle_controls.py'])
    print(seal(root))


def seal(root):
    result = probe(root)
    write(root / 'witness-readback.json', serial(result))
    write(root / 'separation.json', serial(cases(result)))
    return rehash(root)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('source', 'corpus', 'revised', 'historical', 'lean', 'output'):
        parser.add_argument(name, type=Path)
    stage(parser.parse_args())
