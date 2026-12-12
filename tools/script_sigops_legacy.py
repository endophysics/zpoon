"""Bounded regression of the legacy adapter's shared Script/receipt path.

Requires a configured, built copy of the selected zcashd 2.0.7 SDK. Set
ZPOON_LEGACY_SDK to that copy. For a remote SDK also set
ZPOON_LEGACY_SSH_HOST, and optionally ZPOON_LEGACY_FHS to its FHS launcher.
This does not exercise PrimitiveBridge.Bind or a complete block projection.
"""
from contextlib import ExitStack
from hashlib import new, sha256
import os
from pathlib import Path
import re
import shlex
import tarfile

from historical_capture import records, require
from historical_v5_bytes import _strict_equal
from observations import identity
from script_sigops_legacy_launch import Launches, line

SOURCES = ('tools/script_sigops_legacy.py', 'tests/script_sigops_legacy.cpp',
           'tools/script_sigops_legacy_launch.py', 'tests/script_sigops_legacy_evidence.py',
           'crates/historical-native/eras/legacy_script_job.hpp',
           'crates/historical-native/eras/legacy_era_adapter.cpp',
           'crates/historical-native/eras/adapter_common.hpp',
           'crates/historical-native/eras/Makefile')
CASES = ('p2sh-success', 'ordered-prevouts', 'non-p2sh', 'coinbase', 'interpreter-failure')
REQUIRED = CASES + ('zero-return-mutant', 'unguarded-mutant')
REV = '0512e9eb00f97172346e0fac854625d59771e4f7'
ARCHIVE_HASH = '715b82587097c760fb0d491bfe3e1f4717215ceadabe7598807d44fc9081119f'
SDK_SOURCES = ('script/interpreter.cpp', 'script/interpreter.h', 'script/script.cpp',
               'script/script.h', 'primitives/transaction.cpp', 'primitives/transaction.h',
               'consensus/upgrades.cpp', 'consensus/params.cpp', 'pubkey.cpp',
               'crypto/sha256.cpp', 'crypto/sha1.cpp', 'crypto/ripemd160.cpp')
SDK_LIBRARIES = ('libbitcoin_server.a', 'libbitcoin_common.a', 'libbitcoin_util.a',
                 'libzcash.a', 'crypto/libbitcoin_crypto.a',
                 'secp256k1/.libs/libsecp256k1.a', 'univalue/.libs/libunivalue.a',
                 'snark/libsnark.a', 'zcashd')


def transaction(scripts, coinbase=False):
    inputs = []
    for i, script in enumerate(scripts):
        prev = bytes(32) if coinbase else bytes([i + 1]) * 32
        index = 0xffffffff if coinbase else i
        inputs.append(prev + index.to_bytes(4, 'little') + bytes([len(script)]) + script + bytes.fromhex('ffffffff'))
    return (bytes.fromhex('01000000') + bytes([len(inputs)]) + b''.join(inputs) +
            bytes.fromhex('010100000000000000015100000000')).hex()


def fixtures():
    redeem = bytes.fromhex('0063ac6851')  # CHECKSIG is statically counted but unexecuted.
    lock = (b'\xa9\x14' + new('ripemd160', sha256(redeem).digest()).digest() + b'\x87').hex()
    push = bytes([len(redeem)]) + redeem
    job = dict(kind=1, height=1, parentHash='11'*32, blockHash='22'*32,
               rawSha256='33'*32, profileSha256='44'*32, txIndex=1,
               joinSplitIndex=0, previousOutputs=[], sproutFrontier='',
               saplingFrontier='', sproutAnchorTrees=[], history=None)
    def case(scripts, prev, coinbase=False):
        j = dict(job, txIndex=0 if coinbase else 1,
                 previousOutputs=[dict(value=n, scriptPubKey=s) for n, s in prev])
        return {'transaction': transaction(scripts, coinbase), 'job': j}
    return {
        'p2sh-success': case([push], [(10, lock)]),
        'ordered-prevouts': case([b'', push], [(3, '51'), (10, lock)]),
        'non-p2sh': case([push], [(10, redeem.hex())]),
        'coinbase': case([b'\x01\x01'], [], True),
        'interpreter-failure': case([push], [(10, '00')]),
    }


def _headers(header):
    yield 'native', header
    for role, old, new in (
        ('mutant', b'return Receipt(job, true, "ok", sigops);', b'return Receipt(job, true, "ok");'),
        ('unguarded', b'if (script.IsPayToScriptHash()) ', b''),
    ):
        require(header.count(old) == 1, f'cannot construct {role} fault')
        yield role, header.replace(old, new)


def _stage(io):
    sources = io.root / 'crates/historical-native/eras'
    common = {'adapter_common.hpp': (sources / 'adapter_common.hpp').read_bytes(),
              'Makefile': (sources / 'Makefile').read_bytes(),
              'script_sigops_legacy.cpp': (io.root / 'tests/script_sigops_legacy.cpp').read_bytes()}
    inputs = {}
    for role, header in _headers((sources / 'legacy_script_job.hpp').read_bytes()):
        for name, data in {**common, 'legacy_script_job.hpp': header}.items():
            path = f'stage/{role}/{name}'
            io.supply(path, data)
            inputs[path] = sha256(data).hexdigest()
    return inputs


def _schedule(io, archive, *, sdk, host, fhs, build_env):
    require(isinstance(sdk, str) and sdk, 'ZPOON_LEGACY_SDK must name a configured built legacy SDK copy')
    require(all(v is None or (isinstance(v, str) and v) for v in (host, fhs, build_env)),
            'invalid legacy launch configuration')
    selected = identity(archive)
    require(selected['sha256'] == ARCHIVE_HASH, 'legacy source archive mismatch')
    with tarfile.open(archive) as source:
        expected = {p: sha256(source.extractfile(f'zcash-{REV}/src/{p}').read()).hexdigest()
                    for p in SDK_SOURCES}

    def shell(command):
        if build_env:
            command = '. ' + shlex.quote(build_env) + ' && ' + command
        if fhs:
            command = shlex.quote(fhs) + ' -c ' + shlex.quote(command)
        return ['ssh', host, command] if host else ['sh', '-c', command]

    def checksums(role, paths):
        output = io.launch(role, shell(shlex.join(['sha256sum', *paths])))
        rows = output.decode().splitlines()
        require(len(rows) == len(paths), role + ': identity inventory incomplete')
        for path, row in zip(paths, rows, strict=True):
            require(re.fullmatch('[0-9a-f]{64}', row[:64]) and row[64:] == '  ' + path,
                    role + ': wrong checksum path')
        return [row[:64] for row in rows]

    sdk_files = SDK_SOURCES + SDK_LIBRARIES
    hashes = checksums('sdk-identities', [sdk + '/src/' + p for p in sdk_files])
    sdk_hashes = dict(zip(sdk_files, hashes, strict=True))
    require(all(sdk_hashes[p] == digest for p, digest in expected.items()), 'SDK source differs from selected archive')
    config = [sdk + '/src/Makefile', sdk + '/src/config/bitcoin-config.h']
    if build_env:
        config.append(build_env)
    io.launch('toolchain', shell('uname -a && g++ --version && g++ -dumpmachine && sha256sum '
                                 '"$(command -v g++)" "$(g++ -print-prog-name=cc1plus)" ' + shlex.join(config)))

    cases = fixtures()
    requests = io.supply('requests.jsonl', b''.join(line(cases[name]) for name in CASES))
    staged = _stage(io)
    observations = {}
    with ExitStack() as stack:
        work = str(io.out)
        if host:
            created = io.launch('remote-mkdir', ['ssh', host, 'mktemp -d /tmp/zpoon-legacy-sigops.XXXXXXXX'])
            require(re.fullmatch(rb'/tmp/zpoon-legacy-sigops\.[a-zA-Z0-9]{8}\n', created), 'unexpected remote workspace')
            work = created[:-1].decode()
            stack.callback(io.launch, 'cleanup', ['ssh', host, 'rm -r -- ' + work])
            io.launch('upload', ['scp', '-r', str(io.out / 'stage'), host + ':' + work + '/'])
            require(checksums('staged-sources', [work + '/' + p for p in staged]) == list(staged.values()),
                    'different SDK driver sources on remote host')
        for role in ('native', 'mutant', 'unguarded'):
            source = f'{work}/stage/{role}'
            binary = f'{work}/{role}-driver'
            build = ['make', '-C', sdk + '/src', '-f', source + '/Makefile', 'historical-era-adapter',
                     'ERA_ADAPTER_SOURCES=' + source + '/script_sigops_legacy.cpp', 'ERA_ADAPTER_OUTPUT=' + binary]
            io.launch(role + '-build', shell(shlex.join(build)))
            digest, = checksums(role + '-identity', [binary])
            driver = io.file(role + '-driver')
            if host:
                io.launch(role + '-download', ['scp', host + ':' + binary, str(driver)])
            executable = identity(driver, executable=True)
            require(executable['sha256'] == digest, role + ': build output differs from retained driver')
            data = io.launch(role + '-execute', shell(shlex.quote(binary)), stdin=requests, executable=executable)
            rows = records(data)
            require(len(rows) == len(CASES), role + ': wrong receipt count')
            io.supply(role + '-receipts.json', line(rows))
            observations[role] = rows

    frames = io.supply('receipt-wire.jsonl', b''.join(
        line(dict(schemaVersion=2, command='finalize', receipts=[r])) for r in observations['native']))
    probe = identity(io.root / 'lean/.lake/build/bin/script_sigops_probe', executable=True)
    readback = records(io.launch('receipt-wire', [probe['path'], '--receipt-wire'], stdin=frames, executable=probe))
    return dict(schema=2, scope='shared legacy Script job and receipt; not Bind or block projection',
                directory=str(io.out), workspace=work, archive=selected, sdk=sdk, host=host, fhs=fhs, build_env=build_env,
                sdk_sources=expected, sdk_libraries={p: sdk_hashes[p] for p in SDK_LIBRARIES},
                cases=cases, **observations, readback=readback, probe=probe,
                sources=[identity(io.root / p) for p in SOURCES], artifacts=io.inventory())


def run(root: Path, out: Path, archives: Path):
    out.mkdir(parents=True, exist_ok=False)
    io = Launches(root.resolve(), out.resolve(), capture=True)
    evidence = _schedule(io, archives.resolve() / f'zcash-{REV}.tar.gz', sdk=os.getenv('ZPOON_LEGACY_SDK'),
                         host=os.getenv('ZPOON_LEGACY_SSH_HOST'), fhs=os.getenv('ZPOON_LEGACY_FHS'),
                         build_env=os.getenv('ZPOON_LEGACY_ENV'))
    check_evidence(evidence)
    return evidence


def check_evidence(evidence):
    _strict_equal(evidence['schema'], 2, 'legacy schema')
    cases = fixtures()
    _strict_equal(evidence['cases'], cases, 'legacy fixtures')
    require(all(len(evidence[k]) == len(CASES) for k in ('native', 'mutant', 'unguarded', 'readback')),
            'receipt cardinality')
    statuses = [(True, 'ok', 1), (True, 'ok', 1), (True, 'ok', 0),
                (True, 'ok', 0), (False, 'script', 0)]
    for i, (name, status) in enumerate(zip(CASES, statuses, strict=True)):
        receipt = evidence['native'][i]
        _strict_equal(receipt['job'], cases[name]['job'], name + ': job echo')
        _strict_equal([receipt['ok'], receipt['code'], receipt['sigops']], list(status), name + ': status/count')
        _strict_equal(evidence['readback'][i], {'receipts': [{k: receipt[k] for k in ('job', 'ok', 'code', 'sigops')}]},
                      name + ': Lean wire readback')
        _strict_equal(evidence['mutant'][i], dict(receipt, sigops=0), name + ': zero-return mutant')
        charge = 1 if name == 'non-p2sh' else status[2]
        _strict_equal(evidence['unguarded'][i], dict(receipt, sigops=charge), name + ': guard-removal mutant')

    io = Launches(Path(__file__).resolve().parents[1], Path(evidence['directory']).resolve(strict=True), capture=False)
    expected = _schedule(io, Path(evidence['archive']['path']), sdk=evidence['sdk'], host=evidence['host'],
                         fhs=evidence['fhs'], build_env=evidence['build_env'])
    # The enclosing qualification checks the separate, later --legacy-role invocation.
    _strict_equal({k: v for k, v in evidence.items() if k != 'roleLaunch'}, expected, 'legacy')
