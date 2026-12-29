"""Read the focused Linux SDK proof comparison; do not execute recorded commands.

Usage: python3 -I -S -B tools/delivery_groth16.py ROOT PACKET SOURCE
PACKET and SOURCE can be relative to ROOT. The SDK executable is not required
for readback. For a fresh pilot, build crates/sapling-groth16-observe with its
locked Cargo closure, then pass the directory containing the pinned Sapling
parameter files and redirect packet/native/stdin.jsonl into the executable.
"""

import argparse
from dataclasses import asdict
from hashlib import sha256
from importlib import import_module
import json
from pathlib import Path
import shlex
import sys
import tomllib


PROFILE = 'profiles/configured-regtest-nu7.json'
PROFILE_SHA = 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
ADAPTER = Path('crates/sapling-groth16-observe')
WORKER = 'sapling-groth16-observe'
BASE_LOCK = Path('crates/offline-native/Cargo.lock')
BASE_LOCK_SHA = '4ce6cda7ba17e105bad40cbbb6d5dc6ad42e69f841f81aae156699241290f300'
PARAMETER_PINS_SHA = 'b21df1a8f61a80b8a1d7715bd5da1c25f34d7245396b38caf54ef76f0bd53f2f'
# These are original bindings, not SDK results. The H432 accepted occurrence
# comes from the earlier V4 checked checkpoint, not the NU6.3 prefix campaign.
BLOCKS = {
    108: ('64919c50671edfa0f601485b0927a54c2c8d39afc6342ef54c5192b2fe4eaf78',
          'aa7d04e3e62c18275c3b9a4aebee3262a3e88cdcd4d8aa877138be19365913e7'),
    425: ('20a2cb4e93f44288ae20867427c820854c4b0bf59aa68556dc01bd3f7b3eee3e',
          '2c9852267aa4a41f961604926dbcbacd150f4f836dd700a5a4bf2a6e8a103aa6'),
    429: ('1630bc2ade481891e8044bf38704d25dc9641853c10de395a131425bccc6fe12',
          'b143e0ef4cd01bd0fff5eea922e8df30279d9e969d14910ef27c34cd77985493'),
    432: ('7878fd5e9d30d9a6ff2683d5a57f77100d429aaf8e1d20269fd9f7fef005e1cf',
          '5d0b839a7f39889da995eac65ab3cd40963b7d2e552044a26694249e4dc2b93b'),
}
PREFIX_ACCEPTED_SHA = 'e982fadeba7629b7b13a4d9025eef8d95adec9b29b27ea683e573b5ecd82fe7c'
H432_ACCEPTED_SHA = '341c9472786f78b3eb57dabe11b2877fa83d26ec43ee5818c2ce454a90feec2b'
PREFIX = 'transition-queries/worker'
V4 = 'v4/checked-qualification/checked'
PREFIX_ADVANCE_SHA = 'f976bcaccde6d97deffa52a78332d7df5e831378db104052fa174f833f9de268'
V4_ADVANCE_SHA = '104dc7f6c0eaa7fbf5f146a60a44b4830dc5f85da1ab0706683889624628ac25'
V4_ACCEPTED_SHA = '0f42972239db87558527506e003c0fdba2b6d6c416459fe4516eb370f754704f'
PARAMETERS = (
    ('spend', 47_958_396, 8,
     '8270785a1a0d0bc77196f000ee6d221c9c9894f55307bd9357c3f0105d31ca63991ab91324160d8f53e2bbd3c2633a6eb8bdf5205d822e7f3f73edac51b2b70c',
     'e0e847a3937ce78989e3416e908439a1d853287863645095d5e2bbadeeec9869'),
    ('output', 3_592_860, 6,
     '657e3d38dbb5cb5e7dd2970e8b03d69b4787dd907285b5a7f0790dcc8072f60bf593b32cc2d1c030e00ff5ae64bf84c5c3beb84ddc841d48264b4a171744d028',
     'd7a655f6f58745f17bf5344682d25d15967e39b575d072335e14ace0a871bd0c'),
)


def require(condition, label):
    if not condition:
        raise ValueError(f'Groth16 readback: {label}')


def digest(raw):
    return sha256(raw).hexdigest()


def file_digest(path):
    return digest(path.read_bytes())


def load(path):
    return json.loads(path.read_bytes())


def lines(path):
    return [json.loads(line) for line in path.read_bytes().splitlines()]


def ledger(path):
    rows = [line.split(maxsplit=1) for line in path.read_text().splitlines()]
    result = {name: h for h, name in rows}
    require(len(rows) == len(result) and all(len(h) == 64 for h in result.values()), path.name)
    return result


def bound_json(path, expected):
    raw = path.read_bytes()
    require(digest(raw) == expected, f'{path.name} origin pin')
    return json.loads(raw)


def _reference(tools):
    ref = import_module('sapling_reference')
    for module in (ref, ref.zip244_reference, ref.zip229_reference, ref.v6_reference):
        require(Path(module.__file__).resolve().parent == tools, f'{module.__name__} source selection')
    return ref


def _input_case(path, raw, expected, ref, accepted):
    job, obs, spans = expected.job, expected.observation, expected.source_spans
    start, stop = spans['transaction']
    version, height, ordinal = obs['format'], job['height'], job['txIndex']
    ident = f'v{version}-h{height}-t{ordinal}'
    reference = ref.zip244_reference if version == 5 else ref.zip229_reference
    tx = reference.parse(raw, start, stop)
    txid, auth = reference.txid_tree(tx)['digest'], reference.authorization_tree(tx)['digest']
    tx_bytes = raw[start:stop]
    if height in (425, 429):
        require((job['rawSha256'], ordinal, [start, stop], digest(tx_bytes)) ==
                ref.v6_reference.RETAINED[height][2:], f'{ident} retained NU6.3 coordinates')
    if height == 432:
        actor = accepted['block']['transactions'][ordinal]
        occurrence = accepted['occurrences'][ordinal]
        displayed_txid = bytes.fromhex(txid)[::-1].hex()
        require(actor['hash'] == occurrence['txid'] == displayed_txid and actor['version'] == version
                and actor['authDigest'] == occurrence['authorizationLeaf'] == bytes.fromhex(auth)[::-1].hex()
                and occurrence['span'] == [start, stop], f'{ident} installed occurrence')
    tx_file, bundle_file = f'{ident}.tx.raw', f'{ident}.bundle.json'
    require((path / tx_file).read_bytes() == tx_bytes, f'{ident} exact transaction')
    require(load(path / bundle_file) == asdict(expected), f'{ident} conventional bundle projection')
    proofs, requests = [], []
    for role, arity in (('spend', 7), ('output', 5)):
        for index, value in enumerate(obs[role + 's']):
            occurrence = f'{ident}-{role}-{index}'
            span = spans[role + 's'][index]['proof']
            proof = raw[slice(*span)]
            inputs = bytes.fromhex(''.join(value['inputs']))
            proof_file, input_file = f'{occurrence}.proof.bin', f'{occurrence}.inputs.bin'
            require(proof.hex() == value['proof'] and len(proof) == 192 and
                    (path / proof_file).read_bytes() == proof, f'{occurrence} source proof')
            require(len(value['inputs']) == arity and len(inputs) == 32 * arity and
                    (path / input_file).read_bytes() == inputs, f'{occurrence} exact explicit inputs')
            proofs.append(dict(id=occurrence, role=role, ordinal=index, span=span, arity=arity,
                               proof=proof_file, inputs=input_file, proofSha256=digest(proof),
                               inputsSha256=digest(inputs)))
            req = dict(id=occurrence, role=role, cv=value['cv'], proof=proof.hex(), inputs=value['inputs'])
            if role == 'spend':
                req.update(rk=value['rk'], anchor=obs['anchor'], nullifier=value['nullifier'])
            else:
                req.update(cmu=value['cmu'], epk=value['ephemeralKey'])
            requests.append(req)
    case = dict(id=ident, height=height, format=version, txIndex=ordinal, block=f'h{height}.raw',
                blockHash=job['blockHash'], parentHash=job['parentHash'], blockSha256=job['rawSha256'],
                profile=PROFILE, profileSha256=job['profileSha256'], accepted=f'h{height}.accepted.json',
                bundle=bundle_file, transaction=tx_file, transactionSha256=digest(tx_bytes),
                txSpan=[start, stop], txId=txid, authDigest=auth, proofs=proofs)
    return case, requests


def _producer(logical_path, pin, line):
    return dict(logicalPath=logical_path, fileSha256=pin, line=line)


def _fixtures(path, source, ref):
    raw_profile = (source / PROFILE).read_bytes()
    require(digest(raw_profile) == PROFILE_SHA, 'exact accepted profile')
    prefix_observed = bound_json(path / 'origin/prefix-accepted.json', PREFIX_ACCEPTED_SHA)
    require(prefix_observed['status'] == 'ok' and prefix_observed['height'] == 599, 'retained prefix checkpoint')
    historical = prefix_observed['state']
    require(historical['profile'] == dict(consensus=json.loads(raw_profile)['consensus'],
                                          profileId='configured-regtest-nu7', profileSha256=PROFILE_SHA,
                                          zebraCompatible=True), 'retained selected profile')
    prefix = dict(historical['maps']['prefix'])
    requests, cases = [], []
    for height, (raw_sha, line_sha) in BLOCKS.items():
        raw_path = path / f'h{height}.raw'
        raw = raw_path.read_bytes()
        require(digest(raw) == raw_sha, f'H{height} original block')
        original = bound_json(path / f'origin/h{height}.attempt.jsonl', line_sha)
        attempt = original if height == 432 else original['blocks'][0]
        request, receipts = attempt['request'], attempt['finalize']['receipts']
        require(request['start'] == 0 and request['limit'] == len(raw) and
                bytes.fromhex(request['sourceHex']) == raw, f'H{height} retained original attempt')
        previous = {r['job']['txIndex']: r['job']['previousOutputs'] for r in receipts if r['job']['kind'] == 6}
        expect = ref.read_block(raw, profile_bytes=raw_profile, height=height, previous_outputs=previous)
        require(expect, f'H{height} selected Sapling inventory')
        ref.match_receipts(expect, receipts)
        job = expect[0].job
        if height == 432:
            actor = bound_json(path / 'origin/h432.accepted.jsonl', H432_ACCEPTED_SHA)
            installed, block = actor['installed'], actor['block']
            require(actor['status'] == 'ok' and actor['request'] == request and
                    installed['height'] == height and installed['tip'] == block['hash'] == job['blockHash'] and
                    installed['profileSha256'] == PROFILE_SHA and block['rawSha256'] == raw_sha and
                    block['parentHash'] == job['parentHash'],
                    'H432 prior installed checked history')
            acceptance = {k: actor[k] for k in ('status', 'block', 'occurrences', 'authorizationRoot', 'installed')}
            producer = {'request': _producer(f'{V4}/attempts.jsonl', V4_ADVANCE_SHA, 442),
                        'accepted': _producer(f'{V4}/actor.stdout.jsonl', V4_ACCEPTED_SHA, 443)}
        else:
            require(prefix[height] == dict(height=height, rawSha256=raw_sha, blockHash=job['blockHash'])
                    and prefix[height - 1]['blockHash'] == job['parentHash'], f'H{height} accepted prefix')
            acceptance = dict(status=prefix_observed['status'], selected=prefix[height],
                              parent=prefix[height - 1], checkpointHeight=prefix_observed['height'])
            producer = {'request': _producer(f'{PREFIX}/Prefix-complete/advance.jsonl', PREFIX_ADVANCE_SHA, height),
                        'accepted': _producer(f'{PREFIX}/Prefix-complete/h599.json', PREFIX_ACCEPTED_SHA, 1)}
        require(load(path / f'h{height}.accepted.json') == dict(retainedAttempt=attempt, acceptance=acceptance,
                                                               producer=producer), f'H{height} acceptance projection')
        for entry in expect:
            case, inputs = _input_case(path, raw, entry, ref, acceptance)
            cases.append(case)
            requests.extend(inputs)
    index = dict(schemaVersion=1, explicitInputEncoding='canonical Fr LE32, no leading one',
                 spanConvention='block-relative half-open byte offsets', cases=cases)
    require(load(path / 'index.json') == index, 'complete fixture index')
    require({(c['format'], any(p['role'] == 'spend' for p in c['proofs'])) for c in cases} ==
            {(5, False), (5, True), (6, False), (6, True)}, 'output-only and mixed V5/V6 coverage')
    return cases, requests


def _locks(path, source):
    closure = ledger(path / 'adapter.sha256')
    require(set(closure) == {'Cargo.toml', 'Cargo.lock', 'src/main.rs'} and
            all(file_digest(source / ADAPTER / name) == h for name, h in closure.items()), 'build source closure')
    require(file_digest(source / BASE_LOCK) == BASE_LOCK_SHA, 'selected offline-native lock')
    lock = tomllib.loads((source / ADAPTER / 'Cargo.lock').read_text())['package']
    base_lock = tomllib.loads((source / BASE_LOCK).read_text())['package']
    packages = {(p['name'], p['version'], p['source']): p['checksum'] for p in lock if 'source' in p}
    base = {(p['name'], p['version'], p['source']): p['checksum'] for p in base_lock if 'source' in p}
    require(len(packages) + 1 == len(lock) and packages.items() <= base.items(), 'locked registry subset')
    require({(n, v) for n, v, _ in packages if n in {'groth16', 'bls12_381', 'sapling-crypto'}} ==
            {('groth16', '0.2.2'), ('bls12_381', '0.9.2'), ('sapling-crypto', '0.9.0')}, 'actual SDK versions')
    meta = load(path / 'cargo-metadata.json')
    registry = {(p['name'], p['version'], p['source']) for p in meta['packages'] if p['source'] is not None}
    local = [p for p in meta['packages'] if p['source'] is None]
    require(registry == packages.keys() and len(local) == 1 and local[0]['name'] == WORKER and
            local[0]['id'] == meta['resolve']['root'] and
            {n['id'] for n in meta['resolve']['nodes']} == {p['id'] for p in meta['packages']},
            'resolved standalone closure')
    require(ledger(path / 'registry.sha256') == {f'{n}-{v}.crate': h for (n, v, _), h in packages.items()},
            'registry archive checksums')
    return closure, len(packages)


def _native(path, source, requests, ref):
    run = load(path / 'run.json')
    files = {'adapter.sha256', 'build.stdout', 'build.stderr', 'cargo-metadata.json', 'cargo.txt',
             'executable.elf', 'executable.header', 'executable.sha256', 'platform.txt', 'registry.sha256',
             'rustc.txt', 'stdin.jsonl', 'stdout.jsonl', 'stderr'}
    require(run['schemaVersion'] == 1 and set(run['files']) == files and
            all(file_digest(path / name) == run['files'][name] for name in files), 'raw execution bindings')
    build = ['rustup', 'run', '1.91.0', 'cargo', 'build', '--locked', '--offline', '--jobs', '3']
    require(run['build'] == dict(argv=build, exitCode=0, netOffline=True) and
            shlex.split((path / 'build.command').read_text()) == build and (path / 'build.exit').read_text() == '0\n',
            'locked offline Linux build')
    verify = run['verify']
    require(shlex.split((path / 'verify.command').read_text()) == verify['argv'] and
            len(verify['argv']) == 2 and Path(verify['argv'][0]).name == WORKER and verify['exitCode'] == 0 and
            (path / 'verify.exit').read_text() == '0\n' and (path / 'stderr').read_bytes() == b'', 'SDK launch')
    exe = ledger(path / 'executable.sha256')
    header = (path / 'executable.header').read_bytes()
    require(exe == {WORKER: verify['executableSha256']} and len(header) == 64 and
            header[:7] == b'\x7fELF\x02\x01\x01' and header[18:20] == b'\x3e\x00' and
            (path / 'platform.txt').read_text() == 'Linux x86_64\n', 'Linux x86_64 executable identity')
    rustc, cargo = (path / 'rustc.txt').read_text(), (path / 'cargo.txt').read_text()
    require(rustc.startswith('rustc 1.91.0 ') and cargo.startswith('cargo 1.91.0 ') and
            '\nhost: x86_64-unknown-linux-gnu\n' in rustc, 'selected host/toolchain')
    closure, registry_count = _locks(path, source)
    require(file_digest(path / 'parameter-pins.sha256') == PARAMETER_PINS_SHA, 'parameter source ledger')
    pins = ledger(path / 'parameter-pins.sha256')
    keys = []
    for role, size, ic, blake2b, key_sha in PARAMETERS:
        vk = (path / f'{role}.vk').read_bytes()
        require(len(vk) == 868 + 96 * ic and digest(vk) == key_sha and
                int.from_bytes(vk[864:868], 'big') == ic, f'{role} pinned uncompressed VK prefix')
        keys.append(dict(role=role, parameterSize=size, parameterBlake2b=blake2b,
                         parameterSha256=pins[f'sapling-{role}.params'], vkSize=len(vk), vkSha256=key_sha, icCount=ic))
    require(lines(path / 'stdin.jsonl') == requests, 'original occurrence/request inventory')
    native = lines(path / 'stdout.jsonl')
    expected_header = dict(schemaVersion=1, method='groth16::verify_proof', keys=keys)
    require(native and native[0] == expected_header and len(native) == len(requests) + 1,
            'individual SDK response inventory and parameter/VK pin chain')
    for row, req in zip(native[1:], requests, strict=True):
        n = int.from_bytes(bytes.fromhex(req['inputs'][0]), 'little')
        changed = ((n + 1) % ref.Q).to_bytes(32, 'little').hex()
        expected = dict(id=req['id'], role=req['role'], proofSha256=digest(bytes.fromhex(req['proof'])),
                        inputs=req['inputs'], decoded=True, verification='valid',
                        wrongInput=dict(index=0, value=changed, verification='InvalidProof'))
        require(row == expected and changed != req['inputs'][0], f'{req["id"]} same decoded proof and wrong Fr input')
    return dict(executableSha256=exe[WORKER], platform='Linux x86_64', toolchain='1.91.0',
                adapterFiles=closure, offlineNativeLockSha256=BASE_LOCK_SHA, lockedRegistryPackages=registry_count,
                keys=keys, inputSha256=run['files']['stdin.jsonl'], outputSha256=run['files']['stdout.jsonl'],
                individualAccepted=len(requests), wrongInputInvalidProof=len(requests), verification=native[1:])


def check(root, packet, source):
    """Derive readback observations from source, exact fixtures and Linux streams."""
    root = Path(root)
    packet = (root / packet).resolve()
    source = (root / source).resolve()
    tools = source / 'tools'
    sys.path.insert(0, str(tools))
    try:
        ref = _reference(tools)
        cases, requests = _fixtures(packet / 'fixtures', source, ref)
        return dict(schemaVersion=1, scope='individual Groth16 proof comparison; retained acceptance, no fresh replay',
                    cases=cases, native=_native(packet / 'native', source, requests, ref))
    finally:
        sys.path.pop(0)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('root', 'packet', 'source'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.root, args.packet, args.source), sort_keys=True))
