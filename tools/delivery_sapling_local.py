"""Read retained standalone Lean equations and compare the selected individual SDK calls.

Only readback runs. Neither the Lean actor nor the SDK worker is executed.
"""

from hashlib import sha256
from pathlib import Path
import re
import runpy
import tomllib


ACTOR_SEAL = '87e74e2edff5d6c8fb503fd1e4b71eaafa25d0952b5e98cc25c095898057d29c'
PRODUCER_LAKEFILE = '7a37c1de57c7dec431018dda6801619abec2ca53a5e86038abb4ae4eb7307f31'
CLOSURES = {
    'fixtures': ('788c2ef52ae79197c931cbf2413fe42548e7071e',
                 'df733d3a00d0612f16300fa1f1b083d78688403ed93d84d7f833a6c382d79e72'),
    'theorem': ('4a4af57a426599158eb093cfd9d594d642124a83',
                'f3e0c7c63ddc4e16143f5ce9c8abeaa109f0caa3c565c45ed479ae7e9988cf25'),
}
LEAN = '6be762c4573d467cf3159beda61a8e74cc269a36'
ORIGINAL_FIXTURES = '../../evidence/04-native/packet/fixtures'
FIXTURE_COMMAND = ['lake', '--offline', 'env', 'lean', '--run',
                   'Tests/Groth16VerifierFixtures.lean', ORIGINAL_FIXTURES]
THEOREM_COMMAND = ['lake', '--offline', '--no-ansi', '--fail-fast', 'build', 'Tests.Groth16VerifierClient']
AUDIT = ('accumulate_point', 'accumulate_subgroup', 'pairing_eq_reference', 'verify_iff',
         'verify_agrees_individual', 'PreparedKey.verify_iff', 'checkSaplingProof_iff',
         'checkSelectedSaplingProof_iff')
ROOTS = ('propext', 'Classical.choice', 'Quot.sound')
FR = int('73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001', 16)


def require(condition, label):
    if not condition:
        raise ValueError(f'Sapling readback: {label}')


def digest(raw):
    return sha256(raw).hexdigest()


def ledger(path, *, seal=None):
    raw = path.read_bytes()
    require(seal is None or digest(raw) == seal, f'{path.name} producer seal')
    result = {}
    for line in raw.decode('ascii').splitlines():
        row = re.fullmatch(r'([0-9a-f]{64})  ([^\s]+)', line)
        require(row is not None, f'{path.name} entry')
        hexdigest, name = row.groups()
        require(name not in result, f'{path.name} repeated entry {name}')
        result[name] = hexdigest
    require(result, f'{path.name} empty ledger')
    return result


def bound_files(path, expected, roles):
    for name, hexdigest in expected.items():
        require(roles['identity'](roles['selected_path'](path, name))['sha256'] == hexdigest,
                f'different bound bytes: {name}')


def sibling_native(root, roles):
    selection = roles['selection'](root)['checkpoint']
    require('groth16-native' in selection, 'missing separately selected individual SDK lane')
    path = roles['selected_path'](root, selection['groth16-native']['packet'], directory=True)
    observed = roles['lane_observation'](root, 'groth16-native')
    return path, observed


def package_config(packet, source, target=None):
    config = (packet / 'producer-lakefile.toml').read_bytes()
    require(digest(config) == PRODUCER_LAKEFILE, 'producer Lake configuration')
    producer = tomllib.loads(config.decode())
    selected = tomllib.loads((source / 'lean/lakefile.toml').read_text())
    # The integration can register new targets, but must not reinterpret these libraries.
    def libraries(config):
        return {r['name']: {k: v for k, v in r.items() if k != 'globs'} for r in config['lean_lib']}
    require(producer['name'] == selected['name'] and producer['require'] == selected['require'] and
            libraries(producer).items() <= libraries(selected).items(), 'selected Lean package configuration')
    if target is not None:
        def entry(config):
            return [r for r in config['lean_exe'] if r['name'] == target]
        require(len(entry(producer)) == 1 and entry(producer) == entry(selected), f'{target} build target')


def _source(packet, actor, source, runs, roles):
    package_config(packet, source)
    summary = {}
    for kind, (revision, seal) in CLOSURES.items():
        path = packet / f'{kind}.closure.sha256'
        closure = ledger(path, seal=seal)
        bound_files(source, closure, roles)
        run = runs[kind]
        require(run['sourceRevision'] == revision and run['runtime'] == 'lean-runtime.txt' and
                run['cwd'] == '02-verifier/lean' and run['env'] == {'LEAN_NUM_THREADS': '2'},
                f'{kind} producer identity')
        name = 'fixture-source.sha256' if kind == 'fixtures' else 'theorem-source.sha256'
        require(run['sourceHashes'] == name and
                all(closure.get(f'lean/{name}') == h for name, h in ledger(actor / name).items()),
                f'{kind} producer source hashes')
        summary[kind] = dict(revision=revision, closureSha256=seal, closureFiles=len(closure))
    summary['leanToolchain'] = (source / 'lean/lean-toolchain').read_text().strip()
    summary['lakeManifest'] = roles['identity'](source / 'lean/lake-manifest.json')['sha256']
    return summary


def _runtime(actor):
    rows = (actor / 'lean-runtime.txt').read_text().splitlines()
    require(len(rows) == 7 and rows[:3] == [
        'Darwin arm64', 'Lake version 5.0.0-src+6be762c (Lean version 4.37.1)',
        f'Lean (version 4.37.1, arm64-apple-darwin24.6.0, commit {LEAN}, Release)',
    ], 'actual Lean platform/toolchain')
    hashes = {}
    for name, arch, pin in zip(('lean', 'lake'), rows[3::2], rows[4::2], strict=True):
        h, location = pin.split('  ', 1)
        require(re.fullmatch(r'[0-9a-f]{64}', h) and Path(location).name == name and
                arch == f'{location}: Mach-O 64-bit executable arm64', f'recorded {name} identity')
        hashes[name] = h
    return dict(platform=rows[0], leanRevision=LEAN, executableSha256=hashes, exportedExecutable=False)


def _stream(actor, run, prefix, argv):
    status, stdout, stderr = (f'{prefix}.{suffix}' for suffix in ('exit-status', 'stdout', 'stderr'))
    require(run['argv'] == argv and run['exitStatus'] == status and run['stdout'] == stdout and
            run['stderr'] == stderr and (actor / status).read_bytes() == b'0\n' and
            (actor / stderr).read_bytes() == b'', f'{prefix} actor success')
    return (actor / stdout).read_text().splitlines()


def _audit(actor, run):
    rows = _stream(actor, run, 'theorem-build', THEOREM_COMMAND)
    audits = []
    for line in rows:
        if 'depends on axioms:' not in line:
            continue
        row = re.fullmatch(r"info: Tests/Groth16VerifierClient\.lean:\d+:\d+: "
                           r"'Zcash\.Primitives\.Groth16\.([\w.]+)' depends on axioms: \[(.*)\]", line)
        require(row is not None and row[2].split(', ') == list(ROOTS), 'unexpected verifier proof roots')
        audits.append(row[1])
    require(tuple(audits) == AUDIT and re.fullmatch(r'Build completed successfully \([1-9]\d* jobs\)\.', rows[-1]),
            'public verifier client execution')
    return dict(examined=audits, roots=list(ROOTS), replayed=False)


def _selected_keys(source, native_packet, native):
    text = (source / 'lean/Zcash/Primitives/Groth16/Keys.lean').read_text()
    block = text.split('def selectedBytes : SaplingCircuitKind → ByteArray', 1)[1]
    halves = re.split(r'^  \| \.(?:spend|output) =>\n', block, maxsplit=2, flags=re.M)
    require(len(halves) == 3, 'local key role literals')
    observed = {}
    for key, body in zip(native['keys'], halves[1:], strict=True):
        role = key['role']
        require(role in {'spend', 'output'} and role not in observed, 'SDK key role')
        values = re.findall(r'ByteOrder\.toBE (48|4) (0x[0-9a-f]+)\)', body)
        data = b''.join(int(n, 16).to_bytes(int(size), 'big') for size, n in values)
        require(data == (native_packet / 'native' / f'{role}.vk').read_bytes() and
                digest(data) == key['vkSha256'], f'{role} same local and SDK VK bytes')
        observed[role] = key['vkSha256']
    return observed


def _vector(actor, source, load):
    vector = load(actor / 'eip2537-pairing-vector.json')
    raw = bytes.fromhex(vector['Input'])
    fixture = (source / 'lean/Tests/Groth16VerifierFixtures.lean').read_text()
    portion = fixture.split('private def checkPairingVector', 1)[1].split('let first := pairing', 1)[0]
    literals = b''.join(int(n, 16).to_bytes(64, 'big') for n in re.findall(r'0x[0-9a-f]+', portion))
    require(len(raw) == 12 * 64 and raw == literals and bytes.fromhex(vector['Expected']) == b'\0' * 31 + b'\1',
            'retained pairing vector and executed coordinates')
    return vector['Name']


def _cases(actor, run, source, native_packet, baseline, roles):
    rows = _stream(actor, run, 'fixtures', FIXTURE_COMMAND)
    require(run['fixtureIndex'] == ORIGINAL_FIXTURES + '/index.json' and
            run['inputHashes'] == 'fixture-inputs.sha256' and run['nativeApplicationBinary'] is None and
            run['pairingVector'] == 'ed875221f0708d5dd52096020423ddbc54185de3:'
            'tests/execution/precompiles/prague/eip2537_bls_12_381_precompiles/vectors/pairing_check_bls.json' and
            rows and rows[0] == 'EIP-2537 nontrivial product, signed control, and IC controls passed',
            'standalone Lean fixture execution')
    expected = [p for c in baseline['cases'] if c['height'] in (108, 425, 429) for p in c['proofs']]
    names = {'index.json'} | {p[field] for p in expected for field in ('proof', 'inputs')}
    hashes = ledger(actor / 'fixture-inputs.sha256')
    prefix = ORIGINAL_FIXTURES + '/'
    require(hashes.keys() == {prefix + name for name in names}, 'exact standalone proof/instance input roster')
    bound_files(native_packet / 'fixtures', {name: hashes[prefix + name] for name in names}, roles)
    sdk = {r['id']: r for r in baseline['native']['verification']}
    require(len(rows) == 1 + len(expected) and expected, 'complete standalone actor row roster')
    observations = []
    for p, line in zip(expected, rows[1:], strict=True):
        ident, role = p['id'], p['role']
        control = ident in ('v5-h108-t0-output-0', 'v6-h429-t1-spend-0')
        require(line == f'{ident}: exact and prepared accepted; controls={str(control).lower()}',
                f'{ident} original Lean verdict')
        request = (native_packet / 'fixtures' / p['inputs']).read_bytes()
        explicit = [request[i:i+32].hex() for i in range(0, len(request), 32)]
        verdict = sdk[ident]
        require(verdict['role'] == role and verdict['proofSha256'] == p['proofSha256'] and
                verdict['inputs'] == explicit and verdict['decoded'] and verdict['verification'] == 'valid',
                f'{ident} like-for-like original individual SDK call')
        item = dict(id=ident, role=role, span=p['span'], proofSha256=p['proofSha256'],
                    inputsSha256=p['inputsSha256'], localExact='accepted', localPrepared='accepted',
                    sdkIndividual=verdict['verification'])
        if control:
            changed = ((int.from_bytes(request[:32], 'little') + 1) % FR).to_bytes(32, 'little').hex()
            require(verdict['wrongInput'] == dict(index=0, value=changed, verification='InvalidProof') and
                    changed != explicit[0], f'{ident} like-for-like changed-input call')
            item['changedFirstScalar'] = dict(index=0, value=changed, local='equation', sdkIndividual='InvalidProof')
        else:
            item['changedFirstScalar'] = dict(local='not observed', sdkIndividual=verdict['wrongInput']['verification'])
        observations.append(item)
    return dict(cases=observations, pairingVector=_vector(actor, source, roles['load']),
                sourceKeys=_selected_keys(source, native_packet, baseline['native']))


def check(root, packet, source):
    root = Path(root).resolve()
    packet, source = (root / packet).resolve(), (root / source).resolve()
    roles = runpy.run_path(str(root / 'read_roles.py'))
    actor = roles['selected_path'](packet, 'lean', directory=True)
    seal = ledger(actor / 'SHA256SUMS', seal=ACTOR_SEAL)
    bound_files(actor, seal, roles)
    runs = {kind: roles['load'](actor / name) for kind, name in
            [('fixtures', 'fixtures-run.json'), ('theorem', 'theorem-build.json')]}
    identity = _source(packet, actor, source, runs, roles)
    native_packet, baseline = sibling_native(root, roles)
    return dict(schemaVersion=1, scope='standalone retained Lean equation and individual SDK observations',
                source=identity, runtime=_runtime(actor), theoremAudit=_audit(actor, runs['theorem']),
                fixtureStdoutSha256=seal['fixtures.stdout'], theoremStdoutSha256=seal['theorem-build.stdout'],
                nativeStdoutSha256=baseline['native']['outputSha256'],
                nativeTruth='individual observations only; verifier meaning remains a premise',
                receiptRoute='not exercised by this actor', setupOrExtraction='not established',
                **_cases(actor, runs['fixtures'], source, native_packet, baseline, roles))
