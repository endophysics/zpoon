"""Read the retained Darwin Sapling comparison route, without replaying it."""

from hashlib import blake2b
from pathlib import Path
import re
import runpy
import shlex


REVISION = '1f04c1e886a75aaaace3559ca174490785382de3'
SOURCE_SEAL = '0fec1ffdc2c6693121219c6329a780b5f7fac10bc3371368fa6221b824fab715'
EXECUTION_SEAL = '084a477ecca55ed89d42915fe09502d01c1cb1368ed03cc34022ac7704a7c738'
ORIGIN = {
    'worker.stdin.raw': '5809f0fe57864a2d0ed51d59ae0e26a1b61e958ff4525e757cf3c94fe1481684',
    'h107.actor.jsonl': 'f26a85add7d191da4c96fefdecdc45a4b0ec48916ea3a88e4555603666ca3390',
    'h108.actor.jsonl': 'b4be80b240a59d4d40ffb73ffe56ab8f23c886ebb04ee6be43d309ad9d98a9b1',
    'launches.json': 'b5b77eba965bccf5a6e7153fd03ab6f99c516bee09f291420bb477e254167b38',
}
PROVIDERS = {'blake2b256-batch', 'historical-canopy-reference', 'sha256-batch', 'redjubjub_history'}
INPUTS = '../../evidence/02-route/packet/fixtures'
ROOTS = ('propext', 'Classical.choice', 'Quot.sound')
PUBLIC = (
    'Zcash.Primitives.Groth16.checkSaplingProof_iff',
    'Zcash.Validation.Historical.SaplingGroth16.Finished.useAt',
    'Zcash.Validation.Historical.SaplingGroth16.Use.originalSpend',
    'Zcash.Validation.Historical.SaplingGroth16.Use.originalOutput',
    'Zcash.Validation.Historical.SaplingGroth16.Retained.saplingUse',
)


def require(condition, label):
    if not condition:
        raise ValueError(f'Sapling mixed readback: {label}')


def _execution(execdir):
    commands = {}
    for name in ('route', 'public', 'cli-build', 'cli'):
        require((execdir / f'{name}.status').read_bytes() == b'0\n' and
                (execdir / f'{name}.stderr').read_bytes() == b'', f'{name} actor success')
        cwd, arguments = (execdir / f'{name}.argv').read_text().split('\n', 1)
        require(cwd.startswith('cwd=') and Path(cwd[4:]).parts[-2:] == ('02-route', 'lean'), f'{name} actor cwd')
        commands[name] = shlex.split(arguments)
    exe = '.lake/build/bin/redjubjub_history'
    route, cli = commands['route'], commands['cli']
    require(len(route) == 11 and route[:-2] == ['LEAN_NUM_THREADS=2', 'lake', '--offline', 'env', 'lean', '--run',
                                               '../tools/groth16/Route.lean', INPUTS, INPUTS + '/h107-compat.jsonl'] and
            len(cli) == 9 and cli == [exe, cli[1], route[-2], '--local-groth16', INPUTS + '/initialize.jsonl',
                                      '--note-tree', route[-1], '<', '/dev/null'], 'actual route and CLI command')
    require(commands['public'] == ['LEAN_NUM_THREADS=2', 'lake', '--offline', 'env', 'lean',
                                    '../tools/groth16/Public.lean'] and
            commands['cli-build'] == ['LEAN_NUM_THREADS=2', 'lake', '--offline', '--no-ansi', '--fail-fast',
                                       'build', 'redjubjub_history'], 'public client and CLI build commands')
    build = (execdir / 'cli-build.stdout').read_text().splitlines()
    require(any('Built redjubjub_history:exe' in line for line in build) and
            re.fullmatch(r'Build completed successfully \([1-9]\d* jobs\)\.', build[-1]), 'actual CLI linker output')
    return dict(zip(('redjubjub_history', 'sha256-batch', 'blake2b256-batch', 'historical-canopy-reference'),
                    (exe, cli[1], *route[-2:]), strict=True))


def _providers(execdir, locations, old, common):
    text = (execdir / 'provider-identities.txt').read_text()
    hash_rows = re.findall(r'^([0-9a-f]{64})  (\S+)$', text, flags=re.M)
    arch_rows = re.findall(r'^(.*?): +Mach-O 64-bit executable arm64$', text, flags=re.M)
    hashes = {Path(p).name: h for h, p in hash_rows}
    require(len(hash_rows) == len(arch_rows) == len(PROVIDERS) and hashes.keys() == PROVIDERS and
            locations == {Path(p).name: p for _, p in hash_rows} and set(arch_rows) == set(locations.values()),
            'actual provider and CLI binary identities')
    for name in ('sha256-batch', 'blake2b256-batch'):
        require(hashes[name] == old['executables'][name]['sha256'], f'{name} earlier launch identity')
    info = (execdir / 'provider-build-info.txt').read_text()
    provider_revision, zebra = info.splitlines()[:2]
    require(re.fullmatch(r'[0-9a-f]{40}', provider_revision) and re.fullmatch(r'[0-9a-f]{40}', zebra.split()[0]) and
            '\nhost: aarch64-apple-darwin\n' in info and '\nrelease: 1.91.0\n' in info,
            'reused Darwin provider build identity')
    builds = {}
    for name in ('hash', 'native'):
        raw = (execdir / f'provider-{name}-build.log').read_bytes()
        require(b'Finished `release` profile [optimized]' in raw, f'{name} provider build result')
        builds[name] = common['digest'](raw)
    native = (execdir / 'provider-native-build.log').read_text()
    require(f"{hashes['historical-canopy-reference']}  {locations['historical-canopy-reference']}" in native,
            'note tree provider launch matched its build record')
    return dict(platform='Darwin arm64', binarySha256=hashes, exportedExecutables=False,
                providerSourceRevision=provider_revision, zebraRevision=zebra.split()[0], rust='1.91.0',
                providerBuildLogSha256=builds)


def _original(packet, execdir, baseline_packet, cases, roles, common):
    origin, fixtures = packet / 'origin', packet / 'fixtures'
    common['bound_files'](origin, ORIGIN, roles)
    input_pins = common['ledger'](execdir / 'input-identities.txt')
    recorded = {Path(name).name: h for name, h in input_pins.items()}
    require(len(recorded) == len(input_pins) and recorded.pop('worker.stdin.raw') == ORIGIN['worker.stdin.raw'],
            'original historical worker input binding')
    heights = sorted({c['height'] for c in cases})
    names = {f'h{h}.accepted.json' for h in heights} | {'h107-compat.jsonl', 'initialize.jsonl'}
    require(recorded.keys() == names, 'complete route fixture input roster')
    common['bound_files'](fixtures, recorded, roles)
    attempts = {}
    for h in heights:
        name = f'h{h}.accepted.json'
        fixture = roles['load'](fixtures / name)
        require(fixture == roles['load'](baseline_packet / 'fixtures' / name), f'H{h} exact native-lane occurrence source')
        attempts[h] = fixture['retainedAttempt']
    decode = roles['decode']
    with (origin / 'worker.stdin.raw').open('rb') as raw, (fixtures / 'h107-compat.jsonl').open('rb') as prefix:
        n = 0
        for n, line in enumerate(prefix, 1):
            require(line == raw.readline(), f'H107 original compatibility frame {n}')
            if n == 1:
                init = decode(line)
                require(init == roles['load'](fixtures / 'initialize.jsonl'), 'CLI initialization frame content')
            elif n == 214:
                parent_prepare = decode(line)
            elif n == 215:
                parent_finalize = decode(line)
        require(n == 215, 'one initialized state and 107 prepare/finalize pairs')
        prepare, finalize = decode(raw.readline()), decode(raw.readline())
    parent = roles['load'](origin / 'h107.actor.jsonl')
    next_block = roles['load'](origin / 'h108.actor.jsonl')
    attempt = attempts[108]
    def block_identity(block):
        return tuple(block[k] for k in ('hash', 'parentHash', 'rawSha256', 'rawSize'))
    def source_request(request):
        return {k: v for k, v in request.items() if k != 'id'}
    # The earlier accepted-state run and the later route use the same bytes,
    # receipt and parent, but have different correlation IDs and receipt times.
    require(parent['status'] == next_block['status'] == 'ok' and parent['installed'] == next_block['before'] and
            parent['installed']['height'] == 107 and
            block_identity(parent_prepare['block']) == block_identity(parent['block']) and
            [r['job'] for r in parent_finalize['receipts']] == parent['preparedJobs'] and
            block_identity(prepare['block']) == block_identity(next_block['block']) and
            finalize == attempt['finalize'] and prepare['receivedAt'] == next_block['receivedAt'] and
            source_request(next_block['request']) == source_request(attempt['request']) and
            next_block['block']['parentHash'] == parent['installed']['tip'], 'retained parent and continuation inputs')
    return attempts, parent, next_block, init, roles['load'](origin / 'launches.json')


def _listed(cases, attempts, sdk):
    rows = []
    for case in cases:
        height, tx = case['height'], case['txIndex']
        attempt = attempts[height]
        receipts = [r for r in attempt['finalize']['receipts'] if
                    r['job']['txIndex'] == tx and r['job']['kind'] == 6]
        require(len(receipts) == 1, f'{case["id"]} one original Sapling receipt')
        receipt = receipts[0]
        batch, job = receipt['saplingAuthorization'], receipt['job']
        require(receipt['ok'] is True and batch['format'] == case['format'] and job['height'] == height and
                (job['blockHash'], job['parentHash'], job['rawSha256'], job['profileSha256']) ==
                (case['blockHash'], case['parentHash'], case['blockSha256'], case['profileSha256']),
                f'{case["id"]} original receipt/source association')
        counts = {role: len(batch[role + 's']) for role in ('spend', 'output')}
        require(list(counts.values()) == [sum(p['role'] == role for p in case['proofs']) for role in counts],
                f'{case["id"]} complete role/ordinal roster')
        identities = []
        for p in case['proofs']:
            verdict = sdk[p['id']]
            member = batch[p['role'] + 's'][p['ordinal']]
            require(verdict['proofSha256'] == p['proofSha256'] and verdict['inputs'] == member['inputs'] and
                    verdict['verification'] == 'valid', f'{p["id"]} match to separate original SDK call')
            identities.append(dict(id=p['id'], role=p['role'], ordinal=p['ordinal'], span=p['span'],
                                   proofSha256=p['proofSha256'], inputsSha256=p['inputsSha256'],
                                   sdkIndividual=verdict['verification']))
        row = dict(case=attempt['request']['id'], txIndex=tx, format=case['format'], spendProofs=counts['spend'],
                   outputProofs=counts['output'], comparison='entire native combined batch matched',
                   wrongOutputInput='equation')
        rows.append((height, row, dict(blockHash=case['blockHash'], members=identities), receipt))
    return rows


def _continuation(refused, continued, h108, parent, earlier, proof_keys, baseline_packet, common):
    _, want, original, receipt = h108
    installed, previous = earlier['installed'], parent['installed']
    readback = continued['runtimeReadback']
    traces = ('historyTrace', 'noteTreeTrace', 'saplingTreeTrace')
    require(refused == dict(phase='refused', kind='disagreement', code='groth16-proof', parent=previous,
                           detail=dict(checkError='Zcash.Primitives.Groth16.CheckError.proof '
                                                  '(Zcash.Primitives.Groth16.DecodeError.invalidG1)',
                                       ordinal=0, role='output', txIndex=want['txIndex']),
                           readback={key: [] for key in (*traces, 'originalInventory')}),
            'changed proof refusal and unchanged accepted H107 parent')
    require(continued == dict(phase='continued', status='accepted', height=108, installed=installed,
                              runtimeReadback=readback, pureStagedEqual=True, truncatedProofReceipt='refused') and
            previous['height'] + 1 == installed['height'] and installed['tip'] == original['blockHash'] and
            installed['saplingTree']['leafCount'] == previous['saplingTree']['leafCount'] + want['outputProofs'],
            'healthy installed H108 state and truncated receipt refusal')
    for name in traces:
        got, reference = readback[name], earlier[name]
        # Distinct adapters give these same provider requests different runtime job numbers.
        expected_job = earlier['request']['job'] + 1 if name == 'historyTrace' else 2
        require(got and got == _trace_job(reference, expected_job), f'H108 ordered {name} requests/replies')
    for round_ in readback['historyTrace']:
        request = round_['request']
        h = blake2b(bytes.fromhex(request['input']), digest_size=32, person=bytes.fromhex(request['personalization']))
        require(round_['replies'] == [dict(request, digest=h.hexdigest())], 'actual BLAKE history reply')
    require(bytes.fromhex(readback['historyTrace'][-1]['replies'][0]['digest'])[::-1].hex() == installed['historyRoot'],
            'published H108 history root')

    batch = receipt['saplingAuthorization']
    require(want['spendProofs'] == 0 and want['outputProofs'] == 1, 'H108 genuinely output-only')
    output = original['members'][0]
    proof = (baseline_packet / 'fixtures' / f'{output["id"]}.proof.bin').read_bytes()
    raw = bytes.fromhex(earlier['request']['sourceHex'])
    require(proof == raw[slice(*output['span'])] == bytes.fromhex(batch['outputs'][0]['proof']) and
            proof[0] & 0x80 and common['digest'](proof) == output['proofSha256'], 'H108 exact Output occurrence span')
    found = dict(bindingKey=batch['bindingKey'], bindingSignature=batch['bindingSignature'], sighash=batch['sighash'],
                 job=receipt['job'], nativeComparison='matched-combined-sapling-batch', spendProofs=[], spends=[],
                 outputProofs=[dict(inputs=[int.from_bytes(bytes.fromhex(x), 'little') for x in batch['outputs'][0]['inputs']],
                                    keySha256=proof_keys['output'], proof=proof.hex(), ordinal=output['ordinal'],
                                    span=output['span'])])
    require(readback['originalInventory'] == [found], 'H108 exact checked proof/signature readback')
    return dict(parentHeight=107, refused=refused['detail'], simulatedNativePositive=True,
                installed=installed, pureStagedEqual=True, truncatedProofReceipt='refused',
                originalInventory=original['members'], providerRounds={key: len(readback[key]) for key in traces})


def _trace_job(value, job):
    if type(value) is list:
        return [_trace_job(item, job) for item in value]
    if type(value) is dict:
        return {key: (job if key == 'job' else _trace_job(item, job)) for key, item in value.items()}
    return value


def _public_cli(execdir, init, load):
    text = (execdir / 'public.stdout').read_text()
    audits = re.findall(r"^'([\w.]+)' depends on axioms: \[([^\]]+)\]$", text, flags=re.M)
    require(tuple(name for name, _ in audits) == PUBLIC and
            all(tuple(x.strip() for x in axioms.split(',')) == ROOTS for _, axioms in audits), 'public client roots')
    cli = load(execdir / 'cli.stdout')
    require(cli['initialization'] == dict(blockHash=init['block']['hash'], height=0,
                                          outcome='initialized', schemaVersion=2) and
            cli['installed']['height'] == 0 and cli['installed']['tip'] == init['block']['hash'] and
            cli['installed']['profileSha256'] == init['profileSha256'] and
            cli['saplingProofMode'] == 'local-groth16-with-native-combined-batch' and
            cli['saplingSignatureMode'] == 'local-redjubjub', 'CLI exact mode dispatch and initialization')
    return dict(publicTheorems=list(PUBLIC), roots=list(ROOTS), cliProofMode=cli['saplingProofMode'],
                cliSignatureMode=cli['saplingSignatureMode'], cliHeight=cli['installed']['height'])


def check(root, packet, source):
    root = Path(root).resolve()
    packet, source = (root / packet).resolve(), (root / source).resolve()
    roles = runpy.run_path(str(root / 'read_roles.py'))
    common = runpy.run_path(str(Path(__file__).with_name('delivery_sapling_local.py')))
    execdir = roles['selected_path'](packet, 'execution', directory=True)
    common['package_config'](packet, source, target='redjubjub_history')
    closure = common['ledger'](packet / 'source-closure.sha256', seal=SOURCE_SEAL)
    common['bound_files'](source, closure, roles)
    require((execdir / 'route-source-revision.txt').read_text() == REVISION + '\n' and
            all(closure.get(p) == h for p, h in common['ledger'](execdir / 'route-source-identities.txt').items()),
            'exact producer source revision and recorded files')
    require((execdir / 'lean-version.txt').read_text() ==
            f"Lean (version 4.37.1, arm64-apple-darwin24.6.0, commit {common['LEAN']}, Release)\n",
            'producer Lean runtime identity')
    locations = _execution(execdir)
    baseline_packet, baseline = common['sibling_native'](root, roles)
    attempts, parent, earlier, init, old = _original(packet, execdir, baseline_packet, baseline['cases'], roles, common)
    providers = _providers(execdir, locations, old, common)
    sdk = {r['id']: r for r in baseline['native']['verification']}
    expected = _listed(baseline['cases'], attempts, sdk)
    h108, *standalone = expected
    rows = [roles['decode'](line) for line in (execdir / 'route.stdout').read_bytes().splitlines()]
    require(h108[0] == 108 and len(rows) == len(standalone) + 2, 'complete original route stream')
    for observed, (_, want, _, _) in zip(rows[:-2], standalone, strict=True):
        require(observed == want, f"{want['case']} tx {want['txIndex']} exact aggregate-independent member counts")
    keys = common['_selected_keys'](source, baseline_packet, baseline['native'])
    continuation = _continuation(*rows[-2:], h108, parent, earlier, keys, baseline_packet, common)
    public = _public_cli(execdir, init, roles['load'])
    seal = common['ledger'](packet / 'execution.sha256', seal=EXECUTION_SEAL)
    common['bound_files'](execdir, seal, roles)
    return dict(schemaVersion=1, scope='retained H107 compatibility restore and local Groth16 checked H108 continuation',
                sourceRevision=REVISION, sourceClosureSha256=SOURCE_SEAL, sourceClosureFiles=len(closure),
                originalFixtureChecks=[dict(height=height, **row, **original) for height, row, original, _ in standalone],
                continuation=continuation, runtime=providers, public=public, routeStdoutSha256=seal['route.stdout'],
                receiptRoute='retained positive combined Sapling receipts matched; not individual native truth',
                nativeTruth='separate SDK originals only; the changed cmu and simulated receipt are not SDK comparisons',
                setupOrExtraction='not established', newHistoryReplay=False)
