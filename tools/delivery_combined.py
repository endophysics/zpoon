#!/usr/bin/env python3
"""One original activation prefix, ordinary authorization versus local Sapling.

The local input has *no* Sapling authorization receipts. It includes a real
failed proof between two observations of the same installed parent. Neither
lane can supply a snapshot to the worker or choose its next active branch.
"""

import argparse
from hashlib import sha256
from itertools import islice
import json
from pathlib import Path
import shutil
import sys

# Execute the readers from selected source, not a local qualifications tree.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import delivery_historical as historical
from delivery_read import decode, identity, load, require
from delivery_sapling_route import _trace_job
from joinsplit_local import PURE_OK, PROVIDER_NAMES, check_launch, fields, run, wire, write
from sapling_local_controls import expected_authorization
from sapling_provenance_reference import source_events

ORIGINALS = {
    'profile.json': 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e',
    'initialize.jsonl': '4b4dde17b7cbfa9ecebd0419f57f897851b9c6fafccd331453ab51e27f20814f',
    # First 108 complete records of the original checked V4 corpus, including NU5.
    'attempts.jsonl': 'f0ae2080483642b51a6da8c141dbde32b857b5df82f09ca8af58a739a9032321',
    'prefix.index.jsonl': 'c23ca317e74a2c89a7c18a4d1f7ba6686249671ba8565fbd4cb8b97e9021d74c',
    'h107.actor.jsonl': 'f26a85add7d191da4c96fefdecdc45a4b0ec48916ea3a88e4555603666ca3390',
    'h108.actor.jsonl': 'b4be80b240a59d4d40ffb73ffe56ab8f23c886ebb04ee6be43d309ad9d98a9b1',
}
LANES = {'reference': ['--local-sprout', '--redpallas-history', '--concrete-blake-history'],
         'local': ['--local-sapling', '--local-pedersen', '--redpallas-history', '--concrete-blake-history']}
SNAPSHOT = {'command': 'snapshot'}
TREES = ('saplingTreeTrace', 'noteTreeTrace', 'historyTrace')
INVALID = 'Zcash.Primitives.Groth16.CheckError.proof (Zcash.Primitives.Groth16.DecodeError.invalidG1)'


def equal(actual, expected, label):
    # Keep booleans, integers, missing fields and empty fields distinct.
    require(wire(actual) == wire(expected), label)


def records(path):
    with path.open('rb') as stream:
        yield from map(decode, stream)


def inputs(packet):
    for name, digest in ORIGINALS.items():
        require(identity(packet / name)['sha256'] == digest, 'foreign original: ' + name)
    frames = list(records(packet / 'attempts.jsonl'))
    equal([f['request']['job'] for f in frames], list(range(1, 109)), 'original order')
    return frames


def without_batch(frame):
    finish = frame['finalize']
    return frame | {'finalize': finish | {'receipts': [r for r in finish['receipts'] if r['job']['kind'] != 6]}}


def challenged(frame):
    raw = bytearray.fromhex(frame['request']['sourceHex'])
    receipt, = (r for r in frame['finalize']['receipts'] if r['job']['kind'] == 6)
    output, = receipt['saplingAuthorization']['outputs']
    proof = bytes.fromhex(output['proof'])
    require(len(proof) == 192 and proof[0] & 128 and raw.count(proof) == 1, 'unique H108 Output proof')
    raw[raw.index(proof)] &= 127
    digest = sha256(raw).hexdigest()
    # Bind residual jobs to the actual negative input, not a receipt replay
    # with a wrong source. None of these rows attests to the mutated proof.
    finish = without_batch(frame)['finalize']
    rows = []
    for original in finish['receipts']:
        row = original | {'job': original['job'] | {'rawSha256': digest}}
        if 'saplingRecovery' in row:
            row['saplingRecovery'] = [trace | {'rawSha256': digest} for trace in row['saplingRecovery']]
        rows.append(row)
    return frame | {'request': frame['request'] | {'id': 'h108-proof', 'sourceHex': raw.hex()},
                    'finalize': finish | {'receipts': rows}}


def stream(frames, lane):
    local = lane == 'local'
    for frame in frames[:-1]:
        yield without_batch(frame) if local else frame
    yield SNAPSHOT
    last = frames[-1]
    if local:
        yield challenged(last)
        yield SNAPSHOT
        last = without_batch(last) | {'request': last['request'] | {'job': 109}}
    yield last
    yield SNAPSHOT


def provider_requests(frame):
    yield dict(schemaVersion=2, command='hello')
    yield dict(schemaVersion=2, command='project', rawBlock=frame['request']['sourceHex'])
    for plan in (frame, without_batch(frame)):
        yield dict(schemaVersion=2, command='execute', jobs=[r['job'] for r in plan['finalize']['receipts']])
    yield dict(schemaVersion=2, command='close')


def provider_readback(packet, frame, runtime, paths):
    path = packet / 'disabled'
    launch = check_launch(path, dependencies(packet, runtime), runtime['providers']['note'])
    actor, mode, profile, document, prefix, index, disable = launch['argv']
    route = Path(paths['note']).parts
    equal([Path(actor).parts[-len(route):], mode, profile, Path(document).name, prefix, Path(index).name, disable],
          [route, '--primitives', '--profile', 'profile.json', '--prefix-index', 'prefix.index.jsonl',
           '--without-sapling-batch'], 'disabled native provider mode')
    equal(list(records(path / 'stdin.jsonl')), list(provider_requests(frame)), 'disabled provider schedule')
    hello, projected, refusal, executed, closed = records(path / 'stdout.jsonl')
    equal([hello['profileSha256'], projected['block']['rawSha256'], closed['outcome']],
          [ORIGINALS['profile.json'], sha256(bytes.fromhex(frame['request']['sourceHex'])).hexdigest(), 'closed'],
          'provider original H108 context')
    equal(refusal, dict(schemaVersion=2, outcome='operational', stage='execute', code='sapling_batch_disabled'),
          'provider did not reject full batch before execution')
    equal([executed['outcome'], executed['receipts']], ['ok', without_batch(frame)['finalize']['receipts']],
          'disabled service must produce exactly the residual inputs consumed by the local worker')


def recovery(row, receipts):
    receipt, = (r for r in receipts if r['job']['kind'] == 10)
    trace, = receipt['saplingRecovery']
    equal(row['saplingRecovered'], receipt['recoveredOutputs'], 'accepted recovery recipient and value')
    calls = [call for call in trace['calls'] if call['role'] in ('gd', 'commit')]
    equal([call['role'] for call in calls], ['gd', 'commit'], 'original recovery operations')
    for got, call in zip(row['saplingRecoveryLocal'], calls, strict=True):
        want = dict(txIndex=0, **fields(trace, 'rawSha256', 'branchId', 'start', 'outputIndex'),
                    **fields(call, 'role', 'input'), local=call['output'], supplied=call['output'], match=True)
        equal(fields(got, *want), want, 'local recovery operation: ' + call['role'])
    require(calls[-1]['output'] == bytes.fromhex(trace['output'])[32:64].hex(), 'original coinbase cmu')


def sapling_inventories(frames, init):
    """The two observed cuts, from pinned append receipts and original Spend bytes."""
    consensus = init['consensus']
    start = consensus['activations']['sapling']
    frontier = consensus['genesis']['emptySaplingFrontier']
    anchors, nullifiers = {consensus['genesis']['emptySaplingRoot']}, set()
    cuts = {}
    for height in range(start, len(frames) + 1):
        frame = frames[height - 1]
        edge, = (r for r in frame['finalize']['receipts'] if r['job']['kind'] == 7)
        equal([edge['ok'], edge['job']['height'], edge['job']['saplingFrontier']],
              [True, height, frontier], 'original Sapling append lineage')
        spends, *_ = source_events(bytes.fromhex(frame['request']['sourceHex']), height)
        for spend in spends:
            require(spend['anchor'] in anchors and spend['nullifier'] not in nullifiers,
                    'original Sapling Spend ancestry')
            nullifiers.add(spend['nullifier'])
        frontier = edge['saplingFrontier']
        anchors.add(edge['saplingRoot'])
        if height >= len(frames) - 1:
            cuts[height] = dict(saplingAnchors=anchors.copy(), saplingNullifiers=nullifiers.copy())
    return cuts


def snapshot(full, accepted, inventories):
    from concrete_blake_sessions import _snapshot
    keys = inventories[accepted['installed']['height']]
    _snapshot(accepted | {'fullInstalled': full}, 'installed', paired_keys=keys)
    state = full['snapshot'][0]['state']
    expected = accepted['installed']
    equal(fields(state['history'], 'branchId', 'leafCount', 'root'),
          dict(branchId=expected['historyBranch'], leafCount=expected['historyLeaves'], root=expected['historyRoot']),
          'published history')
    return state


def accepted_row(got, frame, orig, parent, lane, init, profile):
    name = frame['request']['id']
    receipts = orig['finalize']['receipts']
    jobs = [r['job'] for r in receipts]
    equal([got['status'], got['preparedJobs']], ['ok', jobs], name + ': original prepared inventory')
    job = jobs[0]
    equal([got['block']['rawSha256'], got['block']['hash'], got['block']['parentHash'], got['installed']['height'],
           got['installed']['tip'], got['installed']['profileSha256']],
          [job['rawSha256'], job['blockHash'], parent['installed']['tip'], job['height'], job['blockHash'],
           ORIGINALS['profile.json']], name + ': selected successor')
    equal(got['pureFinish'], PURE_OK, name + ': pure and staged completion/header/state')
    actions = [fields(r, 'job', 'actionAuthorization') for r in receipts if r['job']['kind'] == 11]
    equal(got['redPallas'], actions, name + ': Action job/instance/signature')
    if lane == 'local':
        equal(got['receiptJobs'], [j for j in jobs if j['kind'] != 6], name + ': residual receipt owners')
        expected = expected_authorization(orig, job['height'], init, profile) if any(j['kind'] == 6 for j in jobs) else []
        equal(got['localSapling'], expected, name + ': Sapling original fields/signature/proof sites')
        if job['height'] == 108:
            recovery(got, receipts)
    else:
        require('localSapling' not in got and 'saplingProofMode' not in got, 'not ordinary receipt mode')


def observations(packet, lane, frames, runtime, paths, inventories):
    path = packet / lane
    launch = check_launch(path, dependencies(packet, runtime), runtime['actor'])
    actor, sha, blake, *flags, init, tree, note = launch['argv']
    equal([Path(actor).name, flags, Path(init).name, tree],
          [historical.TARGET, LANES[lane], 'initialize.jsonl', '--note-tree'], 'historical entrypoint and flags')
    for key, arg in [('sha', sha), ('blake', blake), ('note', note)]:
        parts = Path(paths[key]).parts
        require(Path(arg).parts[-len(parts):] == parts, 'wrong provider route: ' + key)
    replies = iter(records(path / 'stdout.jsonl'))
    prev = next(replies)
    equal([prev['initialization']['outcome'], prev['installed']['height'], prev['installed']['tip'],
           prev['installed']['profileSha256']], ['initialized', 0, load(packet / 'initialize.jsonl')['block']['hash'],
                                              ORIGINALS['profile.json']], 'selected genesis')
    profile = (packet / 'profile.json').read_bytes()
    init = load(packet / 'initialize.jsonl')
    modes = dict(blakeMode='local', auditHeights=[])
    if lane == 'local':
        modes.update(saplingProofMode='local-sapling', saplingTreeMode='local-pedersen', saplingRecoveryMode='local-pedersen')
    equal(fields(prev, *modes), modes, 'genesis modes')
    snapshots, selected = [], []
    for frame, sent, got in zip(stream(frames, lane), records(path / 'stdin.jsonl'), replies, strict=True):
        equal(sent, frame, lane + ': original wire frame or expected control')
        if frame == SNAPSHOT:
            snapshot(got, prev, inventories)
            snapshots.append(got)
            continue
        request = frame['request']
        want = dict(**modes, provider='lean-staged', before=prev['installed'], request=request, receivedAt=frame['receivedAt'])
        equal(fields(got, *want), want, request['id'] + ': mode and causal input')
        if request['id'] == 'h108-proof':
            detail = dict(checkError=INVALID, txIndex=0, role='output', ordinal=0)
            refusal = dict(status='refused', retained=True, kind='proof-invalid', code='groth16-proof', detail=detail,
                           installed=prev['installed'], modern=prev['modern'], pureFinish={'status': 'staged-refused'},
                           localSapling=[], **{key: [] for key in TREES})
            equal(fields(got, *refusal), refusal, 'local proof failure, no tree work or publication')
            changed = sha256(bytes.fromhex(request['sourceHex'])).hexdigest()
            equal(got['preparedJobs'], [r['job'] | {'rawSha256': changed} for r in frames[-1]['finalize']['receipts']],
                  'failure not associated with changed occurrence')
            continue
        height = prev['installed']['height'] + 1
        accepted_row(got, frame, frames[height - 1], prev, lane, init, profile)
        if height in (107, 108):
            original = load(packet / f'h{height}.actor.jsonl')
            keys = ('before', 'installed', 'modern', 'preparedJobs', 'block', 'occurrences', 'combined', 'branch', 'historyReset')
            equal(fields(got, *keys), fields(original, *keys), 'H%d: original accepted projection' % height)
            if height == 108:
                # In local mode checkOriginal hashes the signed preimage
                # directly. Only the ordinary receipt route stages that
                # exchange. Compare the direct digest in the inventory above.
                if lane == 'local':
                    equal(got['saplingTrace'], [], 'unexpected staged Sapling signing request')
                for key in (*TREES, 'trace', *(['saplingTrace'] if lane == 'reference' else [])):
                    require(original[key], 'empty original ' + key)
                    equal(got[key], _trace_job(original[key], request['job']), 'H108 exact ' + key)
                require(got['redPallas'] and got['branch'] == 0xC2D6D0B4, 'NU5 mixed authorization')
            selected.append(got)
        prev = got
    if lane == 'local':
        equal(snapshots[0], snapshots[1], 'full parent changed on failure')
    return snapshots[0], snapshots[-1], selected[-1]


def compare(local, reference):
    before, after, row = local
    equal(before, reference[0], 'H107: full published state differs')
    equal(after, reference[1], 'H108: full published state differs')
    a, b = [v['snapshot'][0]['state'] for v in (before, after)]
    require(a['chainWork'] != b['chainWork'] and b['saplingLeafCount'] == a['saplingLeafCount'] + 1 == 102
            and b['saplingValueBalance'] - a['saplingValueBalance'] == b['orchardValueBalance'] == 166666667
            and b['orchardLeafCount'] == 1 and a['saplingRoot'] != b['saplingRoot'], 'H108 economic and tree footprint')
    def anchors(full):
        return [key for page in full['snapshot'][1:-1] if page['component'] == 'saplingAnchors'
                for key in page['entries']]

    equal(anchors(after), sorted(set(anchors(before)) | {b['saplingRoot']}), 'H108 Sapling anchor transition')
    counts = after['snapshot'][-1]['counts']
    require(counts['utxos'] and counts['orchardNullifiers'] == 1 and counts['saplingNullifiers'] and
            counts['saplingAnchors'] and counts['orchardAnchors'] == 2, 'empty coin, anchor or nullifier footprint')
    return dict(parent=a['tip'], installed=b['tip'], history=b['history'], work=b['chainWork'], counts=counts,
                balances={key: value for key, value in b.items() if key.endswith('ValueBalance')},
                rounds={key: len(row[key]) for key in (*TREES, 'trace', 'saplingTrace')},
                verified=['original V4 and V5 Sapling proofs and signatures', 'local RedPallas', 'local BLAKE and Pedersen'],
                residual=['SHA provider', 'header, script and Sprout receipts', 'Orchard proof, tree provider and recovery',
                          'non-Pedersen recovery operations', 'historical setup and witness extraction'],
                refusal='H108: invalid Output G1, unchanged H107, original H108 installed on same worker')


def dependencies(packet, runtime):
    return dict(build=identity(packet / 'build.json'), originals=ORIGINALS, providers=runtime['providers'])


def check(root, packet, source):
    runtime = load(packet / 'runtime.json')
    actor = historical.linked(packet, source, runtime, identity, lanes=(*LANES, 'disabled'))
    providers, paths = historical.providers(root, packet, source, runtime, actor, identity, PROVIDER_NAMES)
    frames = inputs(packet)
    provider_readback(packet, frames[-1], runtime, paths)
    inventories = sapling_inventories(frames, load(packet / 'initialize.jsonl'))
    lanes = {lane: observations(packet, lane, frames, runtime, paths, inventories) for lane in LANES}
    return dict(actor=actor, providers=providers, history=compare(**lanes))


def capture(args):
    packet = args.packet
    packet.mkdir(parents=True)
    for name in ORIGINALS:
        if name == 'prefix.index.jsonl':
            with args.prefix.open('rb') as i, (packet / name).open('xb') as o:
                o.writelines(islice(i, 106))
        elif name == 'attempts.jsonl':
            with (args.history / 'v4/checked' / name).open('rb') as i, (packet / name).open('xb') as o:
                o.writelines(islice(i, 108))
        else:
            original = {'initialize.jsonl': args.history / 'v4/checked', 'profile.json': args.history / 'v4/original'}
            shutil.copyfile(original.get(name, args.origin) / name, packet / name)
    frames = inputs(packet)
    shutil.copyfile(args.build / 'build.json', packet / 'build.json')
    shutil.copytree(args.build / 'link', packet / 'link')
    shutil.copytree(args.providers / 'metadata', packet / 'providers')
    paths = {Path(path).name: path for _, path in (line.split('  ', 1) for line in
             (packet / 'providers/SHA256SUMS').read_text().splitlines())}
    deps = {key: args.providers / paths[name] for key, name in PROVIDER_NAMES.items()}
    actor = args.project / '.lake/build/bin' / historical.TARGET
    runtime = dict(actor=identity(actor), providers={k: identity(v) for k, v in deps.items()})
    pins = {name: digest for digest, name in (line.split('  ', 1) for line in
            (packet / 'providers/SHA256SUMS').read_text().splitlines())}
    equal({k: v['sha256'] for k, v in runtime['providers'].items()},
          {k: pins[paths[name]] for k, name in PROVIDER_NAMES.items()}, 'provider executable replacement')
    equal(runtime['actor']['sha256'], load(packet / 'build.json')['sha256'], 'worker executable replacement')
    write(packet / 'runtime.json', [runtime])
    argv = [deps['note'], '--primitives', '--profile', packet / 'profile.json', '--prefix-index',
            packet / 'prefix.index.jsonl', '--without-sapling-batch']
    run(packet / 'disabled', list(map(str, argv)), provider_requests(frames[-1]), args.project,
        dependencies(packet, runtime))
    provider_readback(packet, frames[-1], runtime, {'note': paths[PROVIDER_NAMES['note']]})
    for lane, flags in LANES.items():
        argv = [actor, deps['sha'], deps['blake'], *flags, packet / 'initialize.jsonl', '--note-tree', deps['note']]
        run(packet / lane, list(map(str, argv)), stream(frames, lane), args.project, dependencies(packet, runtime),
            timeout=1200)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ('packet', 'project', 'build', 'providers', 'history', 'origin', 'prefix'):
        cli.add_argument('--' + name, type=lambda s: Path(s).absolute(), required=True)
    capture(cli.parse_args())
