"""Read the selected, original fixture lanes; no prover, validator, network or cache."""

import argparse
from hashlib import blake2b, file_digest, sha256
import json
from os import fstat
from pathlib import Path

from branch_sessions import legacy_fixture_rows
from orchard_action_reference import _policy
from redjubjub.arithmetic_reference import verify
from sapling_lifecycle_witness import (
    add, compress, enc, fixture_draws, fixture_key, incoming, le, nfp,
    output_equations, path_for, point, raw_node, require, scale, value_commit, walk,
    _find_group_hash,
)
from sapling_provenance_reference import source_events
from sapling_reference import match_receipts, read_block
from sapling_tree_reference import DEPTH, PerfectTree
from v5_cases import parse_v5
from v6_reference import _block
import zip229_reference
import zip244_reference

BASE = '1f5e803fc81975e00242e8f17ba821e09d5c797d'
PROFILE = 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
PROGRAM = '9ed5eae4888baea0fbb5346e3c9debb959855d403fe313f628f74e42ca71d6b5'
BASE_CONTRACT = '42cc0d520dc467ea4fa7c6c689943162938e2f58292c815e6450443deb5fccf9'
NATIVE = 'd35697b13fe9a8830e50a0d3ce4a80868496306c25972a53c4d64da3a347b488'
CASES = {5: ('original-425', 'original-428', 'v5-invalid-spend', 'v5-continue'),
         6: ('original-425', 'original-428', 'v6-invalid-spend', 'v6-continue')}


def digest(raw):
    return sha256(raw).hexdigest()


def serial(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode()


def equal(actual, expected, label):
    require(serial(actual) == serial(expected), label)


def records(path):
    return [json.loads(row) for row in path.read_bytes().splitlines()]


def identity(path):
    with path.open('rb') as payload:
        return {'bytes': fstat(payload.fileno()).st_size, 'sha256': file_digest(payload, 'sha256').hexdigest()}


def members(root):
    files = {}
    for path in root.rglob('*'):
        require(not path.is_symlink(), 'nonportable member: ' + str(path))
        if path.is_file() and path.name != 'manifest.json':
            files[path.relative_to(root).as_posix()] = identity(path)
    return files


def contract(root, expected_manifest):
    data = root.joinpath('manifest.json').read_bytes()
    require(digest(data) == expected_manifest, 'manifest pin')
    seal = json.loads(data)
    equal(seal['schema'], 'sapling-lifecycle-cases/1', 'scope contract')
    equal(seal['base'], BASE, 'stale qualification base')
    equal(members(root), seal['files'], 'member inventory')
    equal(identity(root / 'basis/requirements/current-contract.json')['sha256'], BASE_CONTRACT, 'stale source contract')


def txview(raw, ordinal):
    record = _block(raw, 0, len(raw))[0]['transactions'][ordinal]
    kind = record['classification']
    require(kind in ('v5', 'v6'), 'modern occurrence expected')
    return parse_v5(raw, *record['location']) if kind == 'v5' else record['v6']


def wire(raw, span):
    return raw[slice(*span)]


def bound_raw(frame):
    request = frame['request']
    raw = bytes.fromhex(request['sourceHex'])
    equal([request['start'], request['limit']], [0, len(raw)], 'original block bounds')
    return raw


def source_history(root):
    raw_blocks = [bytes.fromhex(row) for row in records(root / 'original/blocks.jsonl')]
    index = records(root / 'original/prefix.index.jsonl')
    require(len(raw_blocks) == len(index) and len(index) >= 430, 'required causal history')
    outputs, spends, cuts, balance = [], [], {}, 0
    for h, raw in enumerate(raw_blocks[:430]):
        ss, os, delta, _, header = source_events(raw, h, len(outputs))
        entry = index[h]
        block_hash = sha256(sha256(wire(raw, header)).digest()).digest()[::-1].hex()
        equal([entry['height'], entry['rawSha256'], entry['blockHash']], [h, digest(raw), block_hash],
              'original prefix index')
        if h:
            equal(raw[4:36][::-1].hex(), index[h-1]['blockHash'], 'unconnected prefix')
        outputs += os
        spends += ss
        balance += delta
        cuts[h] = (len(outputs), len(spends), balance)
    require(len({x['nullifier'] for x in spends}) == len(spends), 'original duplicate nullifier')
    return raw_blocks, index, outputs, spends, cuts


def fixture_prevouts(raw, height, ordinal, raw_blocks):
    inputs = [bytes.fromhex(row['wireHex'])[:36] for row in txview(raw, ordinal)['transparent']['inputs']]
    if not inputs:
        return []
    matches = {key: [] for key in inputs}
    # These three selected transactions only use modern preceding transactions
    # in this known original suffix, including an earlier same-block output.
    for h, candidate in enumerate([*raw_blocks[419:height], raw], start=419):
        for tx in _block(candidate, 0, len(candidate))[0]['transactions']:
            if h == height and tx['index'] >= ordinal:
                break
            if tx['classification'] not in ('v5', 'v6'):
                continue
            parser = zip244_reference if tx['classification'] == 'v5' else zip229_reference
            txid = bytes.fromhex(parser.txid_tree(parser.parse(candidate, *tx['location']))['digest'])
            for outpoint, found in matches.items():
                if outpoint[:32] != txid:
                    continue
                previous = txview(candidate, tx['index'])['transparent']['outputs'][le(outpoint[32:])]
                output_bytes = bytes.fromhex(previous['wireHex'])
                require(len(output_bytes) == 34 and output_bytes[8] == 25, 'previous output boundary')
                found.append({'value': le(output_bytes[:8]), 'scriptPubKey': output_bytes[9:].hex()})
    require(all(len(found) == 1 for found in matches.values()), 'ordered previous output ownership')
    return [matches[outpoint][0] for outpoint in inputs]


def receipt(frame, observed, raw, profile, height, ordinal, previous, *, failed=False):
    finalize = frame['finalize']
    equal([finalize['command'], finalize['schemaVersion']], ['finalize', 2], 'original finalize command')
    receipts = finalize['receipts']
    expected = read_block(raw, profile_bytes=profile, height=height, previous_outputs={ordinal: previous})
    equal([bundle.job['txIndex'] for bundle in expected], [] if ordinal is None else [ordinal],
          'original Sapling ordinals')
    match_receipts(expected, receipts, failed_tx=ordinal if failed else None)
    prepared = observed['preparedJobs']
    equal([r['job'] for r in receipts], prepared[:len(receipts)] if failed else prepared,
          'actor verification plan versus supplied receipts')
    if failed:
        equal([receipts[-1]['job']['kind'], receipts[-1]['job']['txIndex']], [6, ordinal],
              'failed Sapling receipt terminates prefix')
    completed = receipts[:-1] if failed else receipts
    equal([(r['ok'], r['code']) for r in completed], [(True, 'ok')] * len(completed),
          'successful receipt prefix')

    local_rows = []
    sapling_receipts = (r for r in receipts if r['job']['kind'] == 6)
    for bundle, sapling_receipt in zip(expected, sapling_receipts, strict=True):
        job = dict(bundle.job, history=None, saplingFrontier='', sproutAnchorTrees=[], sproutFrontier='')
        equal(sapling_receipt['job'], job, 'original Sapling job identity')
        # The producer's success-only projection has no per-signature booleans
        # or comparison field. Check the exact projected inputs, independently
        # compute valid bits, and compare the native batch via match_receipts.
        row = bundle.observation
        message, key, signature = row['sighash'], row['bindingKey'], row['bindingSignature']
        equal(verify('binding', key, message, signature), 'ok', 'binding equation')
        spends = row['spends']
        equal([verify('spend', s['rk'], message, s['signature']) for s in spends],
              ['scalar'] if failed else ['ok'] * len(spends), 'SpendAuth equation')
        if not failed:
            local_rows.append(dict(
                job=job,
                bindingKey=key, bindingSignature=signature, sighash=message,
                spends=[dict(index=i, rk=s['rk'], signature=s['signature']) for i, s in enumerate(spends)],
            ))
    equal(observed['redJubjub'], local_rows, 'observed local RedJubjub rows')
    return expected[0] if expected else None


def finish_identity(frame, observed, raw, height, parent_tip, branch, *, refused_at=None):
    before, after = observed['before'], observed['installed']
    equal([observed['provider'], observed['saplingSignatureMode']], ['lean-staged', 'local-redjubjub'],
          'original actor mode')
    equal([observed['headerRule'], observed['historyReset'], observed['branch'], before['historyBranch']],
          ['history-and-authorization', False, branch, branch], 'original actor branch policy')
    equal([before['height'], before['tip'], raw[4:36][::-1].hex()],
          [height - 1, parent_tip, parent_tip], 'owning predecessor identity')
    equal([before['profileSha256'], after['profileSha256']], [PROFILE, PROFILE], 'actor state profile')
    # This route selects its parent from the actor's state, not the wire override.
    equal(frame['request']['parentHistoryRoot'], None, 'unexpected parent history override')
    if refused_at is not None:
        equal([observed['status'], observed['kind'], observed['code'], observed['detail'], observed['retained']],
              ['refused', 'signature-invalid', 'spend', {'txIndex': refused_at, 'spend': 0}, True],
              'failed SpendAuth control outcome')
        equal(observed['pureFinish'], {'status': 'staged-refused'}, 'refused pure finish')
        equal(observed['historyTrace'], [], 'refusal reached history finish')
        require('block' not in observed and 'combined' not in observed, 'refusal claims a finished block')
        equal(after, before, 'failed candidate changed installed state')
        return

    equal(observed['status'], 'ok', 'uninstalled sibling positive')
    equal(observed['pureFinish'], dict(status='ok', completionEqual=True, stateEqual=True, headerEqual=True),
          'successful pure finish equality')
    header = _block(raw, 0, len(raw))[0]['header']['location']
    commitment = raw[68:100][::-1].hex()
    tip = sha256(sha256(wire(raw, header)).digest()).digest()[::-1].hex()
    block = observed['block']
    equal([observed['headerSpan'], observed['span'], block['hash'], block['parentHash'], block['rawSha256'], block['rawSize']],
          [header, [0, len(raw)], tip, parent_tip, digest(raw), len(raw)], 'finished block identity')
    equal([after['height'], after['tip'], after['historyBranch'], after['historyLeaves']],
          [height, tip, branch, before['historyLeaves'] + 1], 'installed branch identity')

    header_receipt, = (r for r in frame['finalize']['receipts'] if r['job']['kind'] == 13)
    parent = header_receipt['job']['history']
    equal([parent['branchId'], parent['leafCount'], parent['root']],
          [branch, before['historyLeaves'], before['historyRoot']], 'header receipt predecessor')
    combined = blake2b(bytes.fromhex(before['historyRoot'])[::-1] +
                       bytes.fromhex(observed['authorizationRoot'])[::-1] + bytes(32),
                       digest_size=32, person=b'ZcashBlockCommit').digest()[::-1].hex()
    equal([combined, block['commitment'], observed['combined'], header_receipt['blockCommitment']],
          [commitment] * 4, 'finished header commitment')
    roots = [row for row in observed['historyTrace'] if row['request']['stage'] == 'historyRoot']
    equal(len(roots), 2, 'finish history root handoff')
    domain = b'ZcashHistory' + branch.to_bytes(4, 'little')
    for phase, (row, state) in enumerate(zip(roots, (before, after), strict=True)):
        request = row['request']
        equal([row['branchId'], request['job'], request['occurrence'], request['index'], request['personalization']],
              [branch, frame['request']['job'], phase, state['historyLeaves'], domain.hex()],
              'finish history root identity')
        computed = blake2b(bytes.fromhex(request['input']), digest_size=32, person=domain).digest()
        equal(row['replies'], [dict(request, digest=computed.hex())], 'finish history root reply')
        equal(state['historyRoot'], computed[::-1].hex(), 'finish history state root')


def failed_spend_source(raw, good_raw, bad, good):
    bad_span, = bad.source_spans['spends']
    good_span, = good.source_spans['spends']
    equal(bad_span['spendAuthSig'], good_span['spendAuthSig'], 'failed SpendAuth span')
    _, end = good_span['spendAuthSig']
    raw, good_raw = memoryview(raw), memoryview(good_raw)
    require(raw[:end - 1] == good_raw[:end - 1] and raw[end:] == good_raw[end:] and
            raw[end - 1] == (good_raw[end - 1] ^ 0x80), 'failed source changed outside SpendAuth scalar high bit')
    equal({k: bad.job[k] for k in bad.job if k != 'rawSha256'},
          {k: good.job[k] for k in good.job if k != 'rawSha256'}, 'failed candidate changed job context')
    equal(bad.observation['sighash'], good.observation['sighash'], 'failed candidate changed signing digest')


def tree_state(outputs, expected):
    leaves = tuple(le(bytes.fromhex(x['cmu'])) for x in outputs)
    computed = PerfectTree(leaves, compress).observe()
    equal(expected, {'active': True, 'frontier': computed.frontier, 'leafCount': computed.count,
                     'root': computed.root}, 'installed Sapling tree')


def read_actor(root, version):
    base = root / 'original' / f'v{version}'
    launch = json.loads(base.with_suffix('.launch.json').read_bytes())
    equal(launch['argv'], ['redjubjub_history', 'sha', 'blake', '--local-redjubjub',
                          'initialize.jsonl', '--note-tree', 'native'], 'original actor invocation')
    equal([launch['exit'], launch['programs']['redjubjub_history']['sha256'],
           launch['programs']['native']['sha256']], [0, PROGRAM, NATIVE], 'original executable identities')
    stderr = base.with_suffix('.stderr.raw')
    require(stderr.is_file(), f'missing v{version}.stderr.raw')
    equal(launch['streams'][f'v{version}.stderr.raw'], identity(stderr), 'original stderr')
    rows = (records(base.with_suffix('.stdin.jsonl')), records(base.with_suffix('.stdout.jsonl')))
    for lane in rows:
        equal([frame['request']['id'] for frame in lane], list(CASES[version]), 'required original case order')
    for original, observed in zip(*rows, strict=True):
        equal(observed['request'], original['request'], 'actor request association')
        equal(observed['receivedAt'], original['receivedAt'], 'actor time association')
    return (*rows, launch['programs'])


def retained_branch(root, prefix, count, balance, tip):
    source = root / 'original/reorg'
    launch = json.loads(source.joinpath('history.launch.json').read_bytes())
    prior = launch['launch']['retained']
    equal(launch['programs']['pedersen_branch']['sha256'],
          launch['actor']['targets']['pedersen_branch']['executable'], 'retained actor build identity')
    equal([launch['sourceRevision'], prior['exit'], prior['command']],
          ['6b2e08f9b7306a201ff4436ef543ac13d9fbdf70', 0,
           ['pedersen_branch', 'sha', 'blake', 'native', 'inputs/initialize.jsonl',
            'local', '--local-equihash', 'genesis.raw']], 'retained branch launch')
    requests = records(source / 'stdin.jsonl')
    observations = legacy_fixture_rows(source / 'stdout.jsonl', rows=7,
                                       frame_bytes=4 * 1024**2, total_bytes=16 * 1024**2)
    equal([row['op'] for row in requests], ['advance'] * 4 + ['detach', 'advance', 'advance'],
          'original retained commands')
    equal([row['generation'] for row in requests], [424, 425, 426, 427, 428, 428, 430],
          'retained generation inputs')
    equal([(o['status'], o['code'], o['generation'], o['height']) for o in observations],
          [('refused', 'sapling-recovery-provider', 425, 424),
           ('refused', 'sapling-recovery-provider', 426, 424),
           ('refused', 'finish', 427, 424), ('ok', 'ok', 428, 425),
           ('ok', 'ok', 429, 424), ('refused', 'stale', 430, 424), ('ok', 'ok', 431, 425)],
          'retained branch outcomes')
    equal(requests[4]['undo'], [observations[3]['head']], 'detaching foreign occurrence')
    candidate = bound_raw(requests[3]['blocks'][0])
    equal(bound_raw(requests[6]['blocks'][0]).hex(), candidate.hex(), 'healthy branch continuation source')
    equal(candidate[4:36][::-1].hex(), tip, 'retained branch parent')
    _, alternate, delta, _, header = source_events(candidate, 425, count)
    alternate_tip = sha256(sha256(wire(candidate, header)).digest()).digest()[::-1].hex()
    require(delta != 0 and alternate, 'uninteresting retained replacement')
    for i, observed in enumerate(observations):
        branch_tip = i in (3, 6)
        equal(observed['tip'], alternate_tip if branch_tip else tip, 'retained snapshot tip')
        if branch_tip:
            equal(observed['occurrence']['sourceHex'], candidate.hex(), 'retained installed source')
        state = observed['state']['snapshot'][0]['state']
        entered = prefix + alternate if branch_tip else prefix
        model = PerfectTree(tuple(le(bytes.fromhex(item['cmu'])) for item in entered), compress).observe()
        equal([state['saplingLeafCount'], state['saplingRoot'], state['saplingValueBalance']],
              [model.count, model.root, balance + (delta if branch_tip else 0)], 'retained Sapling snapshot')
    equal([observations[3]['head'], observations[6]['head']], [428, 431], 'equal-root occurrence reuse')
    terminal = records(source / 'stderr.jsonl')
    equal([(t['job'], t['finished']) for t in terminal],
          [(425, True), (426, True), (427, False), (428, True), (429, True)],
          'retained diagnostic stream order')
    return dict(observed=[o['code'] for o in observations], originalGeneration=[o['generation'] for o in observations],
                alternateTip=alternate_tip, reinstalledHeads=[428, 431], saplingDelta=delta,
                program=launch['programs']['pedersen_branch'])


def probe(root):
    profile = root.joinpath('original/profile.json').read_bytes()
    equal(digest(profile), PROFILE, 'stale profile')
    raw_blocks, index, outputs, spends, cuts = source_history(root)
    lanes = {v: read_actor(root, v) for v in CASES}
    creator_frame = lanes[6][0][0]
    raw = raw_blocks[425]
    previous = fixture_prevouts(raw, 425, 1, raw_blocks)
    consensus = json.loads(profile)['consensus']
    branches = {h: _policy(consensus, h).branch for h in (425, 428, 429)}
    checked = {}
    for version, (requests, observations, programs) in lanes.items():
        origin, parent, rejected, real = requests
        origin_obs, parent_obs, rejection, installed = observations
        equal(origin, creator_frame, 'wrong creator history on sibling')
        require(bound_raw(origin) == raw, 'unbound creator source')
        require(bound_raw(parent) == raw_blocks[428], 'unbound parent source')
        created = receipt(origin, origin_obs, raw, profile, 425, 1, previous)
        receipt(parent, parent_obs, raw_blocks[428], profile, 428, None, [])
        finish_identity(origin, origin_obs, raw, 425, index[424]['blockHash'], branches[425])
        finish_identity(parent, parent_obs, raw_blocks[428], 428, index[427]['blockHash'], branches[428])

        raw_spend, raw_failed = bound_raw(real), bound_raw(rejected)
        if version == 6:
            require(raw_spend == raw_blocks[429], 'unbound V6 source')
        ordinal = 2 if version == 5 else 1
        prevouts = fixture_prevouts(raw_spend, 429, ordinal, raw_blocks)
        consumed = receipt(real, installed, raw_spend, profile, 429, ordinal, prevouts)
        refused = receipt(rejected, rejection, raw_failed, profile, 429, ordinal, prevouts, failed=True)
        failed_spend_source(raw_failed, raw_spend, refused, consumed)
        finish_identity(real, installed, raw_spend, 429, index[428]['blockHash'], branches[429])
        finish_identity(rejected, rejection, raw_failed, 429, index[428]['blockHash'], branches[429], refused_at=ordinal)
        equal([installed['before'], rejection['before']], [parent_obs['installed']] * 2, 'unhealthy continuation')
        checked[version] = (created, raw_spend, consumed, ordinal, programs)
    created = checked[6][0]
    creator_observed = lanes[6][1][0]
    equal(lanes[5][1][0]['installed'], creator_observed['installed'], 'wrong installed creator history on sibling')
    equal([created.observation['format'], len(created.observation['spends']), len(created.observation['outputs'])],
          [6, 0, 2], 'creator bundle shape')
    ak, nsk, nk, ivk = fixture_key(b'\xea' * 32)
    creator_slots = [o for o in outputs if o['height'] == 425 and o['transaction'] == 1]
    wire_outputs = [wire(raw, o['span']) for o in creator_slots]
    matches = [(i, o) for i, payload in enumerate(wire_outputs) if (o := incoming(payload, ivk)) is not None]
    require(len(matches) == 1, 'unique addressed creator fixture output')
    (slot, created_opening), = matches
    creator = creator_slots[slot]
    equal([slot, created_opening['value'], creator['position']], [1, 50_000, 119], 'original creator occurrence')
    gd, pkd = point(bytes.fromhex(created_opening['gd'])), bytes.fromhex(created_opening['pkd'])
    creator_draws = fixture_draws(0xea, (gd, pkd))[2]
    created_private = output_equations(wire_outputs, creator_draws, slot, created_opening['value'])[slot]
    equal({k: created_private[k] for k in ('rseed', 'cm', 'rcm', 'esk')},
          {k: created_opening[k] for k in ('rseed', 'cm', 'rcm', 'esk')}, 'incoming versus builder opening')
    position = creator['position']
    cm = point(bytes.fromhex(created_opening['cm']))
    prefix_outputs = outputs[:cuts[428][0]]
    require(prefix_outputs[position] == creator and creator['transactionSpan'][0] > 0, 'positional creator lookup')
    older, older_siblings = path_for(tuple(le(bytes.fromhex(o['cmu'])) for o in outputs[:cuts[425][0]]), position)
    anchor, siblings = path_for(tuple(le(bytes.fromhex(o['cmu'])) for o in prefix_outputs), position)
    require(older != anchor, 'missing distinct older cut')
    equal(walk(cm[0], position, older_siblings)[0], older, 'older retained path')
    walk_root, queries = walk(cm[0], position, siblings)
    equal(walk_root, anchor, 'original witness does not reach retained anchor')
    preimage, nullifier = nfp(cm, position, nk)
    historical_nfs = [bytes.fromhex(s['nullifier'])[::-1].hex() for s in spends[:cuts[428][1]]]
    require(nullifier.hex() not in historical_nfs, 'not fresh in connected parent')
    all_cuts = [h for h in range(425, 429) if cuts[h][0] == cuts[428][0]]
    equal(all_cuts, [426, 427, 428], 'repeated anchor cuts')
    tree_state(outputs[:cuts[425][0]], creator_observed['installed']['saplingTree'])
    v4 = next(o for o in outputs if o['format'] == 4)
    equal(wire(raw_blocks[v4['height']], v4['cmuSpan']).hex(), outputs[v4['position']]['cmu'], 'V4 source occurrence')
    v4_root, v4_path = path_for(tuple(le(bytes.fromhex(o['cmu'])) for o in prefix_outputs), v4['position'])
    equal(walk(le(bytes.fromhex(v4['cmu'])), v4['position'], v4_path)[0], v4_root, 'V4 original leaf path')
    equal(v4_root, anchor, 'V4 source cut')
    scoped = {}
    for version, (_, raw_spend, consumed, ordinal, programs) in checked.items():
        installed = lanes[version][1][-1]
        seed = 0x77 if version == 5 else 0xf5
        row = consumed.observation
        spend, = row['spends']
        equal([row['format'], row['anchor'], spend['nullifier'], row['balance']],
              [version, raw_node(anchor).hex(), nullifier.hex(), 50_000], 'original Spend inputs')
        rcv, alpha, draws = fixture_draws(seed)
        equal(value_commit(created_opening['value'], rcv).hex(), spend['cv'], 'Spend value opening')
        g = _find_group_hash(b'', b'Zcash_G_')
        equal(enc(add(ak, scale(g, alpha))).hex(), spend['rk'], 'randomized authority equation')
        require(scale(gd, 8) != (0, 1) and scale(ak, 8) != (0, 1), 'Spend nonsmall domains')
        equal(enc(scale(gd, ivk)).hex(), pkd.hex(), 'Spend address/incoming key equation')
        ss, os, delta, _, _ = source_events(raw_spend, 429, len(prefix_outputs))
        equal([s['transaction'] for s in ss], [ordinal], 'Spend ordinal inventory')
        require(all(o['span'][0] > 0 for o in os), 'missing output source offset')
        spend_outputs = output_equations([wire(raw_spend, o['span']) for o in os], draws)
        equal(created_opening['value'] - sum(o['value'] for o in spend_outputs), row['balance'], 'hidden value accounting')
        equal(installed['installed']['saplingValueBalance'], cuts[428][2] + delta, 'installed signed balance delta')
        equal(installed['before']['saplingValueBalance'], cuts[428][2], 'parent balance provenance')
        tree_state(prefix_outputs, installed['before']['saplingTree'])
        tree_state(prefix_outputs + os, installed['installed']['saplingTree'])
        scoped[str(version)] = dict(rawSha256=digest(raw_spend), tx=ordinal, spend=0, spendRcv=rcv, alpha=alpha,
                                    outputs=spend_outputs, sourceSpans=consumed.source_spans,
                                    primaryInputs=['01' + '00' * 31, *spend['inputs']],
                                    anchor=row['anchor'], signedBalance=row['balance'], sighash=row['sighash'],
                                    installedTree=installed['installed']['saplingTree'], actor=programs['redjubjub_history'],
                                    freshAgainst=historical_nfs, nullifier=nullifier.hex())
    require(scoped['5']['rawSha256'] != scoped['6']['rawSha256'] and
            scoped['5']['installedTree']['root'] != scoped['6']['installedTree']['root'], 'sibling branches erased')
    branch = retained_branch(root, outputs[:cuts[424][0]], cuts[424][0], cuts[424][2], index[424]['blockHash'])
    require(branch['alternateTip'] != index[425]['blockHash'], 'retained branch did not diverge')
    creator_inputs = created.observation['outputs'][slot]['inputs']
    return dict(creator=creator, creatorSourceSpans=created.source_spans, opening=created_private, reorg=branch,
                creatorPrimaryInputs=['01' + '00' * 31, *creator_inputs],
                v4SourceOnly=dict(occurrence=v4, siblings=list(v4_path)),
                cut=dict(chosen=428, parent=index[428]['blockHash'], equivalents=all_cuts,
                                         older=425, olderAnchor=raw_node(older).hex(), olderSiblings=list(older_siblings)),
                witness=dict(position=position, ak=enc(ak).hex(), nsk=nsk, nk=enc(nk).hex(), ivk=ivk,
                             siblings=list(siblings), queries=queries, nullifierPreimage=preimage.hex()),
                spends=scoped)


def evidence_identity(root):
    original = root / 'original'
    actor = json.loads(original.joinpath('standalone-build.json').read_bytes())
    equal([actor['revision'], actor['targets']['redjubjub_history']['executable']],
          ['419242bf5b3820fb4d6d2724686d25ab3f476040', PROGRAM], 'original build/source association')
    native = json.loads(original.joinpath('native.launch.json').read_bytes())
    equal([native['exit'], native['programs']['native']['sha256']], [0, NATIVE], 'prior native launch')
    slices = json.loads(original.joinpath('slice-origins.json').read_bytes())
    for version in CASES:
        label = f'v{version}'
        manifest = json.loads(original.joinpath(label + '.launch.json').read_bytes())
        for ext in ('stdin', 'stdout'):
            stream = slices[f'{label}.{ext}']
            equal(stream['original'], manifest['streams'][f'{label}.{ext}.raw'], 'stale original stream identity')
            require(len(stream['lines']) == 4 and stream['lines'] == sorted(set(stream['lines'])),
                    'original line inventory')
    reorg = json.loads(original.joinpath('reorg/history.launch.json').read_bytes())
    for ext in ('stdin', 'stdout', 'stderr'):
        equal(slices[f'reorg/{ext}']['original'], reorg['launch']['retained']['streams'][f'retained.{ext}.raw'],
              'stale original retained stream identity')
    compiler = root / 'lean-check'
    check = json.loads(compiler.joinpath('argv.json').read_bytes())
    equal([check['argv'], check['env']], [['lake', 'env', 'lean', 'Tests/SaplingLifecycleCases.lean'],
                                         {'LEAN_NUM_THREADS': '2'}], 'scoped Lean command')
    require(compiler.joinpath('exit').read_bytes() == b'0\n' and compiler.joinpath('stderr').read_bytes() == b'',
            'model did not elaborate')
    version = json.loads(compiler.joinpath('compiler.json').read_bytes())
    require(version['version'].startswith('Lean (version 4.37.1, ') and
            '6be762c4573d467cf3159beda61a8e74cc269a36' in version['version'], 'stale model compiler')
    parsed = []
    for line in compiler.joinpath('stdout').read_text().splitlines():
        name, sep, roots = line.partition("' depends on axioms: [")
        require(sep and name.startswith("'Tests.SaplingLifecycleCases.") and roots.endswith(']'),
                'Lean model diagnostics')
        require(set(roots[:-1].split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}, 'new model axiom')
        parsed.append(name.rsplit('.', 1)[1])
    equal(parsed, ['aliasNeeded', 'locatedToyCollision', 'paddedNotCreated', 'zeroDoesNotCreate',
                   'openingClassifications', 'noteDoesNotDetermineKey'], 'missing model endpoint')
    return len(parsed)


def read(root, expected_manifest):
    contract(root, expected_manifest)
    compiled = evidence_identity(root)
    result = probe(root)
    equal(json.loads(root.joinpath('witness-readback.json').read_bytes()), result, 'supplied fixture witness readback')
    from sapling_lifecycle_controls import cases
    separation = cases(result)
    equal(json.loads(root.joinpath('separation.json').read_bytes()), separation, 'separation role inventory')
    return dict(scope='original accepted V5/V6 sibling observations plus deterministic witness/source readback',
                creator=result['creator']['position'], value=result['opening']['value'], reorg=result['reorg']['observed'],
                modern=list(result['spends']), namedCuts=result['cut']['equivalents'], v4ByteOrigin=True,
                reconsumedCompiledModels=compiled, separation=separation)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('manifest_sha256')
    parser.add_argument('--challenge', action='store_true', help='also challenge a rehashed relocated copy')
    args = parser.parse_args()
    result = read(args.root, args.manifest_sha256)
    if args.challenge:
        from sapling_lifecycle_controls import challenge
        result = dict(positive=result, controls=challenge(args.root, read, positive=result))
    print(serial(result).decode(), end='')
