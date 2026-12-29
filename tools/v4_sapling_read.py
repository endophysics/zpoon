"""Read a bounded original V4 Sapling packet, without executing its recorded commands."""
from collections import Counter
from copy import deepcopy
from dataclasses import asdict
from hashlib import file_digest, sha256
from pathlib import Path, PurePosixPath
import argparse
import json
import re

from historical_capture import records
from offline_config import strict_json
from sapling_lifecycle_witness import compress
from sapling_provenance_reference import source_events
from sapling_reference import Q, R, read_block as modern_plans, match_receipts as modern_match
from sapling_tree_reference import DEPTH, PerfectTree, raw_node, read_node
from utxo_provenance_reference import read_original, replay_original
from v4_signature_digest_cases import reference, no_input
from v4_sapling_reference import (FIELD, UPGRADES, Mismatch, active, authorization_bytes, check_job,
    exact, extract, match, need, plans, proof_omission, signature_encoding, source_v4, tx_update)

PARENT, TIP = 428, 432
PROFILE = 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
INDEX = 'eae6b200fa65daa796c6a42e1547877b190cffb130de66de74213fb097a29135'
BLOCKS = 'e3e8f7d0dfceb3c3a1d1ad78cd941a1d55b5601c76fa966d820873de42479ee4'
ZEBRA = '534549fe6b4c851b4785515fd03380cbea9e1a23'
SELECTED = (8, 106, 301, 423, 429, 430, 431, 432)
TARGETED = (4, 8, 101, 106, 107, 301, 423, 429, 430, 431, 432)
RECEIVED = 1_900_000_000  # All originals and fixtures are earlier; wall clock is not consulted.
ADAPTER = ('first-anchor', 'swapped-proof-signature', 'omit-binding-zero', 'omit-output-proof-message',
           'wrong-branch', 'format-v5', 'omit-v4-observation')
ABSOLUTE = {'profile.json': PROFILE, 'prefix.index.jsonl': INDEX, 'blocks.jsonl': BLOCKS}
NATIVE_REVISION = '134e13ffe33c63047529ece3f3e2de3928e3c4d5'
NATIVE_PROGRAM = {'bytes': 78768320, 'sha256': '1e91f709581afded6197ac6e8bf8f43a3290f9e697c6910480da08422f0d2088'}
PURE_OK = {'status': 'ok', 'completionEqual': True, 'stateEqual': True, 'headerEqual': True}
PURE_REFUSED = {'status': 'staged-refused'}
RECEIPT_REMOVAL = 'omitted-old-format-consumer'  # Immutable actor invocation ID.


def load(path):
    return strict_json(path.read_bytes(), str(path))


def rows(path):
    with path.open('rb') as stream:
        for line in stream:
            row, = records(line)
            yield row


def identity(path):
    with path.open('rb') as stream:
        return {'bytes': path.stat().st_size, 'sha256': file_digest(stream, 'sha256').hexdigest()}


def wire(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def dump(path, value):
    path.write_bytes(wire(value))


def original(directory):
    for name, pin in ABSOLUTE.items():
        exact(identity(directory / name)['sha256'], pin, 'seal', name)
    profile = (directory / 'profile.json').read_bytes()
    document = json.loads(profile)
    index = tuple(rows(directory / 'prefix.index.jsonl'))
    blocks = tuple(bytes.fromhex(t) for t in map(json.loads, (directory / 'blocks.jsonl').read_bytes().splitlines()))
    exact(len(blocks), PARENT + 2, 'source', 'retained-corpus-count')
    check_history_source(blocks, index)
    # The sealed original H429 is a distinct sibling, not our creator.
    return document, blocks[:PARENT + 1]


def check_history_source(blocks, index, parent=None, start=0):
    for height, (raw, row) in enumerate(zip(blocks, index, strict=True), start):
        scope = read_original(raw).record(height)
        exact(row, {k: v for k, v in scope.items() if k != 'parentHash'} |
              {'path': f'blocks/{height:010}.raw'}, 'source', 'indexed-block')
        exact(scope['parentHash'], parent or '00' * 32, 'source', 'retained-parent')
        parent = scope['blockHash']


def fixture(directory, profile, prefix):
    meta = load(directory / 'fixture.json')
    exact([meta[k] for k in ('schemaVersion', 'scope', 'profileId', 'profileSha256', 'zebraRevision')],
          [1, 'configured-zebra-original-fixture', profile['profileId'], PROFILE, ZEBRA], 'fixture', 'identity')
    exact([r['height'] for r in meta['blocks']], list(range(PARENT + 1, TIP + 1)), 'fixture', 'scope')
    raw = [(directory / f'blocks/{h:010}.raw').read_bytes() for h in range(PARENT + 1, TIP + 1)]
    exact(meta['parent'], {k: v for k, v in read_original(prefix[-1]).record(PARENT).items() if k != 'parentHash'} |
          {'path': f'blocks/{PARENT:010}.raw'}, 'fixture', 'parent')
    check_history_source(raw, meta['blocks'], meta['parent']['blockHash'], PARENT + 1)
    bad = (directory / 'binding-invalid.raw').read_bytes()
    control, = meta['controls']
    exact({k: control[k] for k in ('id', 'height', 'path', 'rawSha256', 'referenceOutcome')},
          {'id': 'zero-balance-binding', 'height': 431, 'path': 'binding-invalid.raw',
           'rawSha256': sha256(bad).hexdigest(), 'referenceOutcome': 'rejected'}, 'fixture', 'binding-control')
    return meta, (*prefix, *raw), bad


def material(document, blocks):
    consensus = document['consensus']
    trace = replay_original(blocks, genesis=blocks[0], maturity=consensus['subsidy']['coinbaseMaturity'],
                            max_money=consensus['subsidy']['maxMoney'])
    return consensus, trace


def previous(trace, height):
    return {i: [{'value': c.output[0], 'scriptPubKey': c.output[1].hex()} for c in trace.contexts[height, i]]
            for i, t in enumerate(trace.blocks[height].transactions) if not t.coinbase}


def expect_plans(raw, height, consensus, trace):
    legacy = plans(raw, PROFILE, consensus, height)
    modern = []
    if height >= consensus['activations']['nu5']:
        modern = modern_plans(raw, profile_bytes=wire_profile(consensus), height=height,
                              previous_outputs=previous(trace, height))
        # The existing modern oracle needs the actual profile bytes for binding;
        # only consensus feeds its independent calculations.
        for row in modern:
            row.job['profileSha256'] = PROFILE
    return legacy, modern


def wire_profile(consensus):
    return wire({'consensus': consensus})


def join_expectations(raw, height, consensus, block):
    if height < consensus['activations']['sapling']:
        return []
    selected = []
    for ordinal, tx in enumerate(block.transactions):
        if tx.format != 'v4':
            continue
        start, stop = tx.interval
        parsed = source_v4(raw, tx.interval)
        span = parsed['spans']['authorizationSpan']
        if span is None:
            continue
        era, branch = active(consensus, height)
        public_key, sig = extract(raw, span)[:32], extract(raw, span)[32:]
        message = reference(raw[start:stop], no_input(branch, 1))['digest']
        scope = block.record(height) | dict(profileSha256=PROFILE, txIndex=ordinal, joinSplitIndex=0,
            previousOutputs=[], saplingFrontier='', sproutFrontier='', sproutAnchorTrees=[], history=None)
        proof_spans = [row['fields']['proof'] for row in parsed['spans']['joinSplitSpans']]
        selected.append((scope, dict(source='sprout-signature-v1', format=4, branchId=branch,
            revision='pre-canopy' if era in ('sapling', 'blossom', 'heartwood') else 'canopy', sighash=message,
            publicKey=public_key.hex(), signature=sig.hex()), proof_spans))
    return selected


def check_join_inventory(receipts, joins, raw):
    work = [r for r in receipts if r['job']['kind'] in (2, 5)]
    exact(sorted((r['job']['txIndex'], r['job']['kind'], r['job']['joinSplitIndex']) for r in work),
          sorted((j['txIndex'], k, i) for j, _, spans in joins for k, i in [(2, 0), *((5, i) for i in range(len(spans)))]),
          'inventory', 'independent-joinsplit')
    for scope, signature, spans in joins:
        selected = [r for r in work if r['job']['txIndex'] == scope['txIndex']]
        sig, = [r for r in selected if r['job']['kind'] == 2]
        check_job(sig['job'], scope | {'kind': 2})
        exact(sig.get('sproutSignature'), signature, 'mixed', 'joinsplit-signature')
        for index, (span, r) in enumerate(zip(spans, (r for r in selected if r['job']['kind'] == 5), strict=True)):
            check_job(r['job'], scope | {'kind': 5, 'joinSplitIndex': index})
            exact(r['sproutProof']['proof'], extract(raw, span).hex(), 'mixed', 'joinsplit-proof')
            exact(r['sproutProof']['branchId'], signature['branchId'], 'mixed', 'joinsplit-branch')
            exact(r['proofs'], 1, 'native', 'joinsplit-verification')


def target_plan(raw, height, consensus, trace):
    v4, v56 = expect_plans(raw, height, consensus, trace)
    joins = join_expectations(raw, height, consensus, trace.blocks[height])
    jobs = [job for scope, _, spans in joins for job in
            [scope | {'kind': 2}, *(scope | {'kind': 5, 'joinSplitIndex': i} for i in range(len(spans)))]]
    jobs.extend(p.job | {'saplingFrontier': '', 'sproutFrontier': '', 'sproutAnchorTrees': [], 'history': None}
                for p in (*v4, *v56))
    return jobs, v4, v56, joins


def success(receipts, jobs):
    exact([r['job'] for r in receipts], jobs, 'association', 'native-job-order')
    exact([(r['ok'], r['code']) for r in receipts], [(True, 'ok')] * len(jobs), 'native', 'success')


def check_bundles(raw, receipts, v4, v56, joins):
    legacy = match(receipts, v4)
    modern_match(v56, [r for r in receipts if r['job']['kind'] != 6 or r not in legacy])
    check_join_inventory(receipts, joins, raw)


def bad_native(good, bad, receipts, jobs, consensus):
    good_plan, = plans(good, PROFILE, consensus, 431)
    bad_plan, = plans(bad, PROFILE, consensus, 431)
    one = lambda p, raw: raw[slice(*p.spans['transaction'])]
    exact(one(good_plan, good)[:-64], one(bad_plan, bad)[:-64], 'source', 'binding-only-source')
    need(good_plan.observation['bindingSignature'] != bad_plan.observation['bindingSignature'], 'source', 'binding-identical')
    exact(good_plan.message, bad_plan.message, 'message', 'binding-excluded')
    exact(good_plan.observation['balance'], 0, 'source', 'present-zero-bundle')
    end, = [i for i, j in enumerate(jobs) if j['kind'] == 6 and j['txIndex'] == 1]
    success(receipts[:end], jobs[:end])
    exact([r['job'] for r in receipts[end:]], [jobs[end]], 'native', 'failure-prefix')
    match(receipts, [bad_plan], failed=True)


def poisoned(name, receipts, plan, raw):
    variant = deepcopy(receipts)
    row, = [r for r in variant if r['job']['kind'] == 6 and r['job']['txIndex'] == plan.job['txIndex']]
    obs = row[FIELD]
    spends = obs['spends']
    if name == 'first-anchor':
        spends[1]['anchor'] = spends[1]['inputs'][4] = spends[0]['anchor']
    elif name == 'swapped-proof-signature':
        for key in ('proof', 'signature'):
            spends[0][key], spends[1][key] = spends[1][key], spends[0][key]
    elif name == 'omit-binding-zero':
        row['bindingSignatures'] = 0
    elif name == 'omit-output-proof-message':
        obs['sighash'] = proof_omission(plan, raw)
    elif name == 'wrong-branch':
        _, other = UPGRADES[-2]
        obs['branchId'] = other
        obs['sighash'] = reference(extract(raw, plan.spans['transaction']), no_input(other, 1))['digest']
    elif name == 'format-v5':
        del row[FIELD]
        row['saplingAuthorization'] = {k: v for k, v in obs.items() if k != 'branchId'} | {
            'format': 5, 'source': 'sapling-batch-validator', 'anchor': spends[0]['anchor']}
        for spend in row['saplingAuthorization']['spends']:
            del spend['anchor']
    elif name == 'omit-v4-observation':
        del row[FIELD]
    else:
        raise ValueError(f'unknown control {name}')
    exact([r['job'] for r in variant], [r['job'] for r in receipts], 'control', 'repaired-association')
    need(variant != receipts, 'control', 'unchanged')
    return variant


def representation_controls(raw, plan, consensus):
    boundary = [(1, 0, True, True), (Q - 1, 0, True, True), (Q, 0, False, False),
                (2**255 + 1, 0, True, False), (2**255 + Q - 1, 0, True, False),
                (1, R - 1, True, True), (1, R, False, False)]
    representations = []
    for r, s, historical, strict in boundary:
        signature = r.to_bytes(32, 'little') + s.to_bytes(32, 'little')
        got = [signature_encoding(signature, canonical_r=k) for k in (False, True)]
        exact(got, [historical, strict], 'encoding', 'zip216')
        representations.append({'signatureHex': signature.hex(), 'preNu5Encoding': historical, 'nu5Encoding': strict})
    maximum = consensus['subsidy']['maxMoney']
    amounts = []
    for n in (-(2**63), -maximum-1, -maximum, 0, maximum, maximum+1, 2**63-1):
        changed = tx_update(raw, plan.spans['balanceSpan'], n.to_bytes(8, 'little', signed=True))
        tx = source_v4(changed, tuple(plan.spans['transaction']))
        exact(tx['projection']['saplingBalance'], n, 'encoding', 'signed-balance')
        exact(tx['spans']['bindingSigSpan'], plan.spans['bindingSigSpan'], 'encoding', 'conditional-binding-span')
        amounts.append({'signedBalance': n, 'moneyRange': abs(n) <= maximum})
    return {'scope': 'supplied-encoding-boundary-not-signature-proof-or-admission',
            'zip216': representations, 'amounts': amounts}


def check_links(meta, blocks, trace, per_height):
    outputs, trees, leaves, fresh = {}, {}, [], set()
    links = []
    states = {s['height']: s for s in meta['observedStates']}
    exact(list(states), list(range(PARENT, TIP + 1)), 'fixture', 'states')
    balance = 0
    for height, raw in enumerate(blocks):
        spends, created, delta, _, _ = source_events(raw, height, len(leaves))
        for row in spends:
            nf = row['nullifier']
            need(nf not in fresh, 'lifecycle', 'repeated-nullifier')
            fresh.add(nf)
        leaves.extend(read_node(bytes.fromhex(r['cmu'])) for r in created)
        balance += delta
        if height in states:
            for row in created:
                outputs[row['height'], row['transaction'], row['output']] = row
            tree = PerfectTree(leaves, compress)
            trees[height] = tree
            observed = tree.observe()
            state = states[height]
            exact([state[k] for k in ('tip', 'saplingLeafCount', 'saplingRoot', 'saplingFrontier', 'saplingValueBalance')],
                  [trace.blocks[height].block_hash, observed.count, observed.root, observed.frontier, balance],
                  'lifecycle', 'original-ordered-tree-and-balance')
    prescribed = [(429, 0, 1, 431, 1, 4), (430, 0, 0, 431, 1, 4),
                  (429, 0, 2, 432, 1, 5), (429, 0, 0, 432, 2, 6)]
    for link, coordinate in zip(meta['controlledLinks'], prescribed, strict=True):
        origin, consumer = link['origin'], link['consumer']
        h, tx, out, child, t, fmt = coordinate
        exact((origin['height'], origin['transaction'], origin['output'], consumer['height'],
               consumer['transaction'], consumer['format']), coordinate, 'lifecycle', 'controlled-origin-consumer')
        exact(origin['format'], 4, 'lifecycle', 'creator-format')
        exact(origin['blockHash'], trace.blocks[h].block_hash, 'lifecycle', 'creator-block')
        output = outputs[h, tx, out]
        pos = output['position']
        exact([origin['position'], origin['cmu']], [pos, output['cmu']], 'lifecycle', 'creator-cmu-position')
        exact(consumer['anchorHeight'], h, 'lifecycle', 'creator-anchor-cut')
        exact(consumer['anchor'], bytes.fromhex(states[h]['saplingRoot'])[::-1].hex(), 'lifecycle', 'installed-anchor')
        creator, = [b for b in per_height[h][0] if b.job['txIndex'] == tx]
        taker, = [b for b in per_height[child][fmt != 4] if b.job['txIndex'] == t]
        obs = taker.observation
        exact(obs['format'], fmt, 'lifecycle', 'consumer-format')
        index, = [j for j, s in enumerate(obs['spends']) if s['nullifier'] == origin['nullifier']]
        spend = obs['spends'][index]
        exact(spend.get('anchor', obs.get('anchor')), consumer['anchor'], 'lifecycle', 'consumer-anchor')
        tree = trees[h]
        siblings = [raw_node(tree.interval(((pos >> i) ^ 1) << i, 1 << i)).hex() for i in range(DEPTH)]
        links.append({'origin': origin | {'cmuSpan': output['cmuSpan'], 'outputSpan': creator.spans['saplingOutputSpans'][out]['span'],
            'transactionSpan': creator.spans['transaction']}, 'consumer': consumer | {'spend': index,
            'blockHash': trace.blocks[child].block_hash, 'transactionSpan': list(trace.blocks[child].transactions[t].interval)},
            'publicPathSiblings': siblings,
            'scope': 'controlled-fixture-correspondence-not-proof-extraction'})
    return links


def read_targeted(packet):
    for tag, mode in (('indexed', '--sigops-prefix'), ('selected', '--primitives')):
        check_targeted_launch(packet, f'{tag}-native', mode)
    document, prefix = original(packet / 'original')
    meta, blocks, bad = fixture(packet / 'fixture', document, prefix)
    consensus, trace = material(document, blocks)
    indexed = tuple(rows(packet / 'indexed-native.stdout.raw'))
    modern = tuple(rows(packet / 'selected-native.stdout.raw'))
    inputs = [iter(rows(packet / f'{mode}-native.stdin.raw')) for mode in ('indexed', 'selected')]
    outputs = [iter(indexed), iter(modern)]
    selected = {}
    details = []
    for source, output in zip(inputs, outputs, strict=True):
        session_exchange(source, output, frame('hello'), 'ok')
    controls = []
    for height in TARGETED:
        pair = int(height >= consensus['activations']['nu5'])
        requests, responses = inputs[pair], outputs[pair]
        raw = blocks[height]
        jobs, v4, v56, joins = target_plan(raw, height, consensus, trace)
        selected[height] = (v4, v56)
        for candidate in ([bad, raw] if height == 431 else [raw]):
            edited = candidate is bad
            info = read_original(candidate).record(height)
            project = session_exchange(requests, responses, frame('project', rawBlock=candidate.hex()), 'ok')['block']
            projection(project, info)
            actual_jobs = [job | info for job in jobs]
            receipts = session_exchange(requests, responses, frame('execute', jobs=actual_jobs), 'ok')['receipts']
            if edited:
                bad_native(raw, bad, receipts, actual_jobs, consensus)
            else:
                success(receipts, actual_jobs)
                check_bundles(raw, receipts, v4, v56, joins)
                details.extend([asdict(p) | {'instances': authorization_bytes(p)} for p in v4])
                if height == 431:
                    plan, = v4
                    for control in ADAPTER:
                        contrafactual = poisoned(control, receipts, plan, raw)
                        try:
                            match(contrafactual, v4)
                        except Mismatch as error:
                            controls.append({'id': control, 'stage': error.stage, 'field': error.field,
                                             'scope': 'supplied-native-observation-reader-control'})
                        else:
                            raise Mismatch('control', control + '.survived')
                    # No ZIP-243 transparent previous-output dependency, even for
                    # V4s with a real transparent input (also covered by H423).
                    fake = plan.job | {'previousOutputs': [{'value': 1, 'scriptPubKey': '51'}]}
                    result = session_exchange(requests, responses, frame('execute', jobs=[fake]), 'operational')
                    exact(result.get('stage'), 'execute', 'context', 'fake-prevouts-route')
                    need('receipts' not in result, 'context', 'fake-prevouts-queued')
                    retry = session_exchange(requests, responses, frame('execute', jobs=jobs), 'ok')['receipts']
                    check_bundles(raw, retry, v4, v56, joins)
                    wrap = representation_controls(raw, plan, consensus)
    for source, output in zip(inputs, outputs, strict=True):
        session_exchange(source, output, frame('close'), 'closed')
        exact([next(source, None), next(output, None)], [None, None], 'inventory', 'trailing-frames')
    links = check_links(meta, blocks, trace, selected)
    return {'schemaVersion': 1, 'role': 'v4-sapling-targeted-production', 'scope': 'configured-original-history',
            'profileSha256': PROFILE, 'originalIndexSha256': INDEX, 'fixture': meta['blocks'],
            'plans': details, 'links': links, 'controls': controls, 'supplied': wrap,
            'bindingControl': meta['controls'][0] | {'native': 'sapling-batch-rejected', 'continued': True},
            'mixed': {'height': 431, 'transaction': 1, 'blockSha256': sha256(blocks[431]).hexdigest(),
                      'sighash': selected[431][0][0].observation['sighash']}}


def frame(command, **fields):
    return dict(schemaVersion=2, command=command, **fields)


def session_exchange(requests, responses, request, outcome):
    exact(next(requests, None), request, 'transport', 'request')
    response = next(responses, None)
    need(isinstance(response, dict), 'transport', 'response missing')
    exact([response.get('schemaVersion'), response.get('outcome')], [2, outcome], 'transport', request['command'])
    if request['command'] == 'hello':
        exact([response.get('sourcePin'), response.get('profileSha256')], [ZEBRA, PROFILE], 'seal', 'provider-hello')
    return response


def projection(block, identity_):
    for actual, expected in (('hash', 'blockHash'), ('parentHash', 'parentHash'), ('rawSha256', 'rawSha256')):
        exact(block[actual], identity_[expected], 'source', 'projected-' + actual)


def attempt(identifier, sequence, raw, receipts):
    return {'request': {'id': identifier, 'job': sequence, 'sourceHex': raw.hex(), 'start': 0, 'limit': len(raw),
                        'parentHistoryRoot': None}, 'receivedAt': RECEIVED, 'finalize': frame('finalize', receipts=receipts)}


def checked_controls(positive, prior):
    plan, = [r for r in positive if FIELD in r]
    return [('copied-native-observation', [r | {FIELD: prior} if r is plan else r for r in positive]),
            (RECEIPT_REMOVAL, [r for r in positive if r is not plan])]


def worker_projection(block, source):
    projection(block, source.record(0))
    for original_tx, projected in zip(source.transactions, block['transactions'], strict=True):
        if not original_tx.version_word & 0x80000000:
            exact(projected['versionGroupId'], None, 'source', 'legacy-absent-group')
            projected['versionGroupId'] = 0  # Worker transport sentinel, not a byte in the source.
    return block


def worker_tree(state):
    return {k: state[k] for k in ('saplingRoot', 'saplingLeafCount', 'saplingFrontier', 'saplingValueBalance')}


def launch_path(value, *suffix):
    need(type(value) is str, 'launch', 'original-path-type')
    path = PurePosixPath(value)
    need(path.is_absolute() and path.parts[-len(suffix):] == suffix and '..' not in path.parts
         and str(path) == value, 'launch', '/'.join(suffix))
    return path


def native_command(argv, mode, native):
    need(type(argv) is list and len(argv) == 6, 'launch', 'native-argv')
    exact([argv[0], argv[1], argv[2], argv[4]], [native, mode, '--profile', '--prefix-index'],
          'launch', 'native-route')
    return (launch_path(argv[3], 'original', 'profile.json').parent.parent,
            launch_path(argv[5], 'original', 'prefix.index.jsonl').parent.parent)


def check_program(program, name):
    exact(set(program), {'bytes', 'sha256'}, 'launch', name + '.identity')
    need(type(program['bytes']) is int and program['bytes'] > 0 and type(program['sha256']) is str and
         re.fullmatch('[a-f0-9]{64}', program['sha256']), 'launch', name + '.identity-value')


def check_targeted_launch(packet, label, mode):
    launch = load(packet / f'{label}.launch.json')
    program = launch['program']
    check_program(program, label)
    exact([launch['exit'], launch['revision']], [0, NATIVE_REVISION if program == NATIVE_PROGRAM else None],
          'launch', label + '.producer')
    need(type(launch['arch']) is str and bool(launch['arch']), 'launch', label + '.architecture')
    launch_path(launch['argv'][0], 'historical-canopy-reference')
    roots = native_command(launch['argv'], mode, launch['argv'][0])
    exact(roots[0], roots[1], 'launch', label + '.source-root')
    exact(launch['streams'], {name: identity(packet / name)
          for name in (f'{label}.{stream}.raw' for stream in ('stdin', 'stdout', 'stderr'))}, 'launch', label + '.streams')


def check_checked_launch(directory):
    launch = load(directory / 'launches.json')
    argv = launch['checkedActor']
    need(type(argv) is list and len(argv) == 8, 'launch', 'checked-actor-argv')
    names = {0: 'redjubjub_history', 1: 'sha256-batch', 2: 'blake2b256-batch', 7: 'historical-canopy-reference'}
    for i, name in names.items():
        launch_path(argv[i], name)
    exact([argv[3], argv[4], argv[6]], ['--local-redjubjub', '--local-sprout', '--note-tree'],
          'launch', 'checked-actor-route')
    root = launch_path(argv[5], 'checked', 'initialize.jsonl').parent.parent
    executables = launch['executables']
    exact(set(executables), set(names.values()) | {'historical_worker'}, 'launch', 'executable-inventory')
    for name, program in executables.items():
        check_program(program, name)
    for label in ('indexed', 'selected'):
        targeted = load(directory.parent / f'{label}-native.launch.json')
        exact([launch['arch'], argv[7], executables[names[7]]],
              [targeted['arch'], targeted['argv'][0], targeted['program']], 'launch', label + '.checked-producer')
    exact(identity(directory / 'actor.stderr.raw')['bytes'], 0, 'launch', 'actor-stderr')
    sessions = launch['sessions']
    exact([s['label'] for s in sessions], ['modern', 'indexed', 'worker'], 'launch', 'session-order')
    for session, mode in zip(sessions, ('--primitives', '--sigops-prefix', None), strict=True):
        label = session['label']
        command = session['command']
        if mode is None:
            worker, = command
            launch_path(worker, 'historical_worker')
        else:
            exact(native_command(command, mode, argv[7]), (root, root), 'launch', label + '.source-root')
        for stream in ('stdin', 'stdout', 'stderr'):
            name = f'{label}.{stream}.raw'
            exact(launch_path(session[stream]['path'], 'checked', name).parent.parent,
                  root, 'launch', name + '.source-root')
            exact(session[stream], identity(directory / name) | {'path': session[stream]['path']},
                  'launch', name + '.identity')

        requests = Counter()
        jobs = receipts = 0
        for request in rows(directory / f'{label}.stdin.raw'):
            requests[request['command']] += 1
            if request['command'] == 'execute':
                jobs += len(request['jobs'])
        if mode is not None:
            receipts = sum(len(response.get('receipts', ())) for response in rows(directory / f'{label}.stdout.raw'))
        exact(session['calls'], dict(requests), 'launch', label + '.calls')
        exact(session['replies'], dict(requests), 'launch', label + '.replies')
        exact([session['jobsSubmitted'], session['receiptsObserved']], [jobs, receipts],
              'launch', label + '.work')


def captured(directory, label):
    return (iter(rows(directory / f'{label}.stdin.raw')), iter(rows(directory / f'{label}.stdout.raw')))


def check_worker(packet, blocks, bad, meta, consensus, trace):
    """Match live worker prepare/finalize and every causal original native exchange."""
    directory = packet / 'checked'
    attempts = iter(rows(directory / 'attempts.jsonl'))
    worker = captured(directory, 'worker')
    native = [captured(directory, label) for label in ('indexed', 'modern')]
    for session in native:
        session_exchange(*session, frame('hello'), 'ok')
    init = load(directory / 'initialize.jsonl')
    root = read_original(blocks[0])
    project = session_exchange(*native[0], frame('project', rawBlock=blocks[0].hex()), 'ok')['block']
    exact(worker_projection(project, root), init['block'], 'worker', 'genesis-projection')
    receipts = session_exchange(*native[0], frame('execute', jobs=[init['receipt']['job']]), 'ok')['receipts']
    exact(receipts, [init['receipt']], 'worker', 'original-genesis-receipt')
    session_exchange(*worker, init, 'initialized')

    def snapshot():
        sent, got = worker
        exact(next(sent), frame('snapshot'), 'worker', 'snapshot-request')
        head = next(got)
        exact(head['outcome'], 'snapshot_begin', 'worker', 'snapshot-begin')
        result = [head]
        for frame_ in got:
            result.append(frame_)
            if frame_['outcome'] == 'snapshot_end':
                return result
            exact(frame_['outcome'], 'snapshot_page', 'worker', 'snapshot-page')
        raise Mismatch('worker', 'snapshot-end')

    for height, raw in enumerate(blocks[1:], 1):
        session = native[int(height >= consensus['activations']['nu5'])]
        for candidate in ([bad, raw] if height == 431 else [raw]):
            failed = candidate is bad
            if failed:
                before = snapshot()
            block = read_original(candidate)
            native_block = session_exchange(*session, frame('project', rawBlock=candidate.hex()), 'ok')['block']
            prepare = frame('prepare', block=worker_projection(native_block, block), receivedAt=RECEIVED)
            jobs = session_exchange(*worker, prepare, 'prepared')['jobs']
            for job in jobs:
                check_job(job, block.record(height) | {'profileSha256': PROFILE})
            receipts = session_exchange(*session, frame('execute', jobs=jobs), 'ok')['receipts']
            if failed:
                bad_native(raw, bad, receipts, jobs, consensus)
            else:
                success(receipts, jobs)
            if height == 431 and not failed:
                # These extra counterfactuals were submitted to the checked
                # actor only, not to the unrelated ordinary worker session.
                for _ in range(len(ADAPTER) + 2):
                    next(attempts)
            selected = next(attempts)
            exact(selected['finalize'], frame('finalize', receipts=receipts), 'worker', 'causal-native-receipts')
            reply = session_exchange(*worker, selected['finalize'], 'rejected' if failed else 'accepted')
            if failed:
                exact([reply['stage'], reply['reasonCode']], ['finalize', 'native_invalid'], 'worker', 'binding-failure')
                exact(snapshot(), before, 'worker', 'failed-retained-snapshot')
            else:
                exact([reply['height'], reply['blockHash']], [height, trace.blocks[height].block_hash],
                      'worker', 'accepted-source')
                if height > PARENT:
                    state, = [s for s in meta['observedStates'] if s['height'] == height]
                    exact(worker_tree(snapshot()[0]['state']), worker_tree(state), 'worker', 'installed-state')
    exact(next(attempts, None), None, 'worker', 'excess-attempts')
    for session in (worker, *native):
        session_exchange(*session, frame('close'), 'closed')
        exact([next(iterator, None) for iterator in session], [None, None], 'worker', 'excess-frames')


def check_occurrences(observed, block):
    fields = ('format', 'ordinal', 'span', 'txid')
    occurrences = observed.get('occurrences')
    need(type(occurrences) is list and all(type(row) is dict for row in occurrences),
         'actor', 'occurrence-inventory')
    exact([{k: row.get(k) for k in fields} for row in occurrences],
          [dict(format=t.format, ordinal=i, span=list(t.interval), txid=t.txid)
           for i, t in enumerate(block.transactions)], 'actor', 'occurrences')


def check_actor(packet, blocks, bad, meta, consensus, trace):
    directory = packet / 'checked'
    attempts = iter(rows(directory / 'attempts.jsonl'))
    outputs = iter(rows(directory / 'actor.stdout.jsonl'))
    genesis = next(outputs)
    initial = next(rows(directory / 'initialize.jsonl'))
    exact(genesis['initialization']['blockHash'], trace.blocks[0].block_hash, 'actor', 'genesis-block')
    exact(initial['profileSha256'], PROFILE, 'actor', 'genesis-profile')
    exact(genesis['installed']['height'], 0, 'actor', 'genesis-installation')
    exact('pureFinish' in genesis, False, 'actor', 'genesis-pure-finish')
    exact([genesis.get('saplingSignatureMode'), genesis.get('sproutMode')],
          ['local-redjubjub', 'local'], 'actor', 'genesis-routes')
    before, modern = genesis['installed'], genesis['modern']
    sequence = 0
    retained = {}
    controls = []
    statuses = {'zero-balance-binding': ('complete', 'historical-receipts'),
                RECEIPT_REMOVAL: ('association', 'redjubjub'),
                'omit-binding-zero': ('provider', 'receipt-association'),
                'format-v5': ('provider', 'sapling-inputs')}

    def consume(row, identifier, raw, receipts=None, *, expected_jobs=None):
        nonlocal sequence, before, modern
        sequence += 1
        if receipts is None:
            receipts = row['finalize']['receipts']
        exact(row, attempt(identifier, sequence, raw, receipts), 'actor', 'exact-attempt')
        observed = next(outputs)
        exact([observed['provider'], observed['request'], observed['receivedAt'], observed['before']],
              ['lean-staged', row['request'], RECEIVED, before], 'actor', 'retained-parent-context')
        exact([observed.get('saplingSignatureMode'), observed.get('sproutMode')],
              ['local-redjubjub', 'local'], 'actor', 'checked-routes')
        outcome = observed.get('status')
        if identifier.startswith('h'):
            exact(outcome, 'ok', 'actor', identifier)
            exact(observed.get('pureFinish'), PURE_OK, 'actor', 'pure-finish')
            exact(observed['preparedJobs'], [r['job'] for r in receipts], 'actor', 'complete-prepared-inventory')
            info = read_original(raw)
            check_occurrences(observed, info)
            new = observed['installed']
            exact([new['height'], new['tip'], new['profileSha256']],
                  [int(identifier[1:]), info.block_hash, PROFILE], 'actor', 'original-installation')
            before, modern = new, observed['modern']
        else:
            reason = statuses.get(identifier, ('provider', 'sapling-v4-inputs'))
            exact((outcome, observed.get('kind'), observed.get('code')), ('refused', *reason), 'actor', identifier)
            exact(observed.get('pureFinish'), PURE_REFUSED, 'actor', 'pure-finish')
            exact('occurrences' in observed, False, 'actor', 'refused-occurrences')
            exact([observed['retained'], observed['installed'], observed['modern']],
                  [True, before, modern], 'actor', 'healthy-parent-retained')
            if expected_jobs is not None:
                exact(observed['preparedJobs'], expected_jobs, 'actor', 'refused-prepared-inventory')
            control = {'id': identifier, 'stage': reason[0], 'code': reason[1], 'retained': True}
            if identifier == RECEIPT_REMOVAL:
                exact(observed['saplingTrace'], [], 'actor', 'association-before-sapling')
                control['scope'] = 'receipt-association-only'
            controls.append(control)
        return observed, receipts

    previous_observation = None
    for height, raw in enumerate(blocks[1:], 1):
        if height == 431:
            negative = next(attempts)
            observed, receipts = consume(negative, 'zero-balance-binding', bad)
            bad_native(raw, bad, receipts, observed['preparedJobs'], consensus)
            current = [next(attempts) for _ in range(len(ADAPTER) + 2)]
            good = next(attempts)
            positive = good['finalize']['receipts']
            plan, = plans(raw, PROFILE, consensus, 431)
            scheduled = [(name, poisoned(name, positive, plan, raw)) for name in ADAPTER]
            scheduled.extend(checked_controls(positive, previous_observation))
            for variant, (name, receipts) in zip(current, scheduled, strict=True):
                consume(variant, name, raw, receipts, expected_jobs=[r['job'] for r in positive])
        else:
            good = next(attempts)
        observed, receipts = consume(good, f'h{height}', raw)
        if height in SELECTED or height in (4, 101, 281):
            _, v4, v56, joins = target_plan(raw, height, consensus, trace)
            check_bundles(raw, receipts, v4, v56, joins)
            legacy_layers = [batch for p in v4 for batch in p.layers(sequence)]
            actual_layers = [batch for batch in observed['saplingTrace']
                             if batch['requests'] and batch['requests'][0].get('version') == 4]
            exact(actual_layers, legacy_layers, 'actor', 'exact-zip243-sapling-staged-transcript')
            if height == 430:
                previous_observation, = [r[FIELD] for r in receipts if FIELD in r]
        if height > PARENT:
            state, = [s for s in meta['observedStates'] if s['height'] == height]
            tree = observed['installed']['saplingTree']
            exact([tree['active'], tree['root'], tree['leafCount'], tree['frontier'],
                   observed['installed']['saplingValueBalance']],
                  [True, state['saplingRoot'], state['saplingLeafCount'], state['saplingFrontier'],
                   state['saplingValueBalance']], 'actor', 'installed-tree-and-amount')
            retained[height] = observed['installed']
    exact([next(attempts, None), next(outputs, None)], [None, None], 'actor', 'no-extra-frames')
    return {'role': 'v4-sapling-checked-history', 'states': list(retained.values()), 'controls': controls,
            'accepted': len(blocks) - 1, 'checkedSource': 'genesis-derived-original-byte-finisher'}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('packet', type=Path)
    args = cli.parse_args()
    manifest = load(args.packet / 'manifest.json')
    files = set(p.relative_to(args.packet).as_posix() for p in args.packet.rglob('*') if p.is_file())
    exact(sorted(files), sorted(set(manifest['artifacts']) | {'manifest.json'}), 'seal', 'file-inventory')
    for role, expected in manifest['artifacts'].items():
        p = args.packet / role
        need(not p.is_symlink() and p.resolve().is_relative_to(args.packet.resolve()), 'seal', 'relocation-' + role)
        exact(identity(p), expected, 'seal', role)
    actual = read_targeted(args.packet)
    exact(load(args.packet / 'selected.json'), actual, 'readback', 'selected')
    role = manifest['role']
    if role == 'v4-sapling-checked-history':
        document, prefix = original(args.packet / 'original')
        meta, blocks, bad = fixture(args.packet / 'fixture', document, prefix)
        consensus, trace = material(document, blocks)
        check_checked_launch(args.packet / 'checked')
        check_worker(args.packet, blocks, bad, meta, consensus, trace)
        result = check_actor(args.packet, blocks, bad, meta, consensus, trace)
        exact(load(args.packet / 'checked/readback.json'), result, 'readback', 'checked')
    else:
        exact(role, actual['role'], 'seal', 'role')
    print(json.dumps({'role': role, 'mixed': actual['mixed'], 'links': len(actual['links']),
                      'bindingControl': actual['bindingControl']}, sort_keys=True))


if __name__ == '__main__':
    main()
