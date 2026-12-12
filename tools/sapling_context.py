"""Fresh V5 Sapling context fork and checked-history receipt-consumer controls."""
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import os
from pathlib import Path

from historical_capture import SessionCapture, records
from historical_mixed_block_commitments import note_tree_args
from historical_native_mutation import _provider_argv
from historical_v5_bytes import _strict_equal
from historical_v5_digests import _layers
from mixed_block_context import (_dump, _dump_lines, _load, _raw, _request, _rows, _snapshot_frames,
                                 _snapshot_state, _state_view)
from observations import canonical_hash, identity
from orchard_action_context import _session, _option
from orchard_action_evidence import _one
from sapling_components import sealed
import sapling_evidence as retained
import sapling_balance_reference as balance
from qualification import QualificationError, require, run_process, run_unittest_controls
from sapling_reference import read_block, match_receipts
from utxo_provenance_reference import read_original, replay_component, replay_original
import zip244_reference
import zip229_reference

_PARENT = 428
_TX = 2
_SCHEMA = {'schemaVersion': 2}
_VARIANTS = ('amount', 'script', 'swap', 'duplicate')
_POISONS = ('key-role', 'binding-key', 'message', 'spend-instance', 'output-instance', 'output-swap',
            'spend-proof', 'output-proof', 'spend-signature', 'binding-signature', 'omit-output', 'count-only',
            'balance', 'anchor', 'nullifier', 'spend-rk', 'output-cmu', 'queued', 'validated')
_PREFIX = 'sapling-context-'
_ACCEPT = _PREFIX + 'fork-positive'
_V6 = _PREFIX + 'original-v6-positive'
_ANCHOR = _PREFIX + 'known-anchor-batch'
_CONTROLS = _PREFIX + 'evidence-controls'
_INSTALL = 'sapling-installed-balance'
# The two H429 siblings have distinct byte, job and receipt authorities.
_INSTALL_IDS = {h: _PREFIX + 'installed-h' + str(h) for h in (108, 412, 425, 426)}
CASE_IDS = frozenset({_ACCEPT, _V6, _ANCHOR, _CONTROLS, *_INSTALL_IDS.values()} |
                     {_PREFIX + 'native-' + x for x in _VARIANTS} |
                     {_PREFIX + 'adapter-' + x for x in _POISONS})
FAMILIES = frozenset({'sapling-context-native', 'sapling-context-checked-route',
                      'sapling-context-adapter-refusal', 'sapling-context-crypto-refusal',
                      'sapling-context-controls', _INSTALL})
REQUIRED_TESTS = frozenset({'test_context_variants', 'test_poison_matrix', 'test_inventory',
                            'test_generated_manifest', 'test_exact_trace_scope_and_reply',
                            'test_checked_monetary_retention', 'test_installed_inventory'})
HISTORIES = ('sapling-context-v5-checked', 'sapling-context-v6-checked')

def _generated(directory):
    path = directory / 'blocks/0000000429.raw'
    manifest = directory / 'context.json'
    require(not directory.is_symlink() and not (directory / 'blocks').is_symlink()
            and manifest.is_file() and not manifest.is_symlink() and path.is_file() and not path.is_symlink()
            and 0 < path.stat().st_size <= 2_000_000, 'Sapling generated fixture is not a bounded regular file')
    raw = path.read_bytes()
    expected = {'schemaVersion': 1, 'parentHeight': _PARENT,
                'blocks': [{'height': 429, 'file': 'blocks/0000000429.raw', 'rawSha256': sha256(raw).hexdigest()}]}
    _strict_equal(_load(manifest, 'Sapling context manifest'), expected, 'Sapling generated manifest')
    return raw, identity(manifest), identity(path)

def _variants(previous, max_money):
    require(type(previous) is list and len(previous) == 2, 'Sapling context needs two previous outputs')
    first, second = previous
    require(first != second and first['value'] != second['value'] and first['scriptPubKey'] != second['scriptPubKey'],
            'Sapling context previous amounts and scripts must distinguish both occurrences')
    value = first['value'] + (1 if first['value'] < max_money else -1)
    return {'amount': [{**first, 'value': value}, second.copy()],
            'script': [{**first, 'scriptPubKey': second['scriptPubKey']}, second.copy()],
            'swap': [second.copy(), first.copy()], 'duplicate': [first.copy(), first.copy()]}

def _flip(value):
    require(type(value) is str and len(value) > 0, 'Sapling poison needs hexadecimal data')
    return ('1' if value[0] == '0' else '0') + value[1:]

def _poisons(receipts, ordinal):
    """Only alter observations, never source, prepared jobs or total receipt count."""
    target = _one((i for i, receipt in enumerate(receipts) if receipt['job']['kind'] == 6 and receipt['job']['txIndex'] == ordinal), 'Sapling poison target')
    b = receipts[target]['saplingAuthorization']
    require(len(b['spends']) >= 1 and len(b['outputs']) >= 2 and b['outputs'][0]['inputs'] != b['outputs'][1]['inputs'],
            'Sapling poison needs a Spend and distinguishable Outputs')
    result = {}
    for name in _POISONS:
        rows = deepcopy(receipts)
        receipt = rows[target]
        obs = receipt['saplingAuthorization']
        if name == 'key-role': obs['spendKeySha256'], obs['outputKeySha256'] = obs['outputKeySha256'], obs['spendKeySha256']
        elif name == 'binding-key': obs['bindingKey'] = _flip(obs['bindingKey'])
        elif name == 'message': obs['sighash'] = _flip(obs['sighash'])
        elif name == 'balance': obs['balance'] += 1
        elif name == 'anchor': obs['anchor'] = _flip(obs['anchor'])
        elif name == 'nullifier': obs['spends'][0]['nullifier'] = _flip(obs['spends'][0]['nullifier'])
        elif name == 'spend-rk': obs['spends'][0]['rk'] = _flip(obs['spends'][0]['rk'])
        elif name == 'output-cmu': obs['outputs'][0]['cmu'] = _flip(obs['outputs'][0]['cmu'])
        elif name == 'queued': obs['queued'] = False
        elif name == 'validated': obs['validated'] = False
        elif name == 'spend-instance': obs['spends'][0]['inputs'][0] = _flip(obs['spends'][0]['inputs'][0])
        elif name == 'output-instance': obs['outputs'][0]['inputs'][0] = _flip(obs['outputs'][0]['inputs'][0])
        elif name == 'output-swap': obs['outputs'][0]['inputs'], obs['outputs'][1]['inputs'] = obs['outputs'][1]['inputs'], obs['outputs'][0]['inputs']
        elif name == 'spend-proof': obs['spends'][0]['proof'] = _flip(obs['spends'][0]['proof'])
        elif name == 'output-proof': obs['outputs'][1]['proof'] = obs['outputs'][0]['proof']
        elif name == 'spend-signature': obs['spends'][0]['signature'] = _flip(obs['spends'][0]['signature'])
        elif name == 'binding-signature': obs['bindingSignature'] = _flip(obs['bindingSignature'])
        elif name == 'omit-output': obs['outputs'].pop()
        elif name == 'count-only': del receipt['saplingAuthorization']
        require(rows != receipts and [x['job'] for x in rows] == [x['job'] for x in receipts], 'Sapling poison did not preserve source jobs')
        result[name] = rows
    return result

def _inventory(cases):
    ids = [row['id'] for row in cases]
    require(len(ids) == len(set(ids)) and set(ids) == CASE_IDS and all(type(row.get('executions')) is int and row['executions'] > 0 for row in cases),
            'Sapling context omitted, duplicated, relabeled, or did not execute a required case')

def _restore(worker, stage):
    _strict_equal(worker.call(stage.transitions[0][0])[0], stage.transitions[0][5], 'Sapling fork genesis')
    for h in range(1, _PARENT + 1):
        prepare, _, finalize, frame, _, accepted = stage.transitions[h]
        observed, _ = worker.call(prepare)
        _strict_equal(observed, {**_SCHEMA, 'outcome': 'prepared', 'jobs': [r['job'] for r in frame['receipts']]}, f'Sapling fork H{h} prepared jobs')
        observed, _ = worker.call(finalize)
        _strict_equal({k: v for k, v in observed.items() if k != 'historyStage'},
                      {k: v for k, v in accepted.items() if k != 'historyStage'}, f'Sapling fork H{h} accepted state')
        for k in ('mode', 'backend', 'profileSha256', 'height', 'blockHash', 'parentHash', 'rawSha256'):
            _strict_equal(observed.get('historyStage', {}).get(k), accepted.get('historyStage', {}).get(k), f'Sapling fork H{h}.{k}')

def _native_execute(native, jobs):
    response, frame = native.call({**_SCHEMA, 'command': 'execute', 'jobs': jobs})
    require(response.get('outcome') == 'ok' and type(response.get('receipts')) is list, 'Sapling native execute failed operationally')
    receipts = response['receipts']
    _strict_equal([row['job'] for row in receipts], jobs[:len(receipts)], 'Sapling native ordered jobs')
    native.jobs_submitted += len(jobs)
    native.receipts_observed += len(receipts)
    return receipts, frame

def _anchor_receipts(stage, raw):
    capture = SessionCapture.at(stage.runtime, 'primary-modern-primitives')
    positions = capture.select_requests(lambda row: row.get('command') == 'project' and row.get('rawBlock') == raw.hex())
    number = _one(positions, 'Sapling known-anchor native project')
    req, projection, frames = capture.exchange(number)
    plan, response, more = capture.exchange(number + 2)
    projected, = records(projection); request, = records(plan); result, = records(response)
    require(projected.get('outcome') == 'ok' and request.get('command') == 'execute' and result.get('outcome') == 'ok',
            'Sapling known-anchor native capture is not genuine')
    _strict_equal([r['job'] for r in result['receipts']], request['jobs'][:len(result['receipts'])], 'known-anchor native job prefix')
    return result['receipts'], request['jobs'], frames + more

def _signing_tree(raw, interval, previous, version):
    reader = zip244_reference if version == 5 else zip229_reference
    tx = reader.parse(raw, *interval)
    signing = {'target': 'shielded', 'inputIndex': None, 'hashType': None, 'previousOutputs': previous}
    return reader.signature_tree(tx, signing), signing

def _signature_trace(row, source, bundles, job):
    """Verify every exact BLAKE request/reply against an independently built tree."""
    expected = []
    for bundle in bundles:
        ordinal = bundle.job['txIndex']
        version = bundle.observation['format']
        tree, signing = _signing_tree(source.raw, source.transactions[ordinal].interval, bundle.job['previousOutputs'], version)
        _strict_equal(tree['digest'], bundle.observation['sighash'], 'Sapling independent message')
        scope = {'job': job, 'occurrence': ordinal, 'request': 3, 'signing': signing}
        expected.extend(_layers(tree, scope, version=6 if version == 6 else None))
    _strict_equal(row.get('saplingTrace'), expected, 'Sapling checked exact message transcript')

def _run_history(root, output, arguments, stage, attempts, label, commands, inventories):
    init = output / (label + '-initialize.jsonl')
    init.write_bytes(stage.transitions[0][0])
    initial = identity(init)
    path = output / (label + '-attempts.jsonl')
    _dump_lines(path, (x[2] for x in attempts))
    argv = [str(Path(p).resolve(strict=True)) for p in (arguments.mixed_probe, arguments.sha_backend, arguments.blake_backend)]
    argv += ['--sapling-history', str(init), *note_tree_args(arguments.note_tree_backend)]
    providers = [identity(Path(p), executable=True) for p in (*argv[:3], argv[-1])]
    _, stdout, _ = run_process(root, output, label, argv, commands, timeout=600, stdin=path)
    require(initial == identity(init) and all(identity(Path(p['path']), executable=True) == p for p in providers), 'Sapling checked providers changed')
    rows = check_history(stage, attempts, label, Path(stdout), inventories)
    return rows, [initial, identity(path), commands[-1]['stdout'], commands[-1]['stderr']], providers


def _monetary_view(stage, height, label):
    state = stage.states[height]
    return {**_state_view(state, stage.manifest, label), 'saplingValueBalance': balance.amount(state, label)}


def _primary_publication(stage, inventory):
    """Locate the original worker's snapshot headers, not just the comparison verdict."""
    height = inventory['scope']['height']
    frames, states = [], []
    with (stage.runtime / 'logs/primary-lean.stdout.raw').open('rb') as stream:
        for h in (height - 1, height):
            for offset in stage.snapshot_offsets.get(h, ()):
                stream.seek(offset)
                line = stream.readline()
                header, = records(line)
                state = header['state']
                if state['tip'] == stage.index[h]['blockHash']:
                    _strict_equal(state, stage.states[h], f'Sapling primary H{h} snapshot')
                    frames.append({'offset': offset, 'bytes': len(line), 'sha256': sha256(line).hexdigest()})
                    states.append(state)
                    break
            else:
                raise QualificationError(f'Sapling primary H{h} snapshot missing')
    return {**balance.installation(inventory, *states, f'Sapling primary H{height}'), 'frames': frames}


def check_history(stage, attempts, label, stdout, inventories):
    frames = _rows(stdout, label)
    require(len(frames) == len(attempts) + 1, label + ': missing checked history frames')
    genesis, rows = frames[0], frames[1:]
    _strict_equal(genesis['initialization'], stage.transitions[0][5], label + '.genesis')
    _strict_equal(genesis['installed'], _monetary_view(stage, 0, label), label + '.genesis-state')
    before, modern = genesis['installed'], genesis['modern']
    publications = {}
    for (height, outcome, frame), row in zip(attempts, rows, strict=True):
        _strict_equal(row['request'], frame['request'], label + '.request')
        _strict_equal(row['receivedAt'], frame['receivedAt'], label + '.time')
        balance.amount(row['before'], label + '.parent')
        balance.amount(row['installed'], label + '.installed')
        _strict_equal(row['before'], before, label + '.parent')
        require(row.get('provider') == 'lean-staged' and row.get('status') == ('ok' if outcome == 'ok' else 'refused'), label + '.status')
        jobs = [r['job'] for r in frame['finalize']['receipts']]
        if outcome == 'ok':
            _strict_equal(row['preparedJobs'], jobs, label + '.complete-job-plan')
            require(row['installed']['height'] == height, label + '.installed-height')
            raw_hash = sha256(bytes.fromhex(frame['request']['sourceHex'])).hexdigest()
            if height in inventories:
                inventory = inventories[height]
                _strict_equal(raw_hash, inventory['scope']['rawSha256'], label + '.installed-source')
                publications[height] = balance.installation(inventory, before, row['installed'], f'{label} H{height}')
            before, modern = row['installed'], row['modern']
            if height in stage.states and raw_hash == stage.index[height]['rawSha256']:
                _strict_equal(before, _monetary_view(stage, height, label), label + '.installed-state')
        else:
            kind, code = outcome
            _strict_equal((row.get('kind'), row.get('code'), row.get('retained')), (kind, code, True), label + '.refusal')
            _strict_equal(row['installed']['saplingValueBalance'], before['saplingValueBalance'],
                          label + '.retained-saplingValueBalance')
            _strict_equal(row['installed'], before, label + '.retained-parent')
            _strict_equal(row['modern'], modern, label + '.retained-modern-state')
    require(publications.keys() == inventories.keys(), label + ': missing Sapling monetary publication')
    return rows, publications


def evaluate(stage, profile, raw, raw_id, authorities, connect, history, stage_sha256, captures):
    """Run the same source, context and publication checks on live calls or exact captured bytes."""
    balance.check_factories(captures)
    cases = []
    consensus = stage.profile['consensus']
    amounts = {'maturity': consensus['subsidy']['coinbaseMaturity'], 'max_money': consensus['subsidy']['maxMoney']}
    originals = [_raw(stage.corpus, stage.index[h], f'Sapling context H{h}') for h in range(430)]
    genesis = bytes.fromhex(consensus['genesis']['rawHex'])
    original_trace = replay_original(originals, genesis=genesis, **amounts)
    fork = replay_component((*original_trace.blocks[:429], read_original(raw)), genesis=original_trace.blocks[0], **amounts)
    source = fork.blocks[429]
    require(len(source.transactions) == 3 and source.transactions[0].coinbase and not source.transactions[1].coinbase
            and not source.transactions[_TX].coinbase and source.transactions[_TX].version == 5,
            'Sapling fork must contain coinbase, creator, and V5 Spend')
    coins = fork.contexts[429, _TX]
    require(len(coins) == 2 and coins[0].origin == (429, 1, 1, 0) and coins[1].origin == (428, 1, 1, 0),
            'Sapling fork ordered same-block/parent origins differ')
    _strict_equal([coin.point for coin in coins], list(source.transactions[_TX].inputs), 'Sapling fork outpoints')
    previous = [{'value': coin.output[0], 'scriptPubKey': coin.output[1].hex()} for coin in coins]
    expected = read_block(raw, profile_bytes=profile, height=429, previous_outputs={_TX: previous})
    require(len(expected) == 1 and expected[0].job['txIndex'] == _TX and expected[0].observation['format'] == 5
            and len(expected[0].observation['spends']) == 1 and len(expected[0].observation['outputs']) == 2,
            'Sapling fork lacks the required genuine V5 Spend and Outputs')
    target = expected[0]
    _strict_equal(target.source_spans['transaction'], list(source.transactions[_TX].interval), 'Sapling fork transaction span')
    variants = {}
    for name, vector in _variants(previous, amounts['max_money']).items():
        changed = read_block(raw, profile_bytes=profile, height=429, previous_outputs={_TX: vector})
        require(len(changed) == 1 and changed[0].observation['sighash'] != target.observation['sighash'],
                f'{name}: independent context message did not change')
        _strict_equal(changed[0].observation, {**target.observation, 'sighash': changed[0].observation['sighash']},
                      f'{name}: changed more than the signing message')
        variants[name] = changed[0]
    require(len({x.observation['sighash'] for x in variants.values()}) == len(_VARIANTS), 'Sapling altered messages alias')
    with connect('worker') as actor, connect('native') as native:
        hello, hello_frame = native.call({**_SCHEMA, 'command': 'hello'})
        _strict_equal({k: hello.get(k) for k in ('outcome', 'profileId', 'profileSha256', 'sourcePin')},
                      {'outcome': 'ok', 'profileId': stage.lane, 'profileSha256': stage.manifest['profileSha256'],
                       'sourcePin': authorities['zebraRevision']}, 'Sapling native hello')
        _restore(actor, stage)
        snapshot, snapshot_frame = actor.call({**_SCHEMA, 'command': 'snapshot'})
        _strict_equal(snapshot, _snapshot_frames(stage, _PARENT, 'Sapling fork parent'), 'Sapling exact parent snapshot')
        projection, project_frame = native.call({**_SCHEMA, 'command': 'project', 'rawBlock': raw.hex()})
        require(projection.get('outcome') == 'ok', 'Sapling fork native projection failed')
        block = projection['block']
        _strict_equal({k: block.get(v) for k, v in (('blockHash', 'hash'), ('parentHash', 'parentHash'), ('rawSha256', 'rawSha256'))},
                      {k: source.record(429)[k] for k in ('blockHash', 'parentHash', 'rawSha256')}, 'Sapling fork projection identity')
        prepared, prepare_frame = actor.call({**_SCHEMA, 'command': 'prepare', 'block': block, 'receivedAt': stage.manifest['receivedAt']})
        require(prepared.get('outcome') == 'prepared', 'Sapling fork did not prepare')
        jobs = prepared['jobs']
        job = _one((j for j in jobs if j['kind'] == 6 and j['txIndex'] == _TX), 'Sapling fork prepared job')
        for key, value in target.job.items():
            _strict_equal(job.get(key), value, 'Sapling fork prepared source/context')
        receipts, baseline_frame = _native_execute(native, jobs)
        require(len(receipts) == len(jobs) and all(r['ok'] is True for r in receipts), 'Sapling fork native jobs did not all succeed')
        fork_inventory = balance.inventory(source, 429, expected, receipts, [(_TX, 'v5', captures['v5'])])
        for name, variant in variants.items():
            changed_job = {**job, 'previousOutputs': variant.job['previousOutputs']}
            changed, frame = _native_execute(native, [changed_job])
            match_receipts([variant], changed, failed_tx=_TX)
            cases.append({'id': _PREFIX + 'native-' + name, 'families': ['sapling-context-native'], 'executions': 1,
                          'baselineMessage': target.observation['sighash'], 'alteredMessage': variant.observation['sighash'],
                          'preparedJobSha256': canonical_hash(job), 'submittedJobSha256': canonical_hash(changed_job),
                          'failureStage': changed[0]['saplingFailure'],
                          'frame': {**frame, 'stageSha256': stage_sha256}})
        retried, retry_frame = _native_execute(native, jobs)
        _strict_equal(retried, receipts, 'Sapling healthy retry receipts')
        verdict, finalize_frame = actor.call({**_SCHEMA, 'command': 'finalize', 'receipts': retried})
        _strict_equal({k: verdict.get(k) for k in ('schemaVersion', 'outcome', 'height', 'blockHash')},
                      {**_SCHEMA, 'outcome': 'accepted', 'height': 429, 'blockHash': source.block_hash},
                      'Sapling live healthy V5 acceptance')
        after, after_frame = actor.call({**_SCHEMA, 'command': 'snapshot'})
        live = balance.installation(fork_inventory, _snapshot_state(snapshot, 'Sapling V5 parent'),
                                    _snapshot_state(after, 'Sapling V5 installed'), 'Sapling V5 live')
    cases.append({'id': _ACCEPT, 'families': ['sapling-context-native', 'sapling-context-checked-route', _INSTALL], 'executions': 1,
                  'raw': raw_id, 'scope': source.record(429), 'origins': fork.context(429, _TX),
                  'independentInput': target.observation, 'sourceSpans': target.source_spans,
                  'frames': {name: {**frame, 'stageSha256': stage_sha256} for name, frame in (
                      ('hello', hello_frame), ('parent', snapshot_frame), ('project', project_frame),
                      ('prepare', prepare_frame), ('native', baseline_frame), ('retry', retry_frame),
                      ('finalize', finalize_frame), ('installed', after_frame))}})
    poison = _poisons(receipts, _TX)
    base = []
    for height in range(1, 429):
        _, prepared, _, finalized, _, _ = stage.transitions[height]
        req = _request(f'sapling-context-prefix-{height}', originals[height], job=len(base) + 1)
        base.append((height, 'ok', {'request': req, 'receivedAt': prepared['receivedAt'], 'finalize': finalized}))
    fork_attempts = list(base)
    for name in _POISONS:
        req = _request(_PREFIX + 'adapter-' + name, raw, job=len(fork_attempts) + 1)
        fork_attempts.append((429, ('provider', 'sapling-inputs'),
                              {'request': req, 'receivedAt': stage.manifest['receivedAt'],
                               'finalize': {**_SCHEMA, 'command': 'finalize', 'receipts': poison[name]}}))
    req = _request(_ACCEPT, raw, job=len(fork_attempts) + 1)
    fork_attempts.append((429, 'ok', {'request': req, 'receivedAt': stage.manifest['receivedAt'],
                                     'finalize': {**_SCHEMA, 'command': 'finalize', 'receipts': receipts}}))

    prefix_inventories = {}
    prefix_bundles = {}
    for h, name in _INSTALL_IDS.items():
        fixture = f'h{h}'
        bundles = retained._expectations(original_trace, h, profile, name)
        prefix_bundles[h] = bundles
        prefix_inventories[h] = balance.inventory(original_trace.blocks[h], h, bundles,
            stage.transitions[h][3]['receipts'], [(bundles[0].job['txIndex'], fixture, captures[fixture])])
    fork_rows, fork_publications = history(fork_attempts, HISTORIES[0], {**prefix_inventories, 429: fork_inventory})
    final_row = fork_rows[-1]
    _strict_equal(final_row['installed']['tip'], source.block_hash, 'Sapling checked V5 installed source')
    _signature_trace(final_row, source, expected, fork_attempts[-1][2]['request']['job'])
    _strict_equal(final_row['preparedJobs'], jobs, 'Sapling V5 fresh checked prepared jobs')
    cases[-1]['checkedObservationSha256'] = canonical_hash(final_row)
    cases[-1]['installation'] = {**fork_inventory, 'live': live, 'checked': fork_publications[429]}
    for name, row in zip(_POISONS, fork_rows[len(base):-1], strict=True):
        _strict_equal(row['preparedJobs'], jobs, 'Sapling poisoned checked prepared jobs')
        cases.append({'id': _PREFIX + 'adapter-' + name, 'families': ['sapling-context-adapter-refusal'],
                      'executions': 1, 'checkedObservationSha256': canonical_hash(row), 'retained': True,
                      'retainedSaplingValueBalance': row['installed']['saplingValueBalance']})
    del fork_rows, fork_attempts
    control = stage.controls['nu63-v6-sapling-known-anchor-proof-binding']
    bad_raw = _raw(stage.corpus, control, 'Sapling known anchor')
    bad_receipts, anchor_jobs, anchor_frames = _anchor_receipts(stage, bad_raw)
    alternate = replay_component((*original_trace.blocks[:429], read_original(bad_raw)), genesis=original_trace.blocks[0], **amounts)
    bad_expected = retained._expectations(alternate, 429, profile, _ANCHOR)
    match_receipts(bad_expected, bad_receipts, failed_tx=1)
    good_expected = retained._expectations(original_trace, 429, profile, _V6)
    good_receipts = stage.transitions[429][3]['receipts']
    v6_inventory = balance.inventory(original_trace.blocks[429], 429, good_expected, good_receipts,
                                     [(1, 'v6', captures['v6'])])
    require(good_expected[0].observation['sighash'] == bad_expected[0].observation['sighash']
            and good_expected[0].observation['anchor'] != bad_expected[0].observation['anchor'],
            'Sapling V6 known-anchor invariant differs')
    second = list(base)
    req = _request(_ANCHOR, bad_raw, job=len(second) + 1)
    second.append((429, ('complete', 'historical-receipts'), {'request': req, 'receivedAt': stage.manifest['receivedAt'],
                   'finalize': {**_SCHEMA, 'command': 'finalize', 'receipts': bad_receipts}}))
    req = _request(_V6, originals[429], job=len(second) + 1)
    second.append((429, 'ok', {'request': req, 'receivedAt': stage.manifest['receivedAt'], 'finalize': stage.transitions[429][3]}))
    rows, publications = history(second, HISTORIES[1], {**prefix_inventories, 429: v6_inventory})
    _strict_equal(rows[-2]['preparedJobs'], anchor_jobs, 'Sapling known-anchor checked prepared jobs')
    _signature_trace(rows[-1], original_trace.blocks[429], good_expected, second[-1][2]['request']['job'])
    _strict_equal(rows[-1]['installed']['tip'], original_trace.blocks[429].block_hash, 'Sapling checked V6 installed source')
    for height, inventory in prefix_inventories.items():
        row = rows[height - 1]
        _signature_trace(row, original_trace.blocks[height], prefix_bundles[height], height)
        _strict_equal(fork_publications[height], publications[height], f'Sapling H{height} shared prefix')
        cases.append({'id': _INSTALL_IDS[height], 'families': [_INSTALL], 'executions': 1,
                      'checkedObservationSha256': canonical_hash(row),
                      'installation': {**inventory, 'live': _primary_publication(stage, inventory),
                                       'checked': publications[height]}})
    v4 = [r for r in stage.transitions[301][3]['receipts'] if r['job']['kind'] == 6 and r['job']['txIndex'] == 1]
    require(len(v4) == 1 and v4[0]['ok'] is True and v4[0]['proofs'] == 3 and v4[0]['spendSignatures'] == 1
            and 'saplingAuthorization' not in v4[0], 'Sapling checked V4 regression omitted')
    cases.extend([{'id': _ANCHOR, 'families': ['sapling-context-crypto-refusal'], 'executions': 1,
                   'nativeFrames': anchor_frames, 'failureStage': 'batch', 'checkedObservationSha256': canonical_hash(rows[-2]),
                   'retainedSaplingValueBalance': rows[-2]['installed']['saplingValueBalance']},
                  {'id': _V6, 'families': ['sapling-context-checked-route', _INSTALL], 'executions': 1,
                   'installation': {**v6_inventory, 'live': _primary_publication(stage, v6_inventory),
                                    'checked': publications[429]},
                   'scope': original_trace.blocks[429].record(429), 'independentInput': good_expected[0].observation,
                   'sourceSpans': good_expected[0].source_spans, 'checkedObservationSha256': canonical_hash(rows[-1])}])
    return cases


def run(root, output, arguments, stage, captures):
    """Generate an admitted V5 fork, then exercise two fresh checked-history actors."""
    root, output = Path(root), Path(output)
    require(stage.lane == 'configured-regtest-nu63' and stage.profile['network']['kind'] == 'configured_regtest',
            'Sapling context requires configured NU6.3 history')
    output.mkdir(parents=True, exist_ok=True)
    profile_path = _option(stage, '--profile')
    inputs, authorities = sealed(stage, profile_path)
    profile = profile_path.read_bytes()
    generator = identity(Path(arguments.action_context_generator), executable=True)
    worker = Path(authorities['executables']['worker']['path'])
    native_path = Path(authorities['executables']['canopy']['path'])
    backend = identity(Path(stage.transitions[_PARENT][5]['historyStage']['backend']), executable=True)
    require(backend in stage.observation['executables'], 'Sapling history backend not sealed by stage')
    prefix = stage.runtime / 'inputs/corpus/prefix.index.jsonl'
    prefix_id = identity(prefix)
    require(prefix_id['sha256'] == identity(stage.corpus / 'prefix.index.jsonl')['sha256'], 'Sapling prefix copy differs')
    inputs.extend((generator, backend, prefix_id, identity(Path(__file__)),
                   identity(Path(__file__).with_name('sapling_reference.py')), identity(Path(balance.__file__))))
    commands, launches, artifacts, cases = [], [], [], []
    generated = output / 'generated'
    run_process(root, output, 'generate-sapling-context',
                [generator['path'], '--sapling-context', str(profile_path), str(stage.corpus), str(generated)],
                commands, timeout=600)
    raw, manifest, raw_id = _generated(generated)
    require(raw_id['sha256'] != stage.index[429]['rawSha256'], 'Sapling context aliases original H429')
    artifacts.extend((manifest, raw_id, commands[0]['stdout'], commands[0]['stderr']))
    inputs.extend(identity((stage.corpus / stage.index[h]['path']).resolve()) for h in range(430))

    def connect(role):
        argv = [str(worker)] if role == 'worker' else _provider_argv(native_path, profile_path, prefix, None)
        env = {**os.environ, 'ZPOON_HISTORY_BLAKE2B': backend['path']} if role == 'worker' else None
        return _session(root, output, 'sapling-context-' + role, argv, launches, env=env)

    providers = []
    def history(attempts, label, inventories):
        rows, files, observed = _run_history(root, output, arguments, stage, attempts, label, commands, inventories)
        if providers:
            _strict_equal(providers, observed, 'Sapling checked provider identities')
        else:
            providers.extend(observed)
        artifacts.extend(files)
        return rows

    cases = evaluate(stage, profile, raw, raw_id, authorities, connect, history,
                     identity(arguments.nu63_observation)['sha256'], captures)
    artifacts.extend(row[side] for row in launches for side in ('stdin', 'stdout', 'stderr'))
    counts, tests, _ = run_unittest_controls(root, output, gate='sapling-context-controls',
                                              tests=('test_sapling_context.py',), family='sapling-context-controls')
    test, = tests
    inputs.append(test['script'])
    require(REQUIRED_TESTS == set(test['passedCases']),
            'Sapling context control omitted')
    cases.append({**test, 'id': _CONTROLS, 'families': ['sapling-context-controls']})
    _inventory(cases)
    families = dict(Counter(family for row in cases for family in row['families']))
    families['sapling-context-controls'] = counts['sapling-context-controls']
    require(set(families) == FAMILIES and all(v > 0 for v in families.values()), 'Sapling context family inventory differs')
    require(all(identity(Path(item['path'])) == item for item in inputs), 'Sapling context authority changed')
    report = output / 'sapling-context-evidence.json'
    _dump(report, {'families': families, 'cases': cases, 'authorities': authorities, 'inputs': inputs,
                   'generator': commands[0], 'histories': commands[1:], 'manifest': manifest,
                   'launches': launches, 'checkedProviders': providers,
                   'scope': 'fresh generated V5 verifier and checked actors; batch rejection is not an individual proof verdict'})
    artifacts.extend((test['stdout'], test['stderr'], identity(report)))
    return families, cases, artifacts
