"""Check independent Sapling expectations against the fresh historical capture."""
from hashlib import sha256
import json
from pathlib import Path

from historical_capture import records
from historical_v5_bytes import _strict_equal
from observations import identity
from sapling_components import sealed
from sapling_balance_reference import amount
from orchard_action_evidence import (_retained_raw, _captures, _rows, _one,
                                     _check_repair_gap)
from qualification import require, run_unittest_controls
from sapling_reference import read_block, match_receipts
from utxo_provenance_reference import read_original, replay_component, replay_original

_CONTROL = 'nu63-v6-sapling-known-anchor-proof-binding'
_V4 = 301  # V4 Spend + two Outputs through the shared post-NU5 provider.
_SOURCES = {108: 'sapling-coinbase-h108', _V4: 'sapling-v4-regression-h301',
            412: 'sapling-coinbase-h412', 425: 'sapling-output-only-h425',
            426: 'sapling-output-only-h426', 429: 'sapling-spend-h429'}
_NEGATIVE = 'sapling-known-anchor-h429'
_TEST = 'sapling-independent-reference-controls'
_CASE_LEVELS = {**{v: 'genuine-native-accepted' for v in _SOURCES.values()},
                _NEGATIVE: 'genuine-native-rejected', _TEST: 'standalone-reference'}
CASE_IDS = frozenset(_CASE_LEVELS)
FAMILIES = frozenset({'sapling-source-inventory', 'sapling-native-authorization',
                      'sapling-negative-continuation', 'sapling-independent-controls'})
_REQUIRED_TESTS = frozenset({'test_jubjub_group_and_encoding', 'test_explicit_input_layout_and_boundaries',
                             'test_binding_signs_and_multiplicity', 'test_strict_receipt_inventory_and_coupled_mutation',
                             'test_bundle_shapes_and_cross_transaction_substitution', 'test_independent_statement_clauses_and_domains',
                             'test_evidence_inventory_and_failure_stage', 'test_multi_item_swaps_and_omissions',
                             'test_retained_input_identity_rejects_stale_and_substituted'})

def _inventory(cases):
    actual = {case['id']: case['receiptLevel'] for case in cases}
    require(len(actual) == len(cases) and actual == _CASE_LEVELS
            and all(type(case.get('executions')) is int and case['executions'] > 0 for case in cases),
            'Sapling required case missing, duplicated, mislabeled or unexecuted')

def _route(stage, captures, name, raw, expected, *, failure=False, v4=False):
    native, worker, projects, prepares = captures
    project_at, prepare_at = projects[name], prepares[name]
    project, execute = native.exchange(project_at), native.exchange(project_at + 2)
    prepare, finalize = worker.exchange(prepare_at), worker.exchange(prepare_at + 2)
    _strict_equal(records(project[0]), [{'schemaVersion': 2, 'command': 'project', 'rawBlock': raw.hex()}], name + '.source')
    projection, = records(project[1]); request, = records(execute[0]); response, = records(execute[1])
    lean_req, = records(prepare[0]); prepared, = records(prepare[1])
    final_req, = records(finalize[0]); verdict, = records(finalize[1])
    for frame, fields in ((projection, {'outcome': 'ok'}), (request, {'command': 'execute'}),
                          (response, {'outcome': 'ok'}), (lean_req, {'command': 'prepare'}),
                          (prepared, {'outcome': 'prepared'}), (final_req, {'command': 'finalize'})):
        _strict_equal({key: frame.get(key) for key in ('schemaVersion', *fields)}, {'schemaVersion': 2, **fields}, name + '.protocol')
    block, jobs, receipts = projection['block'], request['jobs'], response['receipts']
    _strict_equal(lean_req['block'], block, name + '.projection')
    _strict_equal(lean_req['receivedAt'], stage.manifest['receivedAt'], name + '.receivedAt')
    _strict_equal(prepared['jobs'], jobs, name + '.prepared-jobs')
    _strict_equal(final_req['receipts'], receipts, name + '.finalized-receipts')
    _strict_equal([r['job'] for r in receipts], jobs[:len(receipts)] if failure else jobs, name + '.job-order')
    if v4:
        legacy = [r for r in receipts if r['job']['kind'] == 6 and r['job']['txIndex'] == 1]
        require(len(legacy) == 1 and legacy[0]['ok'] is True and legacy[0]['proofs'] == 3
                and legacy[0]['spendSignatures'] == 1 and legacy[0]['bindingSignatures'] == 1
                and 'saplingAuthorization' not in legacy[0], name + ': V4 legacy verification missing')
    else:
        match_receipts(expected, receipts, failed_tx=1 if failure else None)
        for bundle in expected:
            for k, v in (('hash', 'blockHash'), ('parentHash', 'parentHash'), ('rawSha256', 'rawSha256')):
                _strict_equal(block[k], bundle.job[v], name + '.raw-projection')
    if failure:
        require(receipts and receipts[-1]['ok'] is False and all(r['ok'] is True for r in receipts[:-1]), name + ': not first native failure')
        _strict_equal(verdict, {'schemaVersion': 2, 'outcome': 'rejected', 'stage': 'finalize', 'reasonCode': 'native_invalid'}, name + '.rejection')
    else:
        require(verdict['outcome'] == 'accepted', name + ': not accepted')
    return {'projection': block, 'receipts': receipts, 'verdict': verdict, 'frames': project[2] + execute[2] + prepare[2] + finalize[2],
            'prepareSequence': prepare_at, 'finalizeSequence': prepare_at + 2}

def _expectations(trace, height, profile, name):
    block = trace.blocks[height]
    previous = {ordinal: [{'value': coin.output[0], 'scriptPubKey': coin.output[1].hex()} for coin in trace.contexts[height, ordinal]]
                for ordinal in range(len(block.transactions))}
    bundles = read_block(block.raw, profile_bytes=profile, height=height, previous_outputs=previous)
    wanted = {108: (0, 5, 0, 1, True), 412: (0, 5, 0, 1, True),
              425: (1, 6, 0, 2, False), 426: (2, 6, 0, 2, False), 429: (1, 6, 1, 2, False)}[height]
    require(len(bundles) == 1, name + ': unexpected Sapling bundle inventory')
    b = bundles[0]; tx = block.transactions[b.job['txIndex']]
    actual = (b.job['txIndex'], b.observation['format'], len(b.observation['spends']), len(b.observation['outputs']), tx.coinbase)
    require(actual == wanted, name + ': source transaction selection differs')
    _strict_equal(b.source_spans['transaction'], list(tx.interval), name + '.transaction-span')
    return bundles

def evaluate(stage, profile):
    """Derive cases from original bytes, primary frames and state events, also on replay."""
    retained = {}
    for row in _rows(stage.runtime / 'input-files.jsonl'):
        require(row['path'] not in retained, 'Sapling retained raw inventory duplicate')
        retained[row['path']] = row
    entries = {name: stage.index[h] for h, name in _SOURCES.items()}
    entries[_NEGATIVE] = stage.controls[_CONTROL]
    raw_inputs = {name: _retained_raw(stage, entry, name, retained) for name, entry in entries.items()}
    captures = _captures(stage, raw_inputs)
    from mixed_block_context import _raw
    consensus = stage.profile['consensus']
    amounts = {'maturity': consensus['subsidy']['coinbaseMaturity'], 'max_money': consensus['subsidy']['maxMoney']}
    trace = replay_original((_raw(stage.corpus, stage.index[h], f'Sapling history H{h}') for h in range(430)),
                            genesis=bytes.fromhex(consensus['genesis']['rawHex']), **amounts)
    events = list(enumerate(_rows(stage.runtime / 'events.jsonl')))
    cases, healthy = [], {}
    for height, name in _SOURCES.items():
        bundles = [] if height == _V4 else _expectations(trace, height, profile, name)
        route = _route(stage, captures, name, raw_inputs[name][0], bundles, v4=height == _V4)
        _strict_equal(route['receipts'], stage.transitions[height][3]['receipts'], name + '.retained-receipts')
        _strict_equal(route['verdict'], stage.transitions[height][5], name + '.retained-verdict')
        order, event = _one(((i, e) for i, e in events if e.get('lane') == 'primary' and e.get('kind') == 'block' and e.get('height') == height), name)
        _strict_equal(event['candidate'], {'outcome': 'accepted', 'response': route['verdict'], 'failedNativeKind': None}, name + '.candidate')
        _strict_equal(event['acceptedLedgerObservation']['rawBoundProjection'], route['projection'], name + '.accepted-source')
        _strict_equal(event['acceptedLedgerObservation']['primitiveReceipts'], route['receipts'], name + '.accepted-receipts')
        require(event['canopyFullCommitPresent'] is True and len(event['references']) == 1 and event['references'][0]['outcome'] == 'accepted', name + ': no Zebra acceptance')
        _strict_equal({k: event[k] for k in ('height', 'blockHash', 'rawSha256', 'parentHash')}, trace.blocks[height].record(height), name + '.scope')
        cases.append({'id': name, 'receiptLevel': 'genuine-native-accepted', 'executions': 1,
                      'scope': trace.blocks[height].record(height), 'raw': raw_inputs[name][1],
                      'bundles': [{'job': b.job, 'independentInput': b.observation, 'sourceSpans': b.source_spans} for b in bundles],
                      'frames': route['frames'], 'eventOrder': order})
        if height == _V4:
            tx = trace.blocks[height].transactions[1]
            require(tx.version == 4, 'Sapling legacy regression does not select V4')
            cases[-1]['legacy'] = {'txIndex': 1, 'interval': list(tx.interval),
                                  'receipt': _one((r for r in route['receipts'] if r['job']['kind'] == 6
                                                   and r['job']['txIndex'] == 1), name)}
        healthy[height] = (bundles, route, order)
    control = entries[_NEGATIVE]
    require(control['parentHeight'] == 428 and control['witnessHeight'] == 429 and control['parentHash'] == stage.index[428]['blockHash']
            and control['targetedNativeKind'] == 6 and control['target'] == 'sapling_anchor_proof_binding'
            and control['sourceStage'] == 'commit' and control['sourceCode'] == 'zebra_rejected'
            and control['sourceDetail'] == 'Transaction(SaplingVerificationFailed)', 'Sapling known-anchor control selection differs')
    alt = replay_component((*trace.blocks[:429], read_original(raw_inputs[_NEGATIVE][0])), genesis=trace.blocks[0], **amounts)
    altered = _expectations(alt, 429, profile, _NEGATIVE)
    route = _route(stage, captures, _NEGATIVE, raw_inputs[_NEGATIVE][0], altered, failure=True)
    good, good_route, good_order = healthy[429]
    original, changed = good[0].observation, altered[0].observation
    _strict_equal(good[0].source_spans, altered[0].source_spans, 'reanchor source intervals')
    start, stop = good[0].source_spans['transaction']
    left, right = good[0].source_spans['anchor']
    normal_raw, alternate_raw = raw_inputs[_SOURCES[429]][0], raw_inputs[_NEGATIVE][0]
    require(normal_raw[start:left] == alternate_raw[start:left] and normal_raw[right:stop] == alternate_raw[right:stop],
            'reanchor changed another transaction byte')
    _strict_equal(good[0].job['previousOutputs'], altered[0].job['previousOutputs'], 'reanchor resolved previous outputs')
    require(original['anchor'] != changed['anchor'] and original['sighash'] == changed['sighash'], 'V6 reanchor message invariance missing')
    original_tx = good_route['projection']['transactions'][1]
    changed_tx = route['projection']['transactions'][1]
    require(original_tx['hash'] == changed_tx['hash'] and original_tx['authDigest'] != changed_tx['authDigest'],
            'V6 reanchor TxID/authorization digest distinction missing')
    _strict_equal(changed['anchor'], bytes.fromhex(stage.states[425]['saplingRoot'])[::-1].hex(), 'known historical anchor')
    _strict_equal(original['anchor'], bytes.fromhex(stage.states[428]['saplingRoot'])[::-1].hex(), 'parent historical anchor')
    for key in ('bindingKey', 'bindingSignature', 'balance', 'outputs'):
        _strict_equal(original[key], changed[key], 'reanchor unchanged ' + key)
    for old, new in zip(original['spends'], changed['spends'], strict=True):
        _strict_equal({k: v for k, v in old.items() if k != 'inputs'}, {k: v for k, v in new.items() if k != 'inputs'}, 'reanchor unchanged spend')
        require(old['inputs'][:4] == new['inputs'][:4] and old['inputs'][5:] == new['inputs'][5:] and old['inputs'][4] != new['inputs'][4], 'anchor is not the changed verifier input')
    order, event = _one(((i, e) for i, e in events if e.get('lane') == 'primary' and e.get('kind') == 'consensus_control' and e.get('control', {}).get('name') == _CONTROL), _NEGATIVE)
    _strict_equal(event['control'], control, _NEGATIVE + '.indexed-control')
    _strict_equal(event['candidate'], {'outcome': 'rejected', 'response': route['verdict'], 'failedNativeKind': 6}, _NEGATIVE + '.candidate')
    _strict_equal(event['references'], [{'schemaVersion': 2, 'outcome': 'rejected', 'stage': 'commit',
                  'reasonCode': control['sourceCode'], 'reason': control['sourceDetail']}], _NEGATIVE + '.Zebra-rejection')
    require(event['expectedConsensusNegative'] is True and event['observedConsensusNegative'] is True, 'known-anchor rejection not exercised')
    positions = []
    for side in ('before', 'after'):
        at, snap = _one(((i, e) for i, e in events if e.get('lane') == 'primary' and e.get('kind') == 'complete_state_equal' and e.get('height') == 428 and e.get('label') == f'{_CONTROL}-{side}'), _NEGATIVE + side)
        _strict_equal(snap['state'], stage.states[428], _NEGATIVE + '.parent-state')
        _strict_equal(_one((x['snapshot'] for x in snap['snapshots'] if x['source'] == 'candidate'), _NEGATIVE), stage.snapshots[428], _NEGATIVE + '.parent-snapshot')
        positions.append(at)
    require(positions[0] < order < positions[1] < good_order and route['finalizeSequence'] < good_route['prepareSequence'], 'Sapling healthy continuation is not after rejection')
    gap = _check_repair_gap(captures[1], route['finalizeSequence'] + 2, good_route['prepareSequence'], _NEGATIVE)
    cases.append({'id': _NEGATIVE, 'receiptLevel': 'genuine-native-rejected', 'executions': 1, 'raw': raw_inputs[_NEGATIVE][1],
                  'scope': alt.blocks[429].record(429), 'frames': route['frames'], 'eventOrder': order, 'sameWorkerGap': gap,
                  'independentInput': changed, 'sourceSpans': altered[0].source_spans, 'failureStage': 'batch',
                  'unchangedParent': stage.snapshots[428], 'retainedSaplingValueBalance': amount(stage.states[428], _NEGATIVE),
                  'healthySameParent': _SOURCES[429]})
    return cases


def run(stage, output, profile_path):
    """Consume only sealed, fresh NU6.3 capture; never reuse old receipts."""
    profile_path = profile_path.resolve(strict=True)
    output.mkdir(parents=True, exist_ok=True)
    inputs, authorities = sealed(stage, profile_path)
    inputs.extend([identity(Path(__file__)), identity(Path(__file__).with_name('sapling_reference.py')),
                   identity(Path(__file__).with_name('sapling_relation_reference.py'))])
    profile = profile_path.read_bytes()
    cases = evaluate(stage, profile)
    inputs.extend(row['raw'] for row in cases)
    counts, tests, _ = run_unittest_controls(profile_path.parent.parent, output, gate='sapling-reference',
                                              tests=('test_sapling_evidence.py',), family='sapling-independent-controls')
    test, = tests
    require(_REQUIRED_TESTS == set(test['passedCases']), 'mandatory Sapling independent controls differ')
    cases.append({**test, 'id': _TEST, 'receiptLevel': 'standalone-reference'})
    _inventory(cases)
    families = {'sapling-source-inventory': len(_SOURCES), 'sapling-native-authorization': len(_SOURCES) - 1,
                'sapling-negative-continuation': 1, **counts}
    require(set(families) == FAMILIES and all(v > 0 for v in families.values()), 'Sapling family omitted')
    inputs.append(test['script'])
    require(all(identity(Path(x['path'])) == x for x in inputs), 'Sapling evidence input changed during qualification')
    report = output / 'sapling-evidence.json'
    with report.open('x', encoding='utf-8') as stream:
        json.dump({'families': families, 'authorities': {**authorities, 'inputs': inputs}, 'cases': cases,
                   'scope': 'independent source comparison and batch observations; not proof soundness or per-proof verdicts'}, stream)
        stream.write('\n')
    return families, cases, [test['stdout'], test['stderr'], identity(report)]
