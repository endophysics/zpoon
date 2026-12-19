"""Original-source Sapling installed-tree observations on the real mixed actor.

The native receipts are retained production observations, not fresh primitive
proofs. Modern Sapling recovery traces added for their replay are supplemental
independent reference results, not native observations. The Pedersen
compression provider is shared by the staged execution and pure
finite-interpretation replay. This module does not claim cryptographic
independence or full historical Sapling provenance.
"""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
from types import SimpleNamespace

from historical_v5_bytes import _strict_equal
from mixed_block_context import _assert_trace, _open_stage, _raw, _request, _rows
from observations import identity
from qualification import require, run_process
from sapling_reference import Q, check_receipt
from sapling_recovery_transport import load_pinned_script_frames
from v4_cases import _parse_v4_transaction
from v5_cases import parse_v5
from v6_reference import _block
from sapling_tree_component import audit_trace, INITIAL_ROOT
from script_sigops_route import MANIFESTS
from historical_capture import records

PROFILE = 'configured-regtest-nu7'

LABEL = 'sapling-tree-genuine'
TARGETS = {
    301: ('v4-compatibility', 4, 1, [
        ([2101, 2133], 'c8a7fa934237583288a87b715bf2ae09f4cba5b78aedc3dd689502b8e0e7a536'),
        ([3049, 3081], '19aecef780601d2cc8dcfa5e6976251d575268294cecf877b4652d24472db471')]),
    412: ('v5-authorized', 5, 0, [
        ([1622, 1654], '5408f2514bd93812b94267eabf885d01192ae6b232a71359033cd4368bd27c16')]),
    425: ('v6-authorized', 6, 1, [
        ([1829, 1861], '4a1d76c2aee9d7cff5d55b217ca3814c4b7d5a0b453d43314db98646524b221b'),
        ([2585, 2617], '952998aca26304dd2512ceabecca3d613dd7de22313a811fd19c2e6122e9f30a')]),
}
PURE = ('sapling-tree-h412', 'sapling-tree-h425')
POISON = 'sapling-tree-h425-wrong-frontier'


def _lines(path: Path, rows) -> None:
    with path.open('x', encoding='utf-8') as out:
        for row in rows:
            out.write(json.dumps(row, sort_keys=True, separators=(',', ':')) + '\n')


def _occurrences(raw: bytes) -> list[dict]:
    block, stop = _block(raw, 0, len(raw))
    require(stop == len(raw), 'Sapling source has trailing bytes')
    result = []
    for tx in block['transactions']:
        start, end = tx['location']
        version = tx['classification']
        if version == 'v4':
            parsed = _parse_v4_transaction(raw, start)
            require(parsed['stop'] == end, 'V4 source interval differs')
            fields = [item['fields']['cmu'] for item in parsed['spans']['saplingOutputSpans']]
        elif version in ('v5', 'v6'):
            parsed = parse_v5(raw, start, end) if version == 'v5' else tx['v6']
            fields = [item['cmu']['location'] for item in parsed['sapling']['outputs']]
        else:
            continue
        for output, span in enumerate(fields):
            a, b = span
            require(start <= a < b <= end and b - a == 32, 'Sapling cmu span differs')
            wire = raw[a:b]
            require(int.from_bytes(wire, 'little') < Q, 'noncanonical original Sapling cmu')
            result.append({'transaction': tx['index'], 'format': int(version[1:]),
                           'output': output, 'span': [a, b], 'cmu': wire.hex()})
    return result


def _poison(finalize: dict) -> dict:
    changed = deepcopy(finalize)
    selected = [r for r in changed['receipts'] if r['job']['kind'] == 7]
    require(len(selected) == 1, 'H425 lacks its unique native Sapling append receipt')
    receipt = selected[0]
    old = receipt['saplingFrontier']
    require(isinstance(old, str) and len(old) >= 2 and receipt['saplingRoot'] is not None,
            'H425 Sapling native result is absent')
    receipt['saplingFrontier'] = ('00' if old[:2] != '00' else '01') + old[2:]
    return changed


def _trace(row, parent, index, height, ordinal, occurrences):
    context = dict(candidate=index[height]['blockHash'], parent=index[height-1]['blockHash'],
                   rawSha256=index[height]['rawSha256'])
    query = dict(initialRoot=INITIAL_ROOT, parentRoot=parent['root'], parentCount=parent['leafCount'],
                 parentFrontier=parent['frontier'], leaves=[o['cmu'] for o in occurrences])
    result = audit_trace(query, row['saplingTreeTrace'], ordinal, context=context)
    return dict(active=height >= 4, root=result['root'], frontier=result['frontier'], leafCount=result['count'])


def _history(row, height, ordinal, computed):
    """Check both Sapling slots in the ZIP 221 hash consuming the new leaf."""
    trace = row['historyTrace']
    before, after = row['before'], row['installed']
    if height < 8:
        require(not trace and after['historyRoot'] is None, 'premature MMR')
        if height >= 4:
            require(row['headerRule'] == 'sapling' and row['block']['commitment'] == computed['root'],
                    'direct Sapling header did not use computed result')
        return
    if height == 8:
        require(row['headerRule'] == 'activation-zero' and row['block']['commitment'] == '00' * 32,
                'wrong Heartwood sentinel')
    elif height < 108:
        require(row['block']['commitment'] == before['historyRoot'], 'wrong retained history header')
    else:
        require(row['block']['commitment'] == row['combined'], 'wrong combined history header')
    require(after['historyLeaves'] == (1 if row['historyReset'] else before['historyLeaves'] + 1),
            'wrong epoch leaf count')
    phase = 1 if height == 8 else 0
    # The first carry consumes an even-count tip. An odd-count tip is
    # the last peak in the left-to-right bag, just before the root hash.
    leaves = after['historyLeaves']
    leaf_stage = 'historyRoot' if leaves == 1 else 'historyBag' if leaves % 2 else 'historyCarry'
    saw_leaf = False
    for index, step in enumerate(trace):
        request = step['request']
        require(phase < 2 and request['occurrence'] == phase and request['job'] == ordinal,
                'wrong job or history phase')
        state = (before, after)[phase]
        branch = state['historyBranch']
        require(step['branchId'] == branch and request['personalization'] ==
                (b'ZcashHistory' + branch.to_bytes(4, 'little')).hex(), 'foreign history branch')
        _assert_trace([dict(requests=[request], replies=step['replies'])], f'H{height} history')
        if (phase == 1 and not saw_leaf and request['stage'] == leaf_stage and
                (leaf_stage != 'historyBag' or index == len(trace) - 2)):
            fmt = 1 + (height >= 108) + (height >= 420)
            # All count fields of a single configured block fit one CompactSize byte.
            require(step['format'] == fmt and len(row['block']['transactions']) < 253, 'history format or size')
            size = 144 + 2 * (1 if height < 253 else 3) + 1 + (fmt - 1) * 65
            data = bytes.fromhex(request['input'])
            leaf = data[-size:]  # singleton reset or right child
            root = bytes.fromhex(computed['root'])[::-1]
            require(leaf[:32] == bytes.fromhex(after['tip'])[::-1] and leaf[48:112] == root + root,
                    f'H{height}: history did not use installed Sapling root')
            saw_leaf = True
        if request['stage'] == 'historyRoot':
            require(request['index'] == state['historyLeaves'] and
                    bytes.fromhex(step['replies'][0]['digest'])[::-1].hex() == state['historyRoot'],
                    'history root mismatch')
            phase += 1
    require(phase == 2 and saw_leaf, 'missing parent or child history root')


def _one_receipt(frame: dict) -> dict:
    selected = [r for r in frame['finalize']['receipts'] if r['job']['kind'] == 7]
    require(len(selected) == 1 and selected[0]['ok'] is True, 'missing successful production append receipt')
    return selected[0]


def _check_actor(output: Path, selected, profile_bytes: bytes, *, transcript=LABEL) -> list[dict]:
    """Only consume the prescribed initialization and original receipt stream."""
    output = Path(output)
    index_path = output / 'prefix.index.jsonl'
    manifest_path = output / 'manifest.json'
    require(identity(manifest_path)['sha256'] == MANIFESTS[PROFILE], 'foreign NU7 corpus')
    manifest = json.loads(manifest_path.read_bytes())
    require(identity(index_path)['sha256'] == manifest['indexSha256'], 'foreign NU7 prefix index')
    index = {x['height']: x for x in _rows(index_path, 'Sapling prefix')}
    attempts = _rows(output / 'attempts.jsonl', 'Sapling attempts')
    require(len(attempts) == 430, 'genuine attempt inventory differs')
    _strict_equal(attempts, attempts_for(selected), 'captured original and receipts')
    require(sha256(profile_bytes).hexdigest() == manifest['profileSha256'], 'foreign Sapling profile bytes')
    require([a['request']['id'] for a in attempts] ==
            [*(f'sapling-tree-h{h}' for h in range(1, 425)), POISON,
             *(f'sapling-tree-h{h}' for h in range(425, 430))], 'genuine attempt identity inventory differs')
    def streamed():
        with (output / (transcript + '.stdout.log')).open('rb') as stream:
            for line in stream:
                value, = records(line)
                yield value
    frames = streamed()
    genesis = next(frames, None)
    require(genesis is not None, 'missing initial observation')
    init, = records((output / 'initialize.jsonl').read_bytes())
    before = genesis['installed']
    require(before['profile'] == init['profileId'] == PROFILE and
            before['profileSha256'] == init['profileSha256'] == manifest['profileSha256'] and
            init['block']['rawSha256'] == index[0]['rawSha256'], 'foreign initialization')
    require(before['height'] == 0 and before['tip'] == index[0]['blockHash'],
            'genuine initialization is not the selected genesis')
    observations = []
    for ordinal, (attempt, row) in enumerate(zip(attempts, frames, strict=True), 1):
        req = attempt['request']
        height = 425 if req['id'] == POISON else int(req['id'].removeprefix('sapling-tree-h'))
        require(req['job'] == ordinal and req['parentHistoryRoot'] is None, 'genuine actor job differs')
        raw = bytes.fromhex(req['sourceHex'])
        require(req['start'] == 0 and req['limit'] == len(raw)
                and sha256(raw).hexdigest() == index[height]['rawSha256'], 'genuine source identity differs')
        _strict_equal(row['request'], req, 'genuine exact request')
        _strict_equal(row['receivedAt'], attempt['receivedAt'], 'genuine received time')
        _strict_equal(row['before'], before, 'genuine retained parent')
        require(row['receivedAt'] == manifest['receivedAt'], 'foreign original block time')
        occurrences = _occurrences(raw)
        computed = _trace(row, before['saplingTree'], index, height, ordinal, occurrences)
        if req['id'] == POISON:
            require((row.get('status'), row.get('kind'), row.get('code'), row.get('retained'))
                    == ('refused', 'sapling-tree', 'receipt-disagreement', True),
                    'wrong-frontier control missed its tree comparison')
            _strict_equal(row['installed'], before, 'wrong-frontier retained state')
            _strict_equal(attempt['finalize'], _poison(attempts[ordinal]['finalize']), 'wrong-frontier-only mutation')
            require(row.get('historyTrace') == [], 'failed tree comparison entered history construction')
            require(computed['root'] == _one_receipt(attempt)['saplingRoot'] and
                    computed['frontier'] != _one_receipt(attempt)['saplingFrontier'], 'poisoned root or healthy frontier')
            continue
        require(row.get('status') == 'ok', f'genuine H{height} did not accept')
        _strict_equal(row['installed']['saplingTree'], computed, f'H{height} computed installation')
        _history(row, height, ordinal, computed)
        if height >= 4:
            native = _one_receipt(attempt)
            _strict_equal([native['saplingRoot'], native['saplingFrontier']],
                          [computed['root'], computed['frontier']], f'H{height} redundant production result')
        receipts = attempt['finalize']['receipts']
        require(isinstance(receipts, list) and bool(receipts), 'genuine production receipts missing')
        for receipt in receipts:
            job = receipt['job']
            require(receipt.get('ok') is True and receipt.get('code') == 'ok'
                    and all(job.get(k) == v for k, v in {
                        'height': height, 'parentHash': index[height-1]['blockHash'],
                        'blockHash': index[height]['blockHash'], 'rawSha256': index[height]['rawSha256'],
                        'profileSha256': before['profileSha256'],
                    }.items()), 'genuine production receipt source association differs')
        _strict_equal(row['preparedJobs'], [r['job'] for r in receipts], 'genuine receipt job plan')
        require(row['installed']['height'] == height and row['installed']['tip'] == index[height]['blockHash'],
                'genuine installed source differs')
        if height == 4:
            parent_tree, installed = before['saplingTree'], row['installed']['saplingTree']
            require(parent_tree['active'] is False and installed['active'] is True
                    and parent_tree['leafCount'] == installed['leafCount'] == 0
                    and parent_tree['root'] == installed['root']
                        == '3e49b5f954aa9d3545bc6c37744661eea48d7c34e3000d82b7f0010c30f4c2fb'
                    and parent_tree['frontier'] == installed['frontier'] == '000000'
                    and not _occurrences(raw),
                    'Sapling activation did not preserve the empty tree')
            observations.append({'id': 'sapling-activation-empty', 'before': before, 'installed': row['installed'],
                                 'saplingTreeTrace': row['saplingTreeTrace']})
        if height in TARGETS:
            label, version, tx, expected = TARGETS[height]
            selected = [o for o in occurrences if o['transaction'] == tx and o['format'] == version]
            _strict_equal([(o['span'], o['cmu']) for o in selected], expected, label + ' source occurrences')
            require(len(occurrences) == len(selected), label + ' unexpected extra source outputs')
            parent_tree, installed = before['saplingTree'], row['installed']['saplingTree']
            require(installed['leafCount'] == parent_tree['leafCount'] + len(occurrences), label + ' leaf count')
            receipt = _one_receipt(attempt)
            _strict_equal(installed['root'], receipt['saplingRoot'], label + ' production root')
            _strict_equal(installed['frontier'], receipt['saplingFrontier'], label + ' production frontier')
            if height in (412, 425):
                _strict_equal(row.get('pureFinish'), {'status': 'ok', 'completionEqual': True,
                    'stateEqual': True, 'headerEqual': True}, label + ' pure finisher')
                auth = [r for r in attempt['finalize']['receipts'] if r['job']['kind'] == 6 and r['job']['txIndex'] == tx]
                require(len(auth) == 1, label + ' source-bound authorization receipt missing')
                # Independently reconstruct the complete public authorization input,
                # in addition to requiring byte-source/capture equality above.
                check_receipt(raw, height, tx, profile_bytes, auth[0]['job']['previousOutputs'], auth[0])
            observations.append({'id': label, 'height': height, 'source': occurrences,
                                 'before': parent_tree, 'installed': installed,
                                 'native': receipt, 'trace': row['saplingTreeTrace'],
                                 'pure': row.get('pureFinish'),
                                 'classification': 'structural-compatibility' if height == 301 else 'authorized-mixed'})
        if height == 420:
            require(row.get('historyReset') is True and before['saplingTree']['leafCount'] > 0,
                    'epoch transition lacks nonempty retained Sapling tree')
            _strict_equal(row['installed']['saplingTree'], before['saplingTree'], 'epoch Sapling preservation')
            observations.append({'id': 'epoch-reset-nonempty', 'before': before, 'installed': row['installed'],
                                 'historyTrace': row['historyTrace'], 'saplingTreeTrace': row['saplingTreeTrace']})
        before = row['installed']
    require([o['id'] for o in observations] == ['sapling-activation-empty', 'v4-compatibility',
            'v5-authorized', 'epoch-reset-nonempty', 'v6-authorized'],
            'genuine observation inventory differs')
    return observations


# One already verified Script campaign. Only its original native receipts, raw
# blocks and genesis are inputs, never its executables or acceptance verdicts.
SCRIPT_MANIFEST = 'b77442ec93db2bfe8c956cb5fdcf275ae6d7b8166cc175597e3e8b48fa696b6a'


def retained(output):
    descriptor = output / 'script-capsule.raw'
    require(descriptor.is_file() and not (output / 'stage-observation.raw').exists(),
            'missing or conflicting retained Script authority')
    require(identity(descriptor)['sha256'] == SCRIPT_MANIFEST, 'unrecognized retained Script campaign')
    origin = json.loads(descriptor.read_bytes())
    for name in ('initialize.jsonl', 'script-history.input.jsonl'):
        item = identity(output / name)
        del item['path']
        _strict_equal(item, origin['roles']['output/history/' + name], 'retained ' + name)
    rows = load_pinned_script_frames(output, descriptor='script-capsule.raw')
    selected = [r for r in rows if r['request']['id'].startswith('original-')][:429]
    require([r['request']['id'] for r in selected] == [f'original-{h}' for h in range(1,430)],
            'incorrect retained production selection')
    return selected


def _current(root, inputs, observation, source, contract, toolchains):
    """Reopen the live, externally selected stage, never four copied status fields."""
    from historical_review_capsule import _capture, _native_exchange
    require(inputs is not None and observation is not None, 'current-nu7 requires live capture inputs')
    stage = _open_stage(root, SimpleNamespace(inputs=inputs), lane=PROFILE, corpus_name='nu7', observation=observation,
                        contract=contract, source=source, toolchains=toolchains)
    native = _capture(stage.runtime, 'primary-modern-primitives', stage.observation)
    selected = []
    for height in range(1, 430):
        label = f'Sapling genuine H{height}'
        raw = _raw(stage.corpus, stage.index[height], label)
        _, prepared, _, finalize, _, _ = stage.transitions[height]
        if height in (412, 425):
            block, jobs, receipts, _ = _native_exchange(native, raw, label)
            _strict_equal(prepared['block'], block, label + ' native projection')
            _strict_equal([r['job'] for r in receipts], jobs, label + ' native jobs')
            _strict_equal(finalize['receipts'], receipts, label + ' native responses')
        selected.append(dict(request=_request(f'original-{height}', raw, job=height),
                             receivedAt=prepared['receivedAt'], finalize=finalize))
    return stage, selected


def check_evidence(output, root, deps, *, current=None):
    """Only the pinned Script lane can be reconsumed without the live capture."""
    if deps['origin'] == 'current-nu7':
        require(current is not None, 'current-nu7 requires live capture; detached export and verification unsupported')
        inputs, observation = current
        saved = output / 'stage-observation.raw'
        require(saved.is_file() and not (output / 'script-capsule.raw').exists() and
                saved.read_bytes() == observation.read_bytes(), 'missing or foreign current-nu7 stage')
        stage, selected = _current(root, inputs, observation, deps['sourceSha256'], deps['contractDigest'], deps['toolchains'])
        require((output / 'initialize.jsonl').read_bytes() == stage.transitions[0][0], 'foreign current initialization')
    else:
        require(deps['origin'] == 'retained-script' and current is None, 'foreign Sapling provenance lane')
        selected = retained(output)
    return _check_actor(output, selected, (root / 'profiles' / f'{PROFILE}.json').read_bytes())


def select(root, output, arguments, source, contract, toolchains):
    output.mkdir()
    if arguments.script_capsule:
        issued = arguments.script_capsule.resolve(strict=True)
        (output / 'script-capsule.raw').write_bytes((issued / 'script-vm-capsule.json').read_bytes())
        for name in ('initialize.jsonl', 'script-history.input.jsonl'):
            (output / name).write_bytes((issued / 'output/history' / name).read_bytes())
        selected = retained(output)
        manifest = (issued / 'objects' / MANIFESTS[PROFILE]).read_bytes()
        index = (issued / 'objects' / json.loads(manifest)['indexSha256']).read_bytes()
    else:
        stage, selected = _current(root, arguments.inputs, arguments.nu7_observation, source, contract, toolchains)
        (output / 'initialize.jsonl').write_bytes(stage.transitions[0][0])
        (output / 'stage-observation.raw').write_bytes(arguments.nu7_observation.read_bytes())
        manifest = (stage.corpus / 'manifest.json').read_bytes()
        index = (stage.corpus / 'prefix.index.jsonl').read_bytes()
    (output / 'manifest.json').write_bytes(manifest)
    (output / 'prefix.index.jsonl').write_bytes(index)
    blocks = output / 'blocks'
    blocks.mkdir()
    for h in (281, *TARGETS):
        (blocks / f'{h:010}.raw').write_bytes(bytes.fromhex(selected[h-1]['request']['sourceHex']))
    return selected


def attempts_for(selected):
    attempts = []
    for height, prepared in enumerate(selected, 1):
        raw = bytes.fromhex(prepared['request']['sourceHex'])
        finalize = prepared['finalize']
        if height == 425:
            attempts.append({'request': _request(POISON, raw, job=len(attempts)+1),
                             'receivedAt': prepared['receivedAt'], 'finalize': _poison(finalize)})
        attempts.append({'request': _request(f'sapling-tree-h{height}', raw, job=len(attempts)+1),
                         'receivedAt': prepared['receivedAt'], 'finalize': finalize})
    return attempts


def run(root, output, arguments, selected, commands):
    path = output / 'attempts.jsonl'
    init = output / 'initialize.jsonl'
    _lines(path, attempts_for(selected))
    argv = [str(Path(p).resolve(strict=True)) for p in
            (arguments.mixed_probe, arguments.sha_backend, arguments.blake_backend)]
    argv += ['--sapling-tree-history', str(init), '--note-tree', str(Path(arguments.note_tree_backend).resolve(strict=True))]
    env = {**os.environ, 'ZPOON_SAPLING_PURE_REPLAY': ','.join(PURE)}
    run_process(root, output, LABEL, argv, commands, timeout=1800, stdin=path, env=env)
    commands[-1]['pureSelection'] = list(PURE)
    return _check_actor(output, selected, (root / 'profiles' / f'{PROFILE}.json').read_bytes())
