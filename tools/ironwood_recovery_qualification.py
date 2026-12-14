"""Bounded source-bound Ironwood recovery and checked-history qualification."""
from collections import Counter
from dataclasses import dataclass
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from historical_capture import SessionCapture, records
from historical_mixed_block_commitments import note_tree_args
from historical_native_mutation import _provider_argv
from historical_v5_bytes import _strict_equal
from integrity import read_contract
from mixed_block_context import (_dump, _dump_lines, _load, _open_stage, _policy, _raw, _request,
                                 _rows, _snapshot_frames, _stage_row, _state_view)
from observations import canonical_hash, identity, source_closure
from orchard_action_context import _option, _session
from qualification import QualificationError, require, run_process
import ironwood_recovery_reference as reference
import mixed_block_context as mixed
from sapling_replay import successful

GATE = 'ironwood-coinbase-recovery'
LANE = 'configured-regtest-nu63'
SEAL = 'ironwood-recovery-selection.json'


@dataclass(frozen=True)
class Fork:
    corpus: str
    height: int
    branch: int
    case: str

    @property
    def lane(self):
        return 'configured-regtest-' + self.corpus

    @property
    def raw(self):
        return f'blocks/{self.height:010}.raw'


INTRO = Fork('nu63', 420, 0x37A5165B, 'ironwood-multi-action')
LATER = Fork('nu7', 480, 0x77190AD9, 'ironwood-nu7-multi-action')
SCHEMA = {'schemaVersion': 2}
POISONS = ('missing-trace', 'extra-trace', 'duplicate-trace', 'reordered-trace',
           'wrong-source', 'wrong-branch', 'wrong-index', 'wrong-action',
           'foreign-cv', 'foreign-nullifier', 'foreign-cmx', 'foreign-epk', 'foreign-note', 'foreign-out',
           'wrong-role', 'wrong-order', 'missing-call', 'extra-call', 'wrong-input', 'wrong-plaintext',
           'summary-recipient', 'summary-value', 'summary-version',
           'missing-output', 'extra-output', 'duplicate-output', 'reordered-output',
           'late-esk', 'late-commit', 'late-epk', 'plaintext-version', 'future-version',
           'short-outgoing', 'short-note', 'scalar-zero', 'scalar-range', 'point-domain',
           'wrong-ovk-input', 'wrong-ock-order', 'wrong-epk-encoding', 'foreign-rho',
           'old-rcm', 'omit-recipient', 'omit-amount', 'omit-psi', 'short-prf', 'pool-swap', 'transaction-swap')
CASE_FAMILIES = {
    INTRO.case: ('ironwood-native', 'ironwood-staged', 'ironwood-continuation'),
    LATER.case: ('ironwood-native', 'ironwood-staged'),
    'ironwood-h420-original': ('ironwood-native', 'ironwood-staged'),
    'ironwood-h421-absent': ('ironwood-absence', 'ironwood-staged'),
    'ironwood-wrong-ovk': ('ironwood-native-rejection', 'ironwood-continuation'),
    **{'ironwood-' + name: ('ironwood-late-check' if name.startswith('late-') or name == 'plaintext-version'
                            else 'ironwood-receipt-refusal',) for name in POISONS},
}
CASE_IDS = frozenset(CASE_FAMILIES)
FAMILIES = frozenset(f for groups in CASE_FAMILIES.values() for f in groups)


def _one(rows, label):
    rows = list(rows)
    require(len(rows) == 1, label + ': expected exactly one')
    return rows[0]


def _flip(value):
    require(isinstance(value, str) and len(value) >= 2, 'empty poison field')
    return ('01' if value[:2] != '01' else '02') + value[2:]


def _target(receipts):
    return _one((r for r in receipts if r['job']['kind'] == 17 and r['job']['txIndex'] == 0), 'recovery receipt')


def _poisons(receipts):
    base = _target(receipts)
    require(base['ok'] is True and len(base['ironwoodRecovery']) >= 2 and len(base['recoveredOutputs']) >= 2,
            'multi-action native receipt missing')
    require(base['ironwoodRecovery'][0]['action'] != base['ironwoodRecovery'][1]['action'] and
            base['recoveredOutputs'][0]['recipient'] != base['recoveredOutputs'][1]['recipient'] and
            base['recoveredOutputs'][0]['value'] != base['recoveredOutputs'][1]['value'],
            'multi-action source and projections not distinguishable')
    result = {}
    for name in POISONS:
        changed = deepcopy(receipts)
        target = _target(changed)
        traces = target['ironwoodRecovery']
        outputs = target['recoveredOutputs']
        calls = traces[0]['calls']
        if name == 'missing-trace': traces.pop()
        elif name == 'extra-trace': traces.append(deepcopy(traces[-1]))
        elif name == 'duplicate-trace': traces[1] = deepcopy(traces[0]); traces[1]['actionIndex'] = 1
        elif name == 'reordered-trace': traces[0], traces[1] = traces[1], traces[0]
        elif name == 'wrong-source': traces[0]['rawSha256'] = _flip(traces[0]['rawSha256'])
        elif name == 'wrong-branch': traces[0]['branchId'] ^= 1
        elif name == 'wrong-index': traces[0]['actionIndex'] = 1
        elif name == 'wrong-action': traces[0]['action'] = traces[1]['action']
        elif name.startswith('foreign-') and name != 'foreign-rho':
            start, end = {'foreign-cv': (0, 32), 'foreign-nullifier': (32, 64),
                          'foreign-cmx': (96, 128), 'foreign-epk': (128, 160),
                          'foreign-note': (160, 740), 'foreign-out': (740, 820)}[name]
            left, right = traces[0]['action'], traces[1]['action']
            traces[0]['action'] = left[:2*start] + right[2*start:2*end] + left[2*end:]
            require(traces[0]['action'] != left, name + ': Actions do not distinguish this field')
        elif name == 'wrong-role': calls[0]['role'] = calls[1]['role']
        elif name == 'wrong-order': calls[0], calls[1] = calls[1], calls[0]
        elif name == 'missing-call': calls.pop()
        elif name == 'extra-call': calls.append(deepcopy(calls[-1]))
        elif name == 'wrong-input': calls[0]['input'] = _flip(calls[0]['input'])
        elif name == 'wrong-plaintext': traces[0]['sdkPlaintext'] = _flip(traces[0]['sdkPlaintext'])
        elif name == 'summary-recipient': outputs[0]['recipient'] = _flip(outputs[0]['recipient'])
        elif name == 'summary-value': outputs[0]['value'] += 1
        elif name == 'summary-version': outputs[0]['plaintextVersion'] = 2
        elif name == 'missing-output': outputs.pop()
        elif name == 'extra-output': outputs.append(deepcopy(outputs[-1]))
        elif name == 'duplicate-output': outputs[1] = deepcopy(outputs[0]); outputs[1]['outputIndex'] = 1
        elif name == 'reordered-output': outputs[0], outputs[1] = outputs[1], outputs[0]
        elif name.startswith('late-'):
            role = {'late-esk': 'esk', 'late-commit': 'commit', 'late-epk': 'epk'}[name]
            call = _one((c for c in calls if c['role'] == role), name)
            call['output'] = _flip(call['output'])
        elif name in ('plaintext-version', 'future-version'):
            version = 2 if name == 'plaintext-version' else 4
            call = calls[5]
            call['output'] = f'{version:02x}' + call['output'][2:]
            traces[0]['sdkPlaintext'] = call['output']
            outputs[0]['plaintextVersion'] = version
        elif name in ('short-outgoing', 'short-note', 'short-prf'):
            call = calls[{'short-outgoing': 1, 'short-note': 5, 'short-prf': 6}[name]]
            call['output'] = call['output'][:-2]
        elif name in ('scalar-zero', 'scalar-range'):
            scalar = 0 if name == 'scalar-zero' else reference.R
            calls[1]['output'] = calls[1]['output'][:64] + scalar.to_bytes(32, 'little').hex()
        elif name == 'point-domain':
            calls[2]['output'] = 'ff' * 64
        elif name in ('wrong-ovk-input', 'wrong-ock-order', 'wrong-epk-encoding'):
            m = bytes.fromhex(calls[0]['input'])
            if name == 'wrong-ovk-input':
                m = m[:16] + bytes([1]) + m[17:]
            elif name == 'wrong-ock-order':
                m = m[:48] + m[80:112] + m[48:80] + m[112:]
            else:
                m = m[:-1] + bytes([m[-1] ^ 128])
            calls[0]['input'] = m.hex()
        elif name == 'foreign-rho':
            calls[6]['input'] = calls[6]['input'][:-64] + traces[1]['action'][64:128]
        elif name in ('old-rcm', 'omit-recipient', 'omit-amount', 'omit-psi'):
            m = bytes.fromhex(calls[9]['input'])
            # personal || seed || 0b || gd || pkd || LE64 || rho || LE256(psi)
            calls[9]['input'] = {'old-rcm': m[:48] + bytes([0x05]) + m[121:153],
                                 'omit-recipient': m[:49] + m[113:],
                                 'omit-amount': m[:113] + m[121:],
                                 'omit-psi': m[:153]}[name].hex()
        elif name in ('pool-swap', 'transaction-swap'):
            if name == 'pool-swap':
                target['job']['kind'] = 14
                target.pop('ironwoodRecovery')
            else:
                target['job']['txIndex'] = 1
        if name in ('pool-swap', 'transaction-swap'):
            require(target['job'] != base['job'], name + ': unchanged foreign job')
            result[name] = changed
            continue
        require(changed != receipts and [r['job'] for r in changed] == [r['job'] for r in receipts],
                name + ': poison changed the job or did nothing')
        result[name] = changed
    return result


def _generated(directory, fork):
    path, manifest = directory / fork.raw, directory / 'context.json'
    require(not directory.is_symlink() and not path.parent.is_symlink() and path.is_file() and
            not path.is_symlink() and manifest.is_file() and not manifest.is_symlink() and
            0 < path.stat().st_size <= 2_000_000, 'invalid generated Ironwood fixture')
    raw = path.read_bytes()
    _strict_equal(_load(manifest, 'Ironwood context'), {'schemaVersion': 1, 'parentHeight': fork.height - 1,
                  'blocks': [{'height': fork.height, 'file': fork.raw,
                              'rawSha256': sha256(raw).hexdigest()}]}, 'Ironwood context manifest')
    return raw


def _restore(actor, stage, fork):
    _strict_equal(actor.call(stage.transitions[0][0])[0], stage.transitions[0][5], 'Ironwood genesis')
    for h in range(1, fork.height):
        prepare, _, finalize, frame, _, accepted = stage.transitions[h]
        observed, _ = actor.call(prepare)
        _strict_equal(observed, {**SCHEMA, 'outcome': 'prepared', 'jobs': [r['job'] for r in frame['receipts']]},
                      f'Ironwood H{h} prepared jobs')
        observed, _ = actor.call(finalize)
        _strict_equal({k: v for k, v in observed.items() if k != 'historyStage'},
                      {k: v for k, v in accepted.items() if k != 'historyStage'}, f'Ironwood H{h} restore')


def _native(native, actor, raw, stage):
    projected, project = native.call({**SCHEMA, 'command': 'project', 'rawBlock': raw.hex()})
    require(projected.get('outcome') == 'ok' and projected['block']['rawSha256'] == sha256(raw).hexdigest(),
            'native projection not bound to original raw bytes')
    prepared, prepare = actor.call({**SCHEMA, 'command': 'prepare', 'block': projected['block'],
                                    'receivedAt': stage.manifest['receivedAt']})
    require(prepared.get('outcome') == 'prepared', 'Ironwood candidate not prepared')
    jobs = prepared['jobs']
    response, execute = native.call({**SCHEMA, 'command': 'execute', 'jobs': jobs})
    require(response.get('outcome') == 'ok' and type(response.get('receipts')) is list,
            'Ironwood native operational failure')
    receipts = response['receipts']
    _strict_equal([r['job'] for r in receipts], jobs[:len(receipts)], 'native ordered jobs')
    return jobs, receipts, {'project': project, 'prepare': prepare, 'execute': execute}


def _attempts(stage, fork, raw, receipts, wrong_raw, wrong_receipts):
    attempts = []
    for h in range(1, fork.height):
        _, prepared, _, finalized, _, _ = stage.transitions[h]
        request = _request(f'ironwood-prefix-{h}', _raw(stage.corpus, stage.index[h], f'H{h}'), job=len(attempts) + 1)
        attempts.append((h, 'ok', {'request': request, 'receivedAt': prepared['receivedAt'], 'finalize': finalized}))
    def add(name, source, rs, outcome):
        request = _request(name, source, job=len(attempts) + 1)
        attempts.append((fork.height, outcome, {'request': request, 'receivedAt': stage.manifest['receivedAt'],
                                        'finalize': {**SCHEMA, 'command': 'finalize', 'receipts': rs}}))
    if fork == LATER:
        add(fork.case, raw, receipts, 'ok')
        return attempts
    add('ironwood-wrong-ovk', wrong_raw, wrong_receipts, ('complete', 'historical-receipts'))
    for name, poisoned in _poisons(receipts).items():
        outcome = (('provider', 'receipt-association') if name in
                   ('missing-output', 'extra-output', 'reordered-output', 'pool-swap', 'transaction-swap')
                   else ('provider', 'ironwood-recovery'))
        add('ironwood-' + name, raw, poisoned, outcome)
    add(fork.case, raw, receipts, 'ok')
    return attempts


def _state(stage, h):
    result = _state_view(stage.states[h], stage.manifest, f'Ironwood H{h}')
    result['ironwoodValueBalance'] = stage.states[h]['ironwoodValueBalance'] if h >= INTRO.height else 0
    return result


def _check_publication(stage, fork, row, raw, header_end):
    """Both generated siblings are the first block of a new history epoch."""
    label = fork.case
    tip = reference._block_hash(raw, header_end)
    parent = raw[4:36][::-1].hex()
    digest = stage.manifest['profileSha256']
    rule, branch, reset = _policy(stage.profile, fork.height)
    require(branch == fork.branch and reset, label + ' not at the selected activation')
    block = row['block']
    _strict_equal([row.get('headerSpan'), block.get('hash'), block.get('rawSha256'),
                   block.get('parentHash'), row['before'].get('tip')],
                  [[0, header_end], tip, sha256(raw).hexdigest(), parent, parent], label + ' original header')
    for key in ('installed', 'modern'):
        state = row[key]
        _strict_equal(state.get('tip'), tip, label + ' ' + key + ' candidate tip')
        _strict_equal([state.get('height'), state.get('profileSha256')], [fork.height, digest],
                      label + ' ' + key + ' height/profile')
    installed = row['installed']
    _strict_equal(installed.get('profile'), stage.manifest['profileId'], label + ' installed profile')
    _strict_equal([row.get('headerRule'), row.get('branch'), row.get('historyReset'),
                   installed.get('historyBranch'), installed.get('historyLeaves')],
                  [rule, branch, reset, branch, 1], label + ' installed epoch')


def _check_history(stage, fork, attempts, rows, expected_outputs):
    require(len(rows) == len(attempts) + 1, 'Ironwood checked history frame count differs')
    require(len({a[2]['request']['id'] for a in attempts}) == len(attempts), 'duplicate Ironwood attempt identity')
    _strict_equal(rows[0]['initialization'], stage.transitions[0][5], 'Ironwood checked genesis')
    _strict_equal(rows[0]['installed'], _state(stage, 0), 'Ironwood genesis state')
    before, modern = rows[0]['installed'], rows[0]['modern']
    failures = {}
    for (height, outcome, frame), row in zip(attempts, rows[1:], strict=True):
        label = frame['request']['id']
        _strict_equal(row['request'], frame['request'], label + ' request')
        _strict_equal(row['receivedAt'], frame['receivedAt'], label + ' time')
        _strict_equal(row['before'], before, label + ' parent')
        require(row.get('provider') == 'lean-staged', label + ' not staged')
        if outcome == 'ok':
            require(row.get('status') == 'ok' and row['installed']['height'] == height, label + ' not installed')
            _strict_equal(row['preparedJobs'], [r['job'] for r in frame['finalize']['receipts']], label + ' jobs')
            if height < fork.height:
                installed = row['installed']
                require(installed['tip'] == stage.index[height]['blockHash'] == stage.transitions[height][5]['blockHash']
                        and installed['profile'] == stage.manifest['profileId']
                        and installed['profileSha256'] == stage.manifest['profileSha256'],
                        label + ' installed a different primary step')
                # The primary runner keeps full snapshot comparisons at selected heights only.
                if height in stage.states:
                    _strict_equal(installed, _state(stage, height), label + ' original state')
                expected = reference.check_receipts(_raw(stage.corpus, stage.index[height], label), height,
                                                    frame['finalize']['receipts']) if height >= INTRO.height else []
                _strict_equal(row.get('ironwoodRecovered'),
                              [{'outputIndex': x['actionIndex'], 'recipient': x['recipient'], 'value': x['value'],
                                'plaintextVersion': x['version']} for x in expected], label + ' original completion')
            else:
                _strict_equal(row.get('ironwoodRecovered'), expected_outputs, label + ' completion outputs')
                raw = bytes.fromhex(frame['request']['sourceHex'])
                header_end, _, spans, _ = reference._source(raw, height)
                _check_publication(stage, fork, row, raw, header_end)
                require(len(spans) == len(expected_outputs) and spans, label + ' source inventory')
                at = spans[-1][1] + 1
                bundle_balance = int.from_bytes(raw[at:at + 8], 'little', signed=True)
                require(len(raw[at:at + 8]) == 8 and
                        row['installed']['ironwoodValueBalance'] == before['ironwoodValueBalance'] - bundle_balance,
                        label + ' installed pool balance differs from original bundle')
                old_pool = modern['pools']['ironwood']
                new_pool = row['modern']['pools']['ironwood']
                require(new_pool['valueBalance'] == row['installed']['ironwoodValueBalance'] and
                        new_pool['leafCount'] == old_pool['leafCount'] + len(spans) and
                        new_pool['root'] != old_pool['root'] and row.get('noteTreeTrace') and
                        row.get('historyTrace') and row['installed']['tip'] != before['tip'],
                        label + ' tree or history publication missing')
            before, modern = row['installed'], row['modern']
        else:
            _strict_equal([row.get('status'), row.get('kind'), row.get('code'), row.get('retained')],
                          ['refused', *outcome, True], label + ' refusal boundary')
            submitted = [r['job'] for r in frame['finalize']['receipts']]
            planned = row['preparedJobs']
            if label in ('ironwood-pool-swap', 'ironwood-transaction-swap'):
                _strict_equal(planned, [r['job'] for r in attempts[-1][2]['finalize']['receipts']],
                              label + ' original job plan')
                require(planned != submitted, label + ' failed to substitute the job')
            else:
                require(isinstance(planned, list) and planned[:len(submitted)] == submitted and
                        (label == 'ironwood-wrong-ovk' or planned == submitted),
                        label + ' failed against a different job plan')
            _strict_equal(row['installed'], before, label + ' retained monetary/tree/history parent')
            _strict_equal(row['modern'], modern, label + ' retained modern state')
            require(not row.get('noteTreeTrace'), label + ' scheduled tree work after failed recovery')
            failures[label] = row
    if fork == LATER:
        return rows[-1], failures
    markers = {
        **{name: 'association' for name in ('wrong-source', 'wrong-branch', 'wrong-index', 'wrong-action',
                                             'foreign-cv', 'foreign-nullifier', 'foreign-cmx',
                                             'foreign-epk', 'foreign-note', 'foreign-out',
                                             'duplicate-trace', 'reordered-trace')},
        **{name: 'cardinality' for name in ('missing-trace', 'extra-trace')},
        **{name: 'transcript' for name in ('wrong-role', 'wrong-order', 'missing-call', 'extra-call', 'wrong-input')},
        **{name: 'summary' for name in ('summary-recipient', 'summary-value', 'summary-version', 'duplicate-output')},
        'wrong-plaintext': 'plaintext', 'late-esk': 'eskMismatch', 'late-commit': 'commitmentMismatch',
        'late-epk': 'ephemeralKeyMismatch', 'plaintext-version': 'plaintextVersion',
        'future-version': 'plaintextVersion', 'scalar-zero': 'outgoingScalar', 'scalar-range': 'outgoingScalar',
        'point-domain': 'outgoingPoint',
        **{name: 'transcript' for name in ('short-outgoing', 'short-note', 'short-prf', 'wrong-ovk-input',
                                          'wrong-ock-order', 'wrong-epk-encoding', 'foreign-rho',
                                          'old-rcm', 'omit-recipient', 'omit-amount', 'omit-psi')},
    }
    for name, marker in markers.items():
        require(marker in str(failures['ironwood-' + name].get('detail')), name + ' did not reach intended check')
    return rows[-1], failures


def _frame(directory, label, frame, direction):
    info = frame[direction]
    path = directory / (label + ('.stdin.raw' if direction == 'request' else '.stdout.raw'))
    with path.open('rb') as stream:
        stream.seek(info['offset']); data = stream.read(info['bytes'])
    require(sha256(data).hexdigest() == info['sha256'], label + ' frame changed')
    row, = records(data)
    return row


def _cases(stage, fork, raw, receipts, wrong_raw, wrong_receipts, rows, frames, generator_output):
    source = reference.check_receipts(raw, fork.height, receipts)
    require(all(x['branchId'] == fork.branch for x in source), 'wrong activation branch')
    require(len(source) >= 2 and any(x['value'] == 0 for x in source) and any(x['value'] > 0 for x in source),
            'genuine multi-action inventory needs nonzero and zero outputs')
    sdk = []
    for line in generator_output.splitlines():
        if line.startswith('Ironwood action '):
            words = line.split()
            require(len(words) == 7 and words[2].endswith(':'), 'malformed SDK recovery observation')
            sdk.append({'actionIndex': int(words[2][:-1]),
                        **dict(word.split('=', 1) for word in words[3:])})
    _strict_equal(sdk, [{'actionIndex': x['actionIndex'], 'recipient': x['recipient'],
                         'value': str(x['value']), 'version': str(x['version']), 'memo': x['memo']}
                        for x in source], 'SDK fixture recovery and original Action order')
    attempts = _attempts(stage, fork, raw, receipts, wrong_raw, wrong_receipts)
    accepted, failures = _check_history(stage, fork, attempts, rows, _target(receipts)['recoveredOutputs'])
    evidence = {fork.case: {'inventory': source, 'frames': frames, 'history': canonical_hash(accepted)}}
    if fork == LATER:
        return evidence
    original = _raw(stage.corpus, stage.index[420], 'original H420')
    original_inventory = reference.check_receipts(original, 420, stage.transitions[420][3]['receipts'])
    require(original_inventory, 'original H420 recovery missing')
    absent_raw = _raw(stage.corpus, stage.index[421], 'original H421')
    absent = reference.check_receipts(absent_raw, 421, stage.transitions[421][3]['receipts'])
    require(absent == [], 'H421 Ironwood absence missing')
    wrong = _target(wrong_receipts)
    require(wrong['ok'] is False and wrong.get('code') == 'coinbase_recovery', 'wrong OVK did not genuinely reject')
    require(sha256(wrong_raw).hexdigest() == wrong['job']['rawSha256'], 'wrong OVK raw/job association')
    by_id = {row['request']['id']: row for row in rows[1:]}
    evidence.update({'ironwood-h420-original': {'inventory': original_inventory},
                     'ironwood-h421-absent': {'rawSha256': sha256(absent_raw).hexdigest()},
                     'ironwood-wrong-ovk': {'history': canonical_hash(failures['ironwood-wrong-ovk'])}})
    for name in POISONS:
        evidence['ironwood-' + name] = {'history': canonical_hash(by_id['ironwood-' + name])}
    # Reconstruct the old transcript request from authenticated plaintext and
    # the original Action, not from offsets in the V3 expansion request.
    first = source[0]
    start = first['actionSpan'][0]
    expected = b'Zcash_ExpandSeed' + bytes.fromhex(first['notePlaintext'])[20:52] + b'\x05' + raw[start+32:start+64]
    submitted = _one((frame['finalize']['receipts'] for _, _, frame in attempts
                      if frame['request']['id'] == 'ironwood-old-rcm'), 'old rcm control')
    call = _target(submitted)['ironwoodRecovery'][0]['calls'][9]
    require(len(expected) == 81 and call['role'] == 'rcm' and call['input'] == expected.hex(),
            'old rcm request differs from the original seed and rho')
    evidence['ironwood-old-rcm']['requestHex'] = expected.hex()
    return evidence


def _inventory(evidence):
    require(set(evidence) == CASE_IDS and len(CASE_IDS) == 5 + len(POISONS),
            'missing or aliased Ironwood positive, native rejection or interpreted case')
    cases = [{'id': key, 'families': list(families), 'executions': 1, **evidence[key]}
             for key, families in CASE_FAMILIES.items()]
    return dict(Counter(f for row in cases for f in row['families'])), cases


def run(root, output, arguments):
    from zpoon import toolchain_identities
    root, output = Path(root), Path(output)
    source = source_closure(root)
    contract = read_contract(root / 'requirements/current-contract.json')['digest']
    tools = toolchain_identities(native=True)
    require(tools == json.loads(arguments.toolchains), 'Ironwood toolchains changed')
    evidence, artifacts = {}, []
    # The NU7 lane replays the original NU6.3 activation and its absent successor through the same checker.
    for fork, observation in ((INTRO, arguments.nu63_observation), (LATER, arguments.nu7_observation)):
        stage = _open_stage(root, arguments, lane=fork.lane, corpus_name=fork.corpus, observation=observation,
                            contract=contract, source=source, toolchains=tools)
        rows, retained = _run_fork(root, output / fork.corpus, arguments, stage, fork, observation, source, contract)
        evidence.update(rows)
        artifacts.extend(retained)
    counts, cases = _inventory(evidence)
    return counts, cases, artifacts


def _run_fork(root, output, arguments, stage, fork, observation, source, contract):
    output.mkdir()
    profile = _option(stage, '--profile')
    generator = Path(arguments.action_context_generator).resolve(strict=True)
    backend = Path(stage.transitions[fork.height-1][5]['historyStage']['backend']).resolve(strict=True)
    worker = Path(_option(stage, '--worker')).resolve(strict=True)
    native_path = Path(_option(stage, '--canopy-adapter')).resolve(strict=True)
    programs = [identity(p, executable=True) for p in (generator, backend, worker, native_path,
                Path(arguments.mixed_probe), Path(arguments.sha_backend), Path(arguments.blake_backend),
                Path(arguments.note_tree_backend))]
    require(programs[1] in stage.observation['executables'], 'Ironwood history backend not sealed')
    commands, launches = [], []
    generated = output / 'generated'
    run_process(root, output, 'generate-ironwood-context', [str(generator), '--ironwood-context', str(profile),
                str(stage.corpus), str(generated)], commands, timeout=600)
    raw = _generated(generated, fork)
    require(sha256(raw).hexdigest() != stage.index[fork.height]['rawSha256'], 'generated fixture aliases retained activation')
    wrong_raw = wrong_receipts = wrong_frames = wrong_jobs = None
    prefix = stage.runtime / 'inputs/corpus/prefix.index.jsonl'
    env = {**os.environ, 'ZPOON_HISTORY_BLAKE2B': str(backend)}
    with _session(root, output, 'ironwood-worker', [str(worker)], launches, env=env) as actor, \
         _session(root, output, 'ironwood-native', _provider_argv(native_path, profile, prefix, None), launches) as native:
        hello, _ = native.call({**SCHEMA, 'command': 'hello'})
        require(hello.get('outcome') == 'ok' and hello.get('profileSha256') == stage.manifest['profileSha256'],
                'Ironwood native profile mismatch')
        _restore(actor, stage, fork)
        snapshot, _ = actor.call({**SCHEMA, 'command': 'snapshot'})
        _strict_equal(snapshot, _snapshot_frames(stage, fork.height-1, 'Ironwood parent'), 'Ironwood parent snapshot')
        if fork == INTRO:
            wrong_raw = _raw(stage.corpus, stage.controls['nu63-ironwood-coinbase-recovery'], 'wrong OVK')
            wrong_jobs, wrong_receipts, wrong_frames = _native(native, actor, wrong_raw, stage)
            verdict, wrong_frames['finalize'] = actor.call({**SCHEMA, 'command': 'finalize', 'receipts': wrong_receipts})
            require(verdict.get('outcome') == 'rejected' and verdict.get('reasonCode') == 'native_invalid',
                    'wrong OVK did not reach native rejection')
            after, _ = actor.call({**SCHEMA, 'command': 'snapshot'})
            _strict_equal(after, snapshot, 'wrong OVK changed parent')
        jobs, receipts, frames = _native(native, actor, raw, stage)
        require(len(receipts) == len(jobs) and all(r['ok'] is True for r in receipts), 'multi-action SDK failure')
        accepted, frames['finalize'] = actor.call({**SCHEMA, 'command': 'finalize', 'receipts': receipts})
        require(accepted.get('outcome') == 'accepted', 'multi-action worker did not resume from parent')
    attempts = _attempts(stage, fork, raw, receipts, wrong_raw, wrong_receipts)
    init, requests = output / 'ironwood-history-initialize.jsonl', output / 'ironwood-history-attempts.jsonl'
    init.write_bytes(stage.transitions[0][0]); _dump_lines(requests, (a[2] for a in attempts))
    argv = [str(Path(p).resolve(strict=True)) for p in (arguments.mixed_probe, arguments.sha_backend, arguments.blake_backend)]
    argv += ['--ironwood-history', str(init), *note_tree_args(arguments.note_tree_backend)]
    _, stdout, _ = run_process(root, output, 'ironwood-history', argv, commands, timeout=600, stdin=requests)
    rows = _rows(Path(stdout), 'Ironwood checked history')
    evidence = _cases(stage, fork, raw, receipts, wrong_raw, wrong_receipts, rows, frames,
                      (output / 'generate-ironwood-context.stdout.log').read_text())
    _dump(output / SEAL, {'source': source, 'contract': contract, 'authority': identity(observation),
                          'reference': identity(root / 'tools/ironwood_recovery_reference.py'),
                          'programs': programs, 'commands': commands, 'launches': launches,
                          'frames': frames, 'wrongFrames': wrong_frames, 'jobs': jobs, 'receipts': receipts,
                          'wrongJobs': wrong_jobs, 'wrongReceipts': wrong_receipts})
    paths = [output / SEAL, generated / 'context.json', generated / fork.raw, init, requests,
             *(Path(c[k]['path']) for c in commands for k in ('stdout', 'stderr')),
             *(Path(l[k]['path']) for l in launches for k in ('stdin', 'stdout', 'stderr'))]
    require(all(identity(Path(p['path']), executable=True) == p for p in programs), 'Ironwood executable changed')
    return evidence, [identity(p) for p in paths]


def require_inventory(cases, families, artifacts, source, contract, observation, *, programs=None, command=None,
                      runtime=None, root=None, toolchains=None):
    if runtime is None:
        seal = _one((Path(a['path']) for a in artifacts if Path(a['path']).parts[-2:] == (INTRO.corpus, SEAL)), 'Ironwood seal')
        runtime = seal.parent.parent
        invocation = _load(runtime.parent / 'invocation.json', 'Ironwood invocation')
        programs, command, toolchains = (invocation[k] for k in ('executables', 'argv', 'toolchains'))
        root = Path(__file__).resolve().parents[1]
    root, runtime, observation = Path(root), Path(runtime), Path(observation)
    def option(flag):
        pos = _one((i for i, value in enumerate(command) if value == flag), flag)
        return Path(command[pos + 1])
    require(option('--root') == root and option('--output') == runtime and option('--nu63-observation') == observation,
            'Ironwood invocation differs')
    require(option('--nu7-observation') != observation, 'Ironwood activation authorities alias')
    require(source_closure(root) == source and read_contract(root / 'requirements/current-contract.json')['digest'] == contract,
            'Ironwood selection is stale')
    for program in programs:
        _strict_equal(identity(Path(program['path']), executable=True), program, 'Ironwood selected binary changed')
    evidence, controls, selected = {}, [], []
    for fork, path in ((INTRO, observation), (LATER, option('--nu7-observation'))):
        directory = runtime / fork.corpus
        files = [a for a in artifacts if Path(a['path']).is_relative_to(directory)]
        selected.extend(files)
        stage_row = _stage_row(path, fork.lane, contract=contract, source=source, toolchains=toolchains)
        require(option_from(stage_row['command'], '--output') == path.parent / 'runtime', 'wrong historical stage')
        evidence.update(_consume_fork(root, directory, fork, path, stage_row, files, programs, option,
                                      source, contract, toolchains, controls))
    require(len(selected) == len(artifacts), 'unexpected Ironwood artifact')
    expected_counts, expected_cases = _inventory(evidence)
    _challenge_inventory(cases, families, expected_counts, expected_cases, controls)
    return controls


def _consume_fork(root, runtime, fork, observation, stage_row, artifacts, programs, option, source, contract,
                  toolchains, controls):
    seal = _load(runtime / SEAL, 'Ironwood selection')
    authority = [source, contract, identity(observation), identity(root / 'tools/ironwood_recovery_reference.py')]
    def bind(values):
        _strict_equal(values, authority, 'Ironwood authority')
    bind([seal[k] for k in ('source', 'contract', 'authority', 'reference')])
    _challenge(controls, fork.corpus + '-stale-source', bind, [_flip(source), *authority[1:]])
    _challenge(controls, fork.corpus + '-stale-reference', bind,
               [*authority[:3], {**authority[3], 'sha256': _flip(authority[3]['sha256'])}])
    _check_launches(seal, runtime, fork, observation, stage_row, artifacts, programs, option)
    stage = _open_stage(root, SimpleNamespace(inputs=option('--inputs')), lane=fork.lane, corpus_name=fork.corpus,
                        observation=observation, contract=contract, source=source, toolchains=toolchains)
    _strict_equal(seal['programs'][1]['path'], str(Path(stage.transitions[fork.height-1][5]['historyStage']['backend']).resolve(strict=True)),
                  'Ironwood history backend')
    return _consume_semantics(runtime, fork, stage, seal, controls)


def _check_launches(seal, runtime, fork, observation, stage_row, artifacts, programs, option, *, bound=None):
    """Use original path labels for comparisons and only mapped files for detached reads."""
    def selected(path):
        return str(path.resolve(strict=True) if bound is None else path)

    def identified(path):
        if bound is None:
            return identity(path)
        mapped = bound(actual[str(path)], path)
        return dict(identity(mapped), path=str(path))

    require(all(p in programs for i, p in enumerate(seal['programs']) if i != 1) and
            seal['programs'][1] in stage_row['executables'], 'Ironwood program not in selected inventory')
    for program in seal['programs']:
        if bound is None:
            _strict_equal(identity(Path(program['path']), executable=True), program, 'Ironwood executable identity')
        else:
            bound(program)
    actual = {a['path']: a for a in artifacts}
    require(len(seal['programs']) == 8 and len(seal['commands']) == 2 and len(seal['launches']) == 2,
            'Ironwood execution inventory differs')
    generator, backend, worker, native, probe, sha, blake, tree = [p['path'] for p in seal['programs']]
    _strict_equal([c['label'] for c in seal['commands']], ['generate-ironwood-context', 'ironwood-history'],
                  'Ironwood process order')
    _strict_equal(seal['commands'][0]['command'],
                  [generator, '--ironwood-context', str(option_from(stage_row['command'], '--profile')),
                   str(option('--inputs') / 'corpora' / fork.corpus), str(runtime / 'generated')],
                  'Ironwood generator invocation')
    _strict_equal(seal['commands'][1]['command'],
                  [probe, sha, blake, '--ironwood-history', str(runtime / 'ironwood-history-initialize.jsonl'),
                   '--note-tree', tree], 'Ironwood checked invocation')
    require(all(c['exitCode'] == 0 and not c.get('timedOut') for c in seal['commands']),
            'Ironwood process did not complete successfully')
    _strict_equal(seal['commands'][1].get('stdin'), identified(runtime / 'ironwood-history-attempts.jsonl'),
                  'Ironwood checked input identity')
    _strict_equal([l['label'] for l in seal['launches']], ['ironwood-native', 'ironwood-worker'],
                  'Ironwood session order')
    _strict_equal(seal['launches'][0]['command'],
                  _provider_argv(Path(native), option_from(stage_row['command'], '--profile'),
                                 observation.parent / 'runtime/inputs/corpus/prefix.index.jsonl', None),
                  'Ironwood native invocation')
    _strict_equal(seal['launches'][1]['command'], [worker], 'Ironwood worker invocation')
    for actual_program, flag in ((generator, '--action-context-generator'), (probe, '--mixed-probe'),
                                 (sha, '--sha-backend'), (blake, '--blake-backend'),
                                 (tree, '--note-tree-backend')):
        _strict_equal(actual_program, selected(option(flag)), 'Ironwood selected executable')
    for actual_program, flag in ((worker, '--worker'), (native, '--canopy-adapter')):
        _strict_equal(actual_program, selected(option_from(stage_row['command'], flag)), 'Ironwood stage executable')
    require(len(actual) == len(artifacts), 'duplicate Ironwood artifacts')
    expected_paths = [runtime / SEAL, runtime / 'generated/context.json', runtime / 'generated' / fork.raw,
                      runtime / 'ironwood-history-initialize.jsonl', runtime / 'ironwood-history-attempts.jsonl',
                      *(Path(c[k]['path']) for c in seal['commands'] for k in ('stdout', 'stderr')),
                      *(Path(l[k]['path']) for l in seal['launches'] for k in ('stdin', 'stdout', 'stderr'))]
    fixed = {str(runtime / name) for name in (
        SEAL, 'generated/context.json', 'generated/' + fork.raw,
        'ironwood-history-initialize.jsonl', 'ironwood-history-attempts.jsonl',
        'generate-ironwood-context.stdout.log', 'generate-ironwood-context.stderr.log',
        'ironwood-history.stdout.log', 'ironwood-history.stderr.log',
        'ironwood-native.stdin.raw', 'ironwood-native.stdout.raw', 'ironwood-native.stderr.raw',
        'ironwood-worker.stdin.raw', 'ironwood-worker.stdout.raw', 'ironwood-worker.stderr.raw')}
    require(set(actual) == fixed and set(actual) == {str(p) for p in expected_paths},
            'Ironwood artifact inventory differs')
    for p in expected_paths:
        _strict_equal(identified(p), actual[str(p)], 'Ironwood artifact changed')
    for process in [*seal['commands'], *seal['launches']]:
        for stream in ('stdin', 'stdout', 'stderr'):
            if process.get(stream) is not None:
                _strict_equal(process[stream], actual[process[stream]['path']], 'Ironwood ' + stream + ' seal')


def _consume_semantics(runtime, fork, stage, seal, controls):
    raw = _generated(runtime / 'generated', fork)
    wrong_raw = None
    exchanges = [(seal['frames'], raw, seal['jobs'], seal['receipts'])]
    if fork == INTRO:
        wrong_raw = _raw(stage.corpus, stage.controls['nu63-ironwood-coinbase-recovery'], 'wrong OVK')
        exchanges.append((seal['wrongFrames'], wrong_raw, seal['wrongJobs'], seal['wrongReceipts']))
    for frames, candidate, jobs, receipts in exchanges:
        projection = _frame(runtime, 'ironwood-native', frames['project'], 'request')
        _strict_equal(projection, {**SCHEMA, 'command': 'project', 'rawBlock': candidate.hex()}, 'native raw request')
        projected = _frame(runtime, 'ironwood-native', frames['project'], 'response')
        prepared_request = _frame(runtime, 'ironwood-worker', frames['prepare'], 'request')
        _strict_equal(prepared_request, {**SCHEMA, 'command': 'prepare', 'block': projected['block'],
                                       'receivedAt': stage.manifest['receivedAt']}, 'prepared projection')
        prepared = _frame(runtime, 'ironwood-worker', frames['prepare'], 'response')
        require(prepared.get('outcome') == 'prepared', 'worker did not prepare')
        _strict_equal(prepared['jobs'], jobs, 'prepared job capture')
        _strict_equal(_frame(runtime, 'ironwood-native', frames['execute'], 'request'),
                      {**SCHEMA, 'command': 'execute', 'jobs': jobs}, 'native execution request')
        response = _frame(runtime, 'ironwood-native', frames['execute'], 'response')
        require(response.get('outcome') == 'ok', 'native execution failed')
        _strict_equal(response.get('receipts'), receipts, 'native receipt capture')
        finalized = frames['finalize']
        _strict_equal(_frame(runtime, 'ironwood-worker', finalized, 'request'),
                      {**SCHEMA, 'command': 'finalize', 'receipts': receipts}, 'worker recovery consumption')
        verdict = _frame(runtime, 'ironwood-worker', finalized, 'response')
        if candidate == raw:
            require(verdict.get('outcome') == 'accepted', 'healthy fork failed to publish')
        else:
            require(verdict.get('outcome') == 'rejected' and verdict.get('reasonCode') == 'native_invalid',
                    'wrong OVK did not reach native rejection')
    attempts = _attempts(stage, fork, raw, seal['receipts'], wrong_raw, seal['wrongReceipts'])
    _strict_equal(_rows(runtime / 'ironwood-history-attempts.jsonl', 'history inputs'), [a[2] for a in attempts],
                  'Ironwood checked requests')
    require((runtime / 'ironwood-history-initialize.jsonl').read_bytes() == stage.transitions[0][0], 'history initialization changed')
    swapped = deepcopy(seal['receipts'])
    calls = _target(swapped)['ironwoodRecovery'][0]['calls']
    calls[0], calls[1] = calls[1], calls[0]
    _challenge(controls, fork.corpus + '-reordered-primitive-results', reference.check_receipts, raw, fork.height, swapped)
    rows = _rows(runtime / 'ironwood-history.stdout.log', 'history output')
    evidence = _cases(stage, fork, raw, seal['receipts'], wrong_raw, seal['wrongReceipts'], rows,
                      seal['frames'], (runtime / 'generate-ironwood-context.stdout.log').read_text())
    final = rows[-1]
    header_end = reference._source(raw, fork.height)[0]
    wrong_tip = _flip(final['installed']['tip'])
    for name, changes in (
            ('installed-tip', {'installed': {'tip': wrong_tip}}),
            ('both-tips', {'installed': {'tip': wrong_tip}, 'modern': {'tip': wrong_tip}}),
            ('profile', {'installed': {'profile': 'foreign'}})):
        altered = {**final, **{key: {**final[key], **fields} for key, fields in changes.items()}}
        _challenge(controls, fork.corpus + '-' + name, _check_publication, stage, fork, altered, raw, header_end)
    return evidence


def challenge_publication(runtime, receipt, source, contract, observation):
    """Replay a positive and its coherently resealed counterexample through
    require_inventory. Never write through a link to the retained campaign."""
    with TemporaryDirectory(dir=runtime.parent) as tmp:
        scratch = Path(tmp) / 'runtime'
        invocation = _load(runtime.parent / 'invocation.json', 'Ironwood invocation')
        invocation['argv'][invocation['argv'].index('--output') + 1] = str(scratch)
        _dump(scratch.parent / 'invocation.json', invocation)
        artifacts = {}
        for original in receipt['artifacts']:
            path = Path(original['path'])
            target = scratch / path.relative_to(runtime)
            target.parent.mkdir(parents=True, exist_ok=True)
            if path.name == SEAL:
                seal = _load(path, 'Ironwood selection')
                for proc in [*seal['commands'], *seal['launches']]:
                    proc['command'] = [str(scratch / Path(arg).relative_to(runtime))
                                       if Path(arg).is_relative_to(runtime) else arg for arg in proc['command']]
                    for key in ('stdin', 'stdout', 'stderr'):
                        if proc.get(key) is not None:
                            proc[key]['path'] = str(scratch / Path(proc[key]['path']).relative_to(runtime))
                _dump(target, seal)
                artifacts[target] = identity(target)
            else:
                os.link(path, target)
                artifacts[target] = {**original, 'path': str(target)}

        def consume(cases):
            return require_inventory(cases, receipt['families'], list(artifacts.values()), source, contract, observation)

        # Relocation itself must preserve the useful, complete baseline.
        consume(receipt['cases'])
        directory = scratch / LATER.corpus
        log = directory / 'ironwood-history.stdout.log'
        seal_path = directory / SEAL
        cases = deepcopy(receipt['cases'])
        case = _one((c for c in cases if c['id'] == LATER.case), LATER.case)
        replacement = log.with_suffix('.altered')
        with log.open('rb') as original, replacement.open('xb') as changed:
            last = next(original)
            for line in original:
                changed.write(last)
                last = line
            row = json.loads(last)
            require(row['request']['id'] == LATER.case and canonical_hash(row) == case['history'],
                    'wrong publication control baseline')
            row['installed']['tip'] = row['modern']['tip'] = '11' * 32
            changed.write(json.dumps(row, separators=(',', ':')).encode() + b'\n')
        replacement.replace(log)
        case['history'] = canonical_hash(row)
        artifacts[log] = identity(log)
        seal = _load(seal_path, 'Ironwood selection')
        seal['commands'][1]['stdout'] = artifacts[log]
        seal_path.unlink()
        _dump(seal_path, seal)
        artifacts[seal_path] = identity(seal_path)
        controls = []
        _challenge(controls, 'nu7-resealed-both-tips', consume, cases)
        control, = controls
        require(control['reason'] == LATER.case + ' installed candidate tip: JSON value differs',
                'resealed publication was not refused for the candidate identity')
        return {**control, 'history': case['history'], 'stdoutSha256': artifacts[log]['sha256'],
                'stdoutBytes': artifacts[log]['bytes'], 'substitutedTip': row['installed']['tip']}


def _challenge(controls, name, check, *args):
    try:
        check(*args)
    except (ValueError, QualificationError) as exc:
        controls.append({'id': name, 'class': 'evidence-consumer-refusal', 'reason': str(exc)})
    else:
        raise QualificationError(name + ': accepted incomplete or substituted evidence')


def _challenge_inventory(cases, families, expected_counts, expected_cases, controls):
    def compare(submitted):
        _strict_equal(submitted, expected_cases, 'Ironwood replay cases')
        _strict_equal(families, expected_counts, 'Ironwood replay families')
        require({c['id'] for c in submitted} == CASE_IDS and len(submitted) == len(CASE_IDS)
                and set(families) == FAMILIES, 'Ironwood case inventory differs')
    compare(cases)
    def challenge(name, rows):
        _challenge(controls, name, compare, rows)
    for i, row in enumerate(cases):
        challenge('omit-' + row['id'], cases[:i] + cases[i+1:])
        challenge('substitute-' + row['id'], cases[:i] + [{**row, 'id': cases[i-1]['id']}] + cases[i+1:])
    for family in ('ironwood-native', 'ironwood-staged', 'ironwood-continuation'):
        stripped = [{**c, 'families': [f for f in c['families'] if f != family]} for c in cases]
        challenge('remove-' + family, stripped)



def _retained_stage(root, run, row, fork):
    """Reconstruct the original primary stage using only relocated capture bytes."""
    runtime = run / fork.lane / 'runtime'
    corpus = runtime / 'inputs/corpus'
    profile_path = root / 'profiles' / (fork.lane + '.json')
    profile = _load(profile_path, fork.lane + ' profile')
    # _corpus_at requires locally bound identities; the outer reader has
    # already authenticated the captured files and their original roles.
    bound = {'inputs': [identity(corpus / name) for name in
                        ('manifest.json', 'prefix.index.jsonl', 'controls.index.jsonl')]}
    corpus, manifest, index, controls = mixed._corpus_at(corpus, bound, fork.corpus)
    require(profile.get('profileId') == fork.lane and
            profile.get('network', {}).get('kind') == 'configured_regtest' and
            identity(profile_path)['sha256'] == manifest['profileSha256'] and
            (runtime / 'inputs/profile.json').read_bytes() == profile_path.read_bytes(),
            fork.lane + ': captured profile differs')
    capture = SessionCapture.at(runtime, 'primary-lean')
    transitions = mixed._transitions(capture, corpus, index, manifest, fork.lane)
    states, snapshots = mixed._states(runtime, index, manifest, fork.lane)
    return mixed._Stage(fork.lane, row, runtime, corpus, manifest, profile, index, controls,
                        transitions, states, snapshots, mixed._snapshot_offsets(capture.paths['response']))


def verify_retained(root: Path, run: Path, stages: dict, source: str, contract: str, toolchains: dict, bound):
    """Consume authenticated original observations without executing or opening recorded paths.

    The caller authenticates the source, captures, receipt, invocation, authorities,
    executables and original file identities before calling this semantic consumer.
    """
    root, run = Path(root), Path(run)
    gate = stages[GATE]
    successful(gate, GATE, 'bounded-control', source, contract, toolchains)
    receipt = _load(run / GATE / 'runtime/receipt.json', GATE + ' receipt')
    cases, families = receipt['cases'], receipt['families']
    require(isinstance(cases, list) and all(isinstance(c, dict) and 'id' in c for c in cases) and
            len(cases) == len(CASE_IDS) and len({c['id'] for c in cases}) == len(cases) and
            {c['id'] for c in cases} == CASE_IDS, 'Ironwood case inventory differs')
    evidence, checks = {}, []
    def option(flag):
        return option_from(gate['command'], flag)
    for fork in (INTRO, LATER):
        row = stages[fork.lane]
        origin = option('--output') / fork.corpus
        observation = option('--' + fork.corpus + '-observation')
        require(observation == option_from(row['command'], '--output').parent / 'stage-observation.json',
                'Ironwood stage association differs')
        successful(row, fork.lane, 'bounded-verification', source, contract, toolchains)
        stage = _retained_stage(root, run, row, fork)
        directory = run / GATE / 'runtime' / fork.corpus
        seal = _load(directory / SEAL, 'Ironwood selection')
        _strict_equal([seal['source'], seal['contract']], [source, contract], 'Ironwood authority')
        artifacts = [a for a in receipt['artifacts'] if Path(a['path']).is_relative_to(origin)]
        _check_launches(seal, origin, fork, observation, row, artifacts, gate['executables'], option, bound=bound)
        _strict_equal(seal['programs'][1]['path'], stage.transitions[fork.height-1][5]['historyStage']['backend'],
                      'Ironwood history backend')
        authority = [source, contract, seal['authority'], seal['reference']]
        def bind(values):
            _strict_equal(values, authority, 'Ironwood authority')
        _challenge(checks, fork.corpus + '-stale-source', bind, [_flip(source), *authority[1:]])
        _challenge(checks, fork.corpus + '-stale-reference', bind,
                   [*authority[:3], {**authority[3], 'sha256': _flip(authority[3]['sha256'])}])
        evidence.update(_consume_semantics(directory, fork, stage, seal, checks))
    counts, expected_cases = _inventory(evidence)
    _challenge_inventory(cases, families, counts, expected_cases, checks)
    return checks


def option_from(argv, flag):
    return Path(argv[_one((i for i, x in enumerate(argv) if x == flag), flag) + 1])
