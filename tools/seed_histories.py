"""Original-byte configured research histories and seed-audit controls."""
from copy import deepcopy
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import shutil

from branch_sessions import empty_report_evidence, same_rows
from sapling_recovery_transport import SCRIPT_AUTHORITY, load_pinned_script_frames
import seed_reference as reference

CASES = ('original-boundaries', 'no-seed-schedule', 'seed-zero', 'seed-exact', 'seed-surplus',
         'seed-shortfall', 'retained-restoration', 'same-height-fork', 'pre-nu6-fork',
         'reissuance', 'occurrence-refusals', 'fee-model', 'pending-noninterference',
         'unspendable-claim', 'checkpoint-relocation', 'coincident-reissuance', 'genesis-issuance')

FIXTURES = {
    'seed-h279-exact.json': '310f4332e321be429d35c551731ac602e736863fbb6784fb78d2dc8f839c4c3b',
    'seed-h279-unspendable.json': '849d45413e6bdbcf3f7e1db5308676595e32654595cd45fdfbf2a878fad5fcf3',
    'seed-h481-reissue.json': '5030487a2a1038331e478c823b346e4279977223daa2f6e096d20d93815110c2',
    'seed-h480-coincident.json': '03e91c04517863bc869add0edeab31f0f91a1f1f0f7450c21e2b48d3d6358709',
    'seed-h481-coincident.json': 'c84a0c31108d95ac38b1dd1da3979f3ef714f57ca86ecc9eae02efd3705d0e5b',
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def stage(root, authority, dest):
    root, authority, dest = Path(root), Path(authority), Path(dest)
    dest.mkdir(parents=True, exist_ok=False)
    for name in ('script-vm-capsule.json', 'initialize.jsonl', 'script-history.input.jsonl', 'script-fork.input.jsonl'):
        source = authority / name if name == 'script-vm-capsule.json' else authority / 'output/history' / name
        shutil.copyfile(source, dest / name)
    for name in FIXTURES:
        shutil.copyfile(root / 'fixtures' / name, dest / name)
    _pinned(dest)


def _pinned(inputs):
    inputs = Path(inputs)
    descriptor = (inputs / 'script-vm-capsule.json').read_bytes()
    require(sha256(descriptor).hexdigest() == SCRIPT_AUTHORITY, 'foreign Script authority')
    roles = json.loads(descriptor)['roles']
    for name in ('initialize.jsonl', 'script-history.input.jsonl', 'script-fork.input.jsonl'):
        data = (inputs / name).read_bytes()
        require(roles['output/history/' + name] == {'bytes': len(data), 'sha256': sha256(data).hexdigest()},
                'changed pinned input: ' + name)
    for name, digest in FIXTURES.items():
        require(sha256((inputs / name).read_bytes()).hexdigest() == digest, 'changed research witness: ' + name)


@lru_cache(maxsize=4)
def _prepare(path):
    inputs = Path(path)
    _pinned(inputs)
    lines = (inputs / 'initialize.jsonl').read_text().splitlines()
    require(len(lines) == 1, 'initialization cardinality')
    init = json.loads(lines[0])
    frames = load_pinned_script_frames(inputs)
    originals = {}
    for frame in frames:
        name = frame['request']['id']
        if name.startswith('original-') and name[9:].isdigit():
            h = int(name[9:])
            require(h not in originals, 'duplicate original occurrence')
            originals[h] = frame
    require(set(originals) == set(range(1, 484)), 'incomplete pinned history')
    originals = [originals[h] for h in range(1, 484)]
    entries = reference.inventory(init, originals)
    return init, originals, entries


def prepare(inputs):
    # Never cache input validation across independent evidence reconsumptions.
    _pinned(inputs)
    return _prepare(str(Path(inputs).resolve()))


def alternate_h279(inputs, init, frames, *, unspendable=False):
    """The separately mined sibling, checked against the exact original body."""
    from utxo_provenance_reference import read_original

    name = 'seed-h279-unspendable.json' if unspendable else 'seed-h279-exact.json'
    sibling = json.loads((Path(inputs) / name).read_bytes())
    original = frames[278]
    old = read_original(bytes.fromhex(original['request']['sourceHex']))
    new = read_original(bytes.fromhex(sibling['request']['sourceHex']))
    require(old.parent_hash == new.parent_hash and old.block_hash != new.block_hash,
            'H279 sibling parent/tip association')
    require(sibling['receivedAt'] == original['receivedAt'] and
            sibling['request']['parentHistoryRoot'] == original['request']['parentHistoryRoot'],
            'H279 sibling original context')
    require(len(old.transactions) == len(new.transactions) == 1, 'H279 coinbase-only body')
    old_tx, new_tx = old.transactions[0], new.transactions[0]
    value, script = old_tx.outputs[0]
    expected = (value, b'\x6a' + script[1:]) if unspendable else (value + 1, script)
    require(old_tx.inputs == new_tx.inputs and len(old_tx.outputs) == len(new_tx.outputs) and
            old_tx.outputs[1:] == new_tx.outputs[1:] and new_tx.outputs[0] == expected,
            'H279 sibling changed unrelated coinbase effects')
    before = old.raw[slice(*old_tx.interval)]
    after = new.raw[slice(*new_tx.interval)]
    prior, replacement = (script, expected[1]) if unspendable else (
        value.to_bytes(8, 'little'), expected[0].to_bytes(8, 'little'))
    require(before.count(prior) == 1 and before.replace(prior, replacement, 1) == after,
            'H279 sibling changed unrelated transaction bytes')
    alternate = reference.inventory(init, frames[:278] + [sibling], exact_h279=not unspendable)
    return sibling, alternate


def _research_profile(init, frames, name, seed, reissuance=None):
    init = deepcopy(init)
    old_hash, old_id = init['profileSha256'], init['profileId']
    init['profileId'] = name
    if seed is None:
        init['consensus']['activations']['nu7'] = None
        init['consensus']['nu7'] = None
    else:
        init['consensus']['nu7']['initialNsmValueBalance'] = seed
        if reissuance is not None:
            init['consensus']['nu7']['nsmReissuanceHeight'] = reissuance
    identity = {'profileId': init['profileId'], 'consensus': init['consensus']}
    new_hash = sha256((json.dumps(identity, sort_keys=True, separators=(',', ':')) + '\n').encode()).hexdigest()
    init['profileSha256'] = new_hash

    def rebind(value):
        if isinstance(value, dict):
            return {k: rebind(v) for k, v in value.items()}
        if isinstance(value, list):
            return [rebind(v) for v in value]
        if value == old_hash:
            return new_hash
        if value == old_id:
            return init['profileId']
        return value
    return rebind(init), [rebind(frame) for frame in frames]


def research(init, frames, seed):
    """Explicit alternative configured deployment; not an authenticated public profile."""
    return _research_profile(init, frames, 'seed-research-' + str(seed), seed)


def no_schedule(init, frames):
    return _research_profile(init, frames, 'seed-research-no-schedule', None)


def forward(init, frames, checkpoints):
    """Build one serial original path; checkpoints maps height to checkpoint list."""
    del init
    commands = []
    for k in checkpoints.get(0, ()):  # Auditing does not change generation.
        commands.append({'op': 'seedAudit', 'checkpoint': k})
    for h, frame in enumerate(frames, 1):
        commands.append({'op': 'advance', 'generation': h - 1, 'blocks': [frame], 'observe': False})
        commands.extend({'op': 'seedAudit', 'checkpoint': k} for k in checkpoints.get(h, ()))
    return commands


def _run_forward(session, name, init, frames, entries, checkpoints):
    commands = forward(init, frames, checkpoints)
    rows = session(name, 'native', init, commands)
    require(len(rows) == len(commands) + 1 and rows[0]['status'] == 'initialized', name + ': initialization')
    height = 0
    for command, row in zip(commands, rows[1:], strict=True):
        if command['op'] == 'advance':
            height += 1
            require(row.get('status') == 'ok' and row.get('height') == height and
                    row.get('generation') == height and row.get('tip') == entries[height-1]['tip'],
                    f'{name}: H{height} not accepted')
        else:
            reference.compare(row, reference.expected(init, entries, height, command['checkpoint']))


def _restoration(session, init, frames, entries):
    commands = forward(init, frames[:479], {})
    # Failed activation does not change the active chain, but retires generation.
    bad = deepcopy(frames[479])
    require(bad['finalize']['receipts'], 'activation has no receipt to challenge')
    bad['finalize']['receipts'].pop()
    commands += [
        {'op': 'advance', 'generation': 479, 'blocks': [bad], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'advance', 'generation': 480, 'blocks': [frames[479]], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'detach', 'generation': 481, 'blocks': [], 'undo': [481], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'advance', 'generation': 482, 'blocks': [frames[479]], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'detach', 'generation': 483, 'blocks': [], 'undo': [483], 'observe': False},
        {'op': 'advance', 'generation': 484, 'blocks': [frames[479]], 'observe': False},
        {'op': 'advance', 'generation': 485, 'blocks': [frames[480]], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
    ]
    rows = session('seed-retained', 'native', init, commands)
    require(len(rows) == len(commands) + 1 and rows[0]['status'] == 'initialized', 'retained initialization')
    for h, row in enumerate(rows[1:480], 1):
        require(row.get('status') == 'ok' and row.get('height') == h and row.get('generation') == h,
                f'retained original H{h} failed')
    tail = rows[480:]
    require(tail[0].get('status') != 'ok' and tail[0].get('code') == 'receipt', 'activation refusal missing')
    for index, height, generation, replacements in (
            (1, 479, 480, ()), (3, 480, 481, ((480, 481),)),
            (5, 479, 482, ()), (7, 480, 483, ((480, 483),)),
            (11, 481, 486, ((480, 485), (481, 486)))):
        restored = deepcopy(entries[:height])
        for h, issued in replacements:
            restored[h - 1]['issued'] = issued
        reference.compare(tail[index], reference.expected(init, restored, height, 279, generation))
    for index in (2, 4, 6, 8, 9, 10):
        require(tail[index].get('status') == 'ok', 'healthy retained continuation failed')


def _fork(session, inputs, init, frames, entries):
    witnesses = load_pinned_script_frames(Path(inputs), 'script-fork.input.jsonl')
    valid, = [f for f in witnesses if f['request']['id'] == 'fork-valid-accepted']
    invalid, = [f for f in witnesses if f['request']['id'] == 'fork-bad-v5-vm']
    alternative = reference.inventory(init, frames[:477] + [valid])
    require(alternative[-1]['parent'] == entries[477]['parent'] and
            alternative[-1]['tip'] != entries[477]['tip'], 'alternative is not a same-height sibling')
    commands = forward(init, frames[:477], {})
    commands += [
        {'op': 'advance', 'generation': 477, 'blocks': [frames[477]], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'switch', 'generation': 478, 'blocks': [valid], 'undo': [478], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'switch', 'generation': 479, 'blocks': [invalid], 'undo': [479], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'switch', 'generation': 480, 'blocks': [frames[477]], 'undo': [479], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'advance', 'generation': 481, 'blocks': [frames[478]], 'observe': False},
        {'op': 'advance', 'generation': 482, 'blocks': [frames[479]], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
    ]
    rows = session('seed-fork', 'native', init, commands)
    require(len(rows) == len(commands) + 1 and rows[0]['status'] == 'initialized', 'fork initialization')
    for h, row in enumerate(rows[1:478], 1):
        require(row.get('status') == 'ok' and row.get('height') == h and row.get('generation') == h,
                f'fork original H{h} failed')
    tail = rows[478:]
    require(tail[0].get('status') == 'ok' and tail[2].get('status') == 'ok', 'valid sibling refused')
    reference.compare(tail[1], reference.expected(init, entries, 478, 279, 478))
    alternative[-1]['issued'] = 479
    reference.compare(tail[3], reference.expected(init, alternative, 478, 279, 479))
    require(tail[4].get('status') != 'ok' and tail[4].get('code') == 'script', 'invalid sibling not refused by Script')
    reference.compare(tail[5], reference.expected(init, alternative, 478, 279, 480))
    require(tail[6].get('status') == 'ok' and tail[8].get('status') == 'ok' and
            tail[9].get('status') == 'ok', 'original continuation failed after fork')
    restored = deepcopy(entries[:480])
    for h, issued in ((478, 481), (479, 482), (480, 483)):
        restored[h - 1]['issued'] = issued
    reference.compare(tail[7], reference.expected(init, restored, 478, 279, 481))
    reference.compare(tail[10], reference.expected(init, restored, 480, 279, 483))


def _pre_nu6_fork(session, inputs, init, frames, entries):
    sibling, alternate = alternate_h279(inputs, init, frames)
    burned, with_burn = alternate_h279(inputs, init, frames, unspendable=True)
    require(with_burn[-1]['claim'] == entries[278]['claim'] and with_burn[-1]['loss'] == 1,
            'unspendable output counted as an underclaim')
    bad = deepcopy(sibling)
    require(bad['finalize']['receipts'], 'H279 sibling missing receipts')
    bad['finalize']['receipts'].pop()
    commands = forward(init, frames[:278], {})
    commands += [
        {'op': 'advance', 'generation': 278, 'blocks': [frames[278]], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 278},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'switch', 'generation': 279, 'blocks': [sibling], 'undo': [279], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'switch', 'generation': 280, 'blocks': [bad], 'undo': [280], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'switch', 'generation': 281, 'blocks': [frames[278]], 'undo': [280], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'switch', 'generation': 282, 'blocks': [frames[279], frames[280]], 'undo': [], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 281},
        {'op': 'detach', 'generation': 284, 'blocks': [], 'undo': [284, 283], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'detach', 'generation': 285, 'blocks': [], 'undo': [282], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 278},
        {'op': 'advance', 'generation': 286, 'blocks': [burned], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
    ]
    rows = session('seed-pre-nu6-fork', 'native', init, commands)
    require(len(rows) == len(commands) + 1 and rows[0]['status'] == 'initialized', 'pre-NU6 fork initialization')
    for h, row in enumerate(rows[1:279], 1):
        require(row.get('status') == 'ok' and row.get('height') == h and row.get('generation') == h,
                f'pre-NU6 fork original H{h} failed')
    tail = rows[279:]
    require(tail[0].get('status') == 'ok', 'original H279 refused')
    reference.compare(tail[1], reference.expected(init, entries, 279, 278, 279))
    reference.compare(tail[2], reference.expected(init, entries, 279, 279, 279))
    require(tail[3].get('status') == 'ok', 'exact-claim H279 sibling refused')
    alternate[-1]['issued'] = 280
    reference.compare(tail[4], reference.expected(init, alternate, 279, 279, 280))
    require(tail[5].get('status') != 'ok' and tail[5].get('code') == 'receipt', 'bad replacement not refused')
    reference.compare(tail[6], reference.expected(init, alternate, 279, 279, 281))
    require(tail[7].get('status') == 'ok', 'original H279 restoration refused')
    restored = deepcopy(entries[:279])
    restored[-1]['issued'] = 282
    reference.compare(tail[8], reference.expected(init, restored, 279, 279, 282))
    require(all(tail[i].get('status') == 'ok' for i in (9, 11, 13, 15)), 'retained cut or OP_RETURN refused')
    plateau = restored + [dict(entries[h - 1], issued=h + 3) for h in (280, 281)]
    reference.compare(tail[10], reference.expected(init, plateau, 281, 281, 284))
    reference.compare(tail[12], reference.expected(init, restored, 279, 279, 285))
    reference.compare(tail[14], reference.expected(init, entries, 278, 278, 286))
    with_burn[-1]['issued'] = 287
    reference.compare(tail[16], reference.expected(init, with_burn, 279, 279, 287))


def _payout(inputs, name, original, parent=None):
    """Validate the mined body and ordered native contexts before research rebinding."""
    from utxo_provenance_reference import read_original

    sibling = json.loads((Path(inputs) / name).read_bytes())
    old = read_original(bytes.fromhex(original['request']['sourceHex']))
    new = read_original(bytes.fromhex(sibling['request']['sourceHex']))
    prior = old.parent_hash
    if parent is not None:
        history_job, = (r for r in parent['finalize']['receipts'] if r['job']['kind'] == 9)
        prior = history_job['job']['blockHash']
    require(new.parent_hash == prior and new.block_hash != old.block_hash and
            sibling['receivedAt'] == original['receivedAt'] and sibling['request'] == dict(
                original['request'], id=sibling['request']['id'], sourceHex=new.raw.hex()),
            name + ': changed request or parent')
    value, script = old.transactions[0].outputs[0]
    before = old.raw[old.header_stop:]
    amount = value.to_bytes(8, 'little')
    require(new.transactions[0].outputs[0] == (value + 17, script) and before.count(amount) == 1 and
            before.replace(amount, (value + 17).to_bytes(8, 'little'), 1) == new.raw[new.header_stop:],
            name + ': expected only the first coinbase payout to change')
    for old_row, row in zip(original['finalize']['receipts'], sibling['finalize']['receipts'], strict=True):
        job = dict(old_row['job'], blockHash=new.block_hash, rawSha256=new.raw_sha256, parentHash=prior)
        if parent is not None and job['history'] is not None:
            job['history'] = history_job['history']
        require(row['job'] == job and row['ok'] is True and row['code'] == 'ok',
                name + ': changed native receipt context or failed primitive')
    return sibling


def coincident(inputs, init, frames):
    activation = _payout(inputs, 'seed-h480-coincident.json', frames[479])
    child = _payout(inputs, 'seed-h481-coincident.json', frames[480], activation)
    profile, rebound = _research_profile(init, frames[:480] + [activation, child],
                                         'seed-research-coincident', 20001, 480)
    invalid = rebound.pop(479)
    entries = reference.inventory(profile, rebound)
    for h, fee in ((480, 0), (481, 1)):
        edge = entries[h - 1]
        require(_scheduled_for(profile, h) == 104166666 and edge['totalSubsidy'] == 104166683 and
                edge['claim'] == 104166683 + fee and edge['fees'] == edge['minerFees'] == fee and
                edge['deferred'] == edge['loss'] == 0, f'H{h}: wrong coincident accounting')
    return profile, rebound, invalid, entries


def _coincident(session, inputs, init, frames):
    profile, valid, invalid, entries = coincident(inputs, init, frames)
    commands = forward(profile, valid[:479], {})
    commands[-1]['observe'] = True
    commands.append(dict(op='seedAudit', checkpoint=279))
    for generation, block in enumerate((invalid, valid[479], valid[480], None, valid[479], valid[480]), 479):
        if block is None:
            commands.append(dict(op='detach', generation=generation, blocks=[], undo=[482, 481], observe=True))
        else:
            commands.append(dict(op='advance', generation=generation, blocks=[block], observe=True))
        commands.append(dict(op='seedAudit', checkpoint=279))
    rows = session('seed-coincident', 'native', profile, commands)
    require(len(rows) == len(commands) + 1 and rows[0]['status'] == 'initialized', 'coincident initialization')
    for h, row in enumerate(rows[1:480], 1):
        require((row['status'], row['height'], row['generation'], row['tip']) ==
                ('ok', h, h, entries[h - 1]['tip']), f'coincident prefix H{h} failed')
    snapshots = {}
    amounts = {479: (0, 20001, 0), 480: (19984, 19984, 20001), 481: (19967, 19967, 20001)}
    for index, height in enumerate((479, 479, 480, 481, 479, 480, 481)):
        generation = 479 + index
        transition, audit = rows[479 + 2 * index:481 + 2 * index]
        if index == 1:
            require(transition['status'] == 'refused' and transition['code'] == 'prepare',
                    'unreissued activation did not fail preparation')
        else:
            require(transition['status'] == 'ok', 'coincident transition refused')
        require((transition['height'], transition['generation'], transition['tip']) ==
                (height, generation, entries[height - 1]['tip']), 'coincident publication')
        if height >= 480:
            entries[height - 1]['issued'] = generation
        expected = reference.expected(profile, entries, height, 279, generation)
        reference.compare(audit, expected)
        require((audit['stored'], audit['logical'], audit['credit']) == amounts[height] and
                audit['exact'] and audit['lossTotal'] == 20001, 'coincident reserve, credit or checkpoint')
        state = transition['state']
        reference.boundary_ledger(state, audit)
        require(snapshots.setdefault(height, state) == state, 'failure, rollback or reapply changed full state')
    return dict(classification='actual-configured-research-history', checkpoint=279,
                activation=480, reissuance=480, additional=[17, 17], stored=[0, 19984, 19967],
                logical=[20001, 19984, 19967], credit=[0, 20001, 20001],
                tips=[e['tip'] for e in entries[478:]])


def _reissuance(session, inputs, init, frames):
    sibling = _payout(inputs, 'seed-h481-reissue.json', frames[480])
    profile, rebound = _research_profile(init, frames[:481] + [sibling], 'seed-research-reissuance', 20001, 481)
    prefix, invalid, sibling = rebound[:480], rebound[480], rebound[481]
    alternate = reference.inventory(profile, prefix + [sibling])
    require(alternate[-1]['totalSubsidy'] - _scheduled_for(profile, 481) == 17 and
            alternate[-1]['loss'] == 0, 'incorrect reissuance expectation')
    commands = forward(profile, prefix, {})
    commands += [
        {'op': 'advance', 'generation': 480, 'blocks': [invalid], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
        {'op': 'advance', 'generation': 481, 'blocks': [sibling], 'observe': False},
        {'op': 'seedAudit', 'checkpoint': 279},
    ]
    rows = session('seed-reissuance', 'native', profile, commands)
    require(len(rows) == len(commands) + 1 and rows[0]['status'] == 'initialized', 'reissuance initialization')
    for h, row in enumerate(rows[1:481], 1):
        require(row.get('status') == 'ok' and row.get('height') == h and row.get('generation') == h,
                f'reissuance original H{h} failed')
    tail = rows[481:]
    require(tail[0].get('status') != 'ok' and tail[0].get('code') == 'prepare',
            'unreissued H481 should be refused during preparation')
    reference.compare(tail[1], reference.expected(profile, alternate, 480, 279, 481))
    require(tail[2].get('status') == 'ok', 'reissuance H481 refused')
    alternate[-1]['issued'] = 482
    reference.compare(tail[3], reference.expected(profile, alternate, 481, 279, 482))


def _scheduled_for(init, height):
    from historical_nu7_evidence import _scheduled
    return _scheduled(init['consensus'], height)


def _refusals(init, entries):
    expected = reference.expected(init, entries, 281, 279)
    controls = {}
    for name, change in (
        ('remove-entry', lambda x: x['entries'].pop(100)),
        ('duplicate-entry', lambda x: x['entries'].insert(101, x['entries'][100])),
        ('reorder-entries', lambda x: x['entries'].__setitem__(slice(100, 102), list(reversed(x['entries'][100:102])))),
        ('claim-substitution', lambda x: x['entries'][100].__setitem__('claim', x['entries'][100]['claim'] + 1)),
        ('fee-substitution', lambda x: x['entries'][100].__setitem__('fees', 0)),
        ('miner-fee-substitution', lambda x: x['entries'][100].__setitem__('minerFees', 0)),
        ('deferred-substitution', lambda x: x['entries'][279].__setitem__('deferred', 0)),
        ('parent-substitution', lambda x: x['entries'][100].__setitem__('parent', x['entries'][99]['parent'])),
        ('source-substitution', lambda x: x['entries'][100].__setitem__('sourceHex', x['entries'][99]['sourceHex'])),
        ('issued-substitution', lambda x: x['entries'][100].__setitem__('issued', 1)),
        ('received-at-substitution', lambda x: x['entries'][100].__setitem__('receivedAt', 0)),
        ('wrong-profile', lambda x: x.__setitem__('profileSha256', '00' * 32)),
        ('wrong-seed', lambda x: x.__setitem__('seed', x['seed'] + 1)),
        ('foreign-same-height-tip', lambda x: x.__setitem__('checkpointTip', x['entries'][277]['tip'])),
        ('compensating-loss', lambda x: (x['entries'][100].__setitem__('loss', 0), x['entries'][109].__setitem__('loss', 20000))),
    ):
        candidate = deepcopy(expected)
        change(candidate)
        try:
            reference.compare(candidate, expected)
        except ValueError:
            controls[name] = 'independent-model-refusal'
        else:
            raise ValueError(name + ': changed occurrence accepted')
    reference.compare(deepcopy(expected), expected)
    return controls


def _pending(session, init, frames, entries):
    # Invalid audit requests must leave the *same* pending owner usable.
    # A fresh prepare after an accidental retirement is not enough.
    frame = frames[0]
    commands = [
        dict(op='prepare', generation=0, observe=False, blocks=[frame]),
        dict(op='seedAudit', checkpoint=0),
        dict(op='seedAudit', checkpoint=1),
        dict(op='seedAudit', checkpoint=-1),
        dict(op='seedAudit', checkpoint=0, seed=0),
        dict(op='resume', generation=0, observe=False, blocks=[], completion=dict(owner=0, response=frame)),
        dict(op='seedAudit', checkpoint=1),
    ]
    rows = session('seed-pending', 'native', init, commands)
    require(len(rows) == len(commands) + 1, 'wrong pending-audit reply count')
    prepared = rows[1]
    require(prepared['status'] == 'ok' and prepared['pending'] == 0 and prepared['jobs'], 'no live H1 preparation')
    reference.compare(rows[2], reference.expected(init, entries, 0, 0))
    refused = dict(error='invalid checkpoint', status='refused', progress=0, generation=0, **empty_report_evidence())
    require(same_rows(rows[3:6], (refused,) * 3), 'invalid audit not refused at observer')
    resumed = rows[6]
    require(resumed['status'] == 'ok' and resumed['pending'] is None, 'audit invalidated pending work')
    reference.compare(rows[7], reference.expected(init, entries, 1, 1))


def exercise(inputs, session):
    init, frames, entries = prepare(inputs)
    boundaries = {h: [min(h, 279)] for h in (0, 100, 101, 109, 110, 278, 279, 280, 281, 478, 480, 481, 482, 483)}
    boundaries[479] = [110, 279, 479]
    boundaries[480] = [279, 479, 480]
    _pending(session, init, frames, entries)
    boundary = _coincident(session, inputs, init, frames)
    _run_forward(session, 'seed-original', init, frames, entries, boundaries)
    sums = reference.genesis_sums(init['consensus'], 279)
    require(sums['atZero'] == 1250000000 and sums['literal'] == 178750000000 and
            sums['normalized'] == sums['positive'] == 177500000000 ==
            reference.expected(init, entries, 279, 279)['scheduled'], 'configured genesis issuance changed')
    absent_init, absent_frames = no_schedule(init, frames[:2])
    _run_forward(session, 'seed-no-schedule', absent_init, absent_frames, entries, {0: [0], 1: [0], 2: [2]})
    for seed, name in ((0, 'zero'), (20000, 'surplus'), (20002, 'shortfall')):
        other, other_frames = research(init, frames[:480], seed)
        _run_forward(session, 'seed-' + name, other, other_frames, entries, {110: [110], 279: [279], 479: [110, 279], 480: [279]})
    _restoration(session, init, frames, entries)
    _fork(session, inputs, init, frames, entries)
    _pre_nu6_fork(session, inputs, init, frames, entries)
    _reissuance(session, inputs, init, frames)
    refusals = _refusals(init, entries)
    return {
        'original-boundaries': {'classification': 'actual-checked-history', 'heights': sorted(boundaries)},
        'pending-noninterference': {'classification': 'actual-checked-history', 'height': 1},
        'no-seed-schedule': {'classification': 'actual-configured-research-history', 'heights': [0, 1, 2]},
        'seed-zero': {'classification': 'actual-configured-research-history', 'seed': 0},
        'seed-exact': {'classification': 'actual-checked-history', 'seed': 20001, 'checkpoint': 279},
        'seed-surplus': {'classification': 'actual-configured-research-history', 'seed': 20000, 'checkpointLoss': 20001},
        'seed-shortfall': {'classification': 'actual-configured-research-history', 'seed': 20002, 'checkpointLoss': 20001},
        'retained-restoration': {'classification': 'actual-checked-history', 'checkpoint': 279},
        'same-height-fork': {'classification': 'actual-checked-history', 'height': 478, 'checkpoint': 279},
        'pre-nu6-fork': {'classification': 'actual-checked-history', 'height': 279, 'lossTotals': [20001, 20000]},
        'unspendable-claim': {'classification': 'actual-checked-history', 'height': 279, 'loss': 1},
        'checkpoint-relocation': {'classification': 'actual-checked-history', 'cuts': [281, 279, 278]},
        'reissuance': {'classification': 'actual-configured-research-history', 'height': 481, 'additional': 17},
        'coincident-reissuance': boundary,
        'genesis-issuance': {'classification': 'independent-model', **sums},
        'occurrence-refusals': {'classification': 'independent-model', 'controls': refusals},
        'fee-model': {'classification': 'independent-original-byte-model', 'feeUnderclaims': [[101, 10000], [110, 10000]], 'laterUnderclaim': [279, 1]},
    }
