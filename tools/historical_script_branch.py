"""Check retained Script runs against a schedule derived *before* looking at actor replies."""
from branch_reference import normalized
from branch_sessions import RowOverlay
from concrete_blake_sessions import _snapshot_components
from cross_pool_mixed_evidence import _snapshot
from historical_capture import require
from report_transport import array, canonical_sha, fixture_copy
from historical_difficulty_vectors import decode_compact
from historical_v5_bytes import _strict_equal as equal, _strict_projection
from script_sigops_route import source_request
from script_vm_native import BRANCHES
from utxo_provenance_reference import read_original


CUT = {'fast': 102, 'nu5': 34, 'nu7': 423}
FULL = ('snapshot', 'modern', 'nsmRaw', 'saplingActive')


def deployment(profile, manifest):
    return dict(profileId=manifest['profileId'], profileSha256=manifest['profileSha256'],
                zebraCompatible=profile['network']['zebraCompatible'], consensus=profile['consensus'])


def _pairs(name, entries):
    if name == 'utxos':
        return [[[v['hash'], v['index']], v] for v in entries]
    if name == 'prefix':
        return [[v['height'], v] for v in entries]
    if name == 'sproutAnchors':
        return [[v['root'], v] for v in entries]
    if name.startswith(('orchard', 'ironwood')):
        return [[v['key'], v['value']] for v in entries]
    return [[v, v] for v in entries]


def snapshot(full, trace, height, profile, label, *, actor=False):
    """Check the worker pages against original bytes, not a restored checkpoint.

    Both probes serialize the same worker and modern snapshots. The retained
    actor additionally reports every map value (including dormant entries),
    the deployment, and individual work in the 113-header retained window.
    """
    require(isinstance(full, dict), label + ': missing full state')
    if actor:
        state = normalized(full)
        equal(state['profile'], profile, label + '.profile')
    else:
        require(set(full) == set(FULL), label + ': wrong full-state inventory')
    meta, pages = _snapshot(full['snapshot'], label, canonical_pages=True)
    modern = full['modern']
    _snapshot_components(meta, pages, modern, label)
    chain = trace.blocks[:height+1]
    for key, value in (('height', height), ('tip', chain[-1].block_hash), ('profileSha256', profile['profileSha256'])):
        equal(meta[key], value, label + '.' + key)
        equal(modern[key], value, label + '.modern.' + key)
    equal(meta['profileId'], profile['profileId'], label + '.profileId')
    equal(full['nsmRaw'], meta['storedNsmValueBalance'], label + '.stored reserve')
    activations = profile['consensus']['activations']
    def active(name):
        return activations.get(name) is not None and height >= activations[name]
    era = next((name for name, _ in reversed(BRANCHES) if active(name)), 'sprout')
    equal(meta['era'], era, label + '.era')
    equal(full['saplingActive'], active('sapling'), label + '.saplingActive')
    for pool, upgrade in (('orchard', 'nu5'), ('ironwood', 'nu6_3')):
        equal(modern['pools'][pool]['active'], active(upgrade), label + '.' + pool + '.active')
    equal(meta['transparentValueBalance'], sum(trace.deltas[:height+1]), label + '.transparent balance')
    headers = [dict(hash=b.block_hash, time=int.from_bytes(b.raw[100:104], 'little'),
                    nBits=int.from_bytes(b.raw[104:108], 'little')) for b in chain]
    work = [(1 << 256) // (decode_compact(h['nBits']) + 1) for h in headers]
    equal(meta['chainWork'], str(sum(work)), label + '.chainWork')
    equal(pages['headers'], headers[-113:], label + '.headers')
    prefix = [dict(height=h, blockHash=b.block_hash, rawSha256=b.raw_sha256) for h, b in enumerate(chain)]
    equal(pages['prefix'], prefix, label + '.prefix')
    coins = [coin.record() for coin in trace.boundary(height)]
    equal(sorted(pages['utxos'], key=lambda x: (x['hash'], x['index'])), coins, label + '.utxos')
    if not actor:
        return
    equal(state['headerWork'], work[-113:], label + '.headerWork')
    # Active modern components were cross-checked above. Dormant ones are
    # absent from the worker stream but still present in the modern stream.
    for name in modern['counts']:
        pages[name] = [v for page in modern['pages'] if page['component'] == name for v in page['entries']]
    for name, actual in full['maps'].items():
        # The protocol serializes both views in map iteration order. Compare
        # values as well as keys; normalized() already refused duplicate keys.
        equal(actual, _pairs(name, pages[name]), label + '.maps.' + name)
    return state


def advance(frames, observed):
    return [dict(op='advance', generation=i, blocks=[frame], observe=i+1 in observed)
            for i, frame in enumerate(frames)]


def commands(name, frames, siblings=()):
    h = CUT[name]
    plan = advance(frames[:h], {h-1, h})
    if name == 'fast':
        invalid, valid = siblings
        for i, frame in enumerate((valid, invalid, frames[h-1])):
            # The refusal retires a generation without issuing a new edge.
            plan.append(dict(op='switch', generation=h+i, blocks=[frame], undo=[h+min(i, 1)], observe=True))
    else:
        plan += [dict(op='detach', generation=h, blocks=[], undo=[h], observe=True),
                 dict(op='advance', generation=h+1, blocks=[frames[h-1]], observe=True)]
    return plan


def _attempt(report, frame, trace, height, profile, identity, refusal, label):
    status, reason = ('refused', refusal) if refusal else ('checked', 'ok')
    label += '.attempts[0]'
    receipts = frame['finalize']['receipts']
    require(isinstance(report, dict), label + ': expected a checked or refused attempt')
    mode = dict(hash='native', script='native', action='native', localSapling=False,
                localSprout=False, joinSplitSignatures=None)
    remainder = _strict_projection(report, dict(**identity, kind='attempt', status=status, reason=reason,
        mode=mode, generation=identity['owner'][0], height=height, parent=trace.blocks[height-1].block_hash,
        profile=profile['profileId'], profileSha256=profile['profileSha256'], receivedAt=frame['receivedAt'],
        sourceHex=frame['request']['sourceHex'],
        localAuthorization=None if refusal else dict(sapling=None, action=None)), label)
    require(remainder.keys() == {'supplied', 'normalized'}, label + ': wrong attempt fields')
    supplied, normalized = remainder['supplied'], remainder['normalized']
    require(array(supplied) and len(supplied) == len(receipts), label + ': wrong supplied receipt count')
    if refusal:
        equal(normalized, None, label + '.normalized')
        checked = ()
    else:
        require(array(normalized) and len(normalized) == len(receipts), label + ': wrong normalized receipt count')
        checked = iter(normalized)
    for index, (wire, actual) in enumerate(zip(receipts, supplied, strict=True)):
        # These native-only annotations are checked on decode but are not
        # fields of a Receipt. Empty optional recovery arrays are omitted.
        omitted = wire.keys() & {'actionAuthorization', 'saplingFailure'}
        omitted.update(k for k in ('saplingRecovery', 'ironwoodRecovery') if k in wire and not wire[k])
        receipt = {k: v for k, v in wire.items() if k not in omitted} if omitted else wire
        equal(actual, receipt, f'{label}.supplied[{index}]')
        if refusal:
            continue
        actual = next(checked)
        path = f'{label}.normalized[{index}]'
        if receipt['job']['kind'] == 1:
            require(isinstance(actual, dict), path + ': expected a normalized receipt')
            script = actual.get('scriptExecution')
            require(isinstance(script, dict) and script.keys() == {'job', 'version', 'branch', 'inputs'}
                    and array(script['inputs']), path + ': missing Script execution')
            equal(script['job'], receipt['job'], path + '.scriptExecution.job')
            actual = {k: v for k, v in actual.items() if k != 'scriptExecution'}
        equal(actual, receipt, path)


def _envelope(row, expected, trace, profile, operation, attempted, refusal, label):
    # These schedules make one request per retired generation, including
    # one decided rewind; genesis has no request and never publishes.
    generation, height = expected['generation'], expected['height']
    selected = dict(invocation=generation, generation=generation, height=height,
                    tip=expected['tip'], head=expected['head'])
    committed = bool(generation and not refusal)
    diagnostic = row.get('diagnostics')
    count = int(attempted is not None) + int(bool(generation))
    require(isinstance(diagnostic, dict) and diagnostic.keys() == {
        'retained', 'dropped', 'retainedBytes', 'spoolBytes'}, label + ': wrong diagnostics fields')
    size = diagnostic['spoolBytes']
    require(type(size) is int and (size > 0 if count else size == 0), label + ': wrong attempt spool size')
    projected = _strict_projection(row, dict(stage=None, publication=selected if committed else None,
        diagnostics=dict(retained=count, dropped=0, retainedBytes=size, spoolBytes=size)), label)
    attempts = projected.pop('attempts', None)
    require(array(attempts) and len(attempts) == count, label + ': wrong attempt evidence count')
    if generation:
        identity = dict(invocation=generation, owner=[generation-1], operation=operation)
        entries = iter(attempts)
        if attempted is not None:
            # A refused advance enters a child of the incumbent. A refused
            # one-block switch enters a sibling of the incumbent.
            attempt_height = height + int(bool(refusal) and operation == 'advance')
            _attempt(next(entries), attempted, trace, attempt_height, profile, identity, refusal, label)
        equal(next(entries), dict(**identity, kind='decision', status=expected['status'],
             progress=expected['progress'], committed=committed, reason=expected['code'], selected=selected,
             pending=None, captured=None), label + '.decision')
    return projected


def observation(row, trace, height, profile, generation, head, frame, *, observe=True, refusal=None,
                operation='advance', attempted=None):
    label = f'branch generation {generation}'
    occurrence = None
    if observe and head is not None:
        occurrence = dict(issued=head, sourceHex=frame['request']['sourceHex'], receivedAt=frame['receivedAt'])
    expected = dict(status='refused' if refusal else ('initialized' if generation == 0 else 'ok'),
                    code=refusal or 'ok', generation=generation, height=height,
                    tip=trace.blocks[height].block_hash,
                    progress=int(bool(generation) and not refusal and operation != 'detach'),
                    head=head, pending=None, jobs=None, captured=None, issued=[], occurrence=occurrence)
    if attempted is None and operation != 'detach':
        attempted = frame
    projected = _envelope(row, expected, trace, profile, operation, attempted, refusal, label)
    require('state' in projected, label + ': missing state field')
    state = projected.pop('state')
    equal(projected, expected, label)
    if observe:
        return snapshot(state, trace, height, profile, label, actor=True)
    equal(state, None, label + '.unexpected state')


def forward(rows, frames, trace, profile, observed):
    require(len(rows) == len(frames)+1, 'retained prefix length')
    states = {0: observation(rows[0], trace, 0, profile, 0, None, None)}
    for h, (frame, row) in enumerate(zip(frames, rows[1:], strict=True), 1):
        state = observation(row, trace, h, profile, h, h, frame, observe=h in observed)
        if h in observed:
            states[h] = state
    return states


def check(requests, rows, name, frames, trace, profile, received, siblings=(), alternative=None):
    h = CUT[name]
    plan = commands(name, frames, siblings)
    require(len(requests) == len(plan), 'retained command count')
    for index, (request, expected) in enumerate(zip(requests, plan)):
        equal(request, expected, f'retained commands[{index}]')
    require(len(rows) == len(plan)+1, 'retained reply count')
    for n, frame in enumerate(frames[:h], 1):
        equal(frame['request'], source_request(f'original-{n}', n, trace.blocks[n].raw), 'original occurrence')
        equal(frame['receivedAt'], received, 'original time')
    baseline = forward(rows[:h+1], frames[:h], trace, profile, {h-1, h})
    if name == 'fast':
        bad, good = siblings
        for i, (role, frame) in enumerate(zip(('invalid', 'valid'), siblings, strict=True)):
            block = read_original(bytes.fromhex(frame['request']['sourceHex']))
            equal(frame['request'], source_request('sibling-'+role, h+i, block.raw), 'sibling occurrence')
            equal(frame['receivedAt'], received, 'sibling time')
            equal(block.parent_hash, trace.blocks[h-1].block_hash, 'sibling parent')
            receipts = frame['finalize']['receipts']
            for j, receipt in enumerate(receipts):
                job = receipt['job']
                equal([job[k] for k in ('height','blockHash','rawSha256','parentHash','profileSha256')],
                      [h, block.block_hash, block.raw_sha256, block.parent_hash, profile['profileSha256']], 'sibling job')
                failed = i == 0 and j+1 == len(receipts)
                equal([receipt['ok'], receipt['code']], [not failed, 'script' if failed else 'ok'], 'sibling verdict')
        job = bad['finalize']['receipts'][-1]['job']
        equal([job['kind'], job['txIndex']], [1, 2], 'native failure occurrence')
        equal(good['request']['sourceHex'], alternative.blocks[h].raw.hex(), 'alternate block')
        installed = observation(rows[h+1], alternative, h, profile, h+1, h+1, good, operation='switch')
        refused = observation(rows[h+2], alternative, h, profile, h+2, h+1, good,
                              operation='switch', refusal='finish', attempted=bad)
        equal(refused, installed, 'failed switch changed installed state')
    else:
        detached = observation(rows[h+1], trace, h-1, profile, h+1, h-1, frames[h-2], operation='detach')
        equal(detached, baseline[h-1], 'detach changed parent')
    restored = observation(rows[-1], trace, h, profile, len(plan), len(plan), frames[h-1],
                           operation=plan[-1]['op'])
    equal(restored, baseline[h], 'original boundary not restored')


def controls(requests, rows, verify):
    """Rebind the changed streams independently of the outer archive seal."""
    def change_value(row):
        point, value = row['state']['maps']['utxos'][0]
        value['value'] += 1
        # Change the duplicate representation too. Only the original-byte
        # inventory, not equality of the two supplied views, can justify it.
        for page in row['state']['snapshot']:
            if page.get('component') == 'utxos':
                for coin in page['entries']:
                    if [coin['hash'], coin['index']] == point:
                        coin['value'] = value['value']
                        return
        raise ValueError('control lacks a UTXO page')

    cases = (
        ('failed-switch-dropped-utxo', -2, lambda r: r['state']['maps']['utxos'].pop(), '.maps.utxos'),
        ('failed-switch-state-null', -2, lambda r: r.update(state=None), 'missing full state'),
        ('restored-empty-utxos', -1, lambda r: r['state']['maps']['utxos'].clear(), '.maps.utxos'),
        ('wrong-original-prefix-tip', 1, lambda r: r.update(tip='00'*32), '.tip'),
        ('restored-height-wrong', -1, lambda r: r.update(height=0), '.height'),
        ('restored-state-null', -1, lambda r: r.update(state=None), 'missing full state'),
        ('restored-pending-set', -1, lambda r: r.update(pending=1), '.pending'),
        ('same-count-wrong-value', -1, change_value, '.value: JSON value differs'),
        ('foreign-generation', -1, lambda c: c.update(generation=c['generation']-1), '.generation'),
        ('wrong-undo', -1, lambda c: c.update(undo=[c['generation']]), '.undo'),
        ('wrong-source', -1, lambda c: c['blocks'][0]['request'].update(
            sourceHex=requests[-3]['blocks'][0]['request']['sourceHex']), '.sourceHex'),
        ('failed-switch-accounting', -2, lambda r: r['state']['snapshot'][0]['state'].update(deferredValueBalance=9),
         'failed switch changed installed state'),
        ('restored-frontier', -1, lambda r: r['state']['snapshot'][0]['state'].update(sproutFrontier='deadbeef'),
         'original boundary not restored'),
    )
    rejected = {}
    for name, index, mutate, reason in cases:
        input_control = name in ('foreign-generation', 'wrong-undo', 'wrong-source')
        stream = requests if input_control else rows
        original = stream[index]
        changed = fixture_copy(original)
        mutate(changed)
        rebound = canonical_sha(changed)
        require(rebound != canonical_sha(original), name + ': unchanged control')
        substitute = RowOverlay(stream, index, changed)
        commands, replies = (substitute, rows) if input_control else (requests, substitute)
        try:
            verify(commands, replies)
        except ValueError as exc:
            require(reason in str(exc), f'{name}: wrong refusal: {exc}')
            rejected[name] = dict(rowSha256=rebound, reason=str(exc))
        else:
            raise ValueError('branch reader accepted ' + name)
    return rejected
