"""Check retained Script runs against a schedule derived *before* looking at actor replies."""
from branch_reference import normalized
from concrete_blake_sessions import _snapshot_components
from cross_pool_mixed_evidence import _snapshot
from historical_capture import require
from report_transport import canonical_sha, fixture_copy
from historical_difficulty_vectors import decode_compact
from historical_v5_bytes import _strict_equal as equal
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


def observation(row, trace, height, profile, generation, head, frame, *, observe=True, refusal=None, detached=False):
    label = f'branch generation {generation}'
    state = row['state']
    occurrence = None
    if observe and head is not None:
        occurrence = dict(issued=head, sourceHex=frame['request']['sourceHex'], receivedAt=frame['receivedAt'])
    expected = dict(status='refused' if refusal else ('initialized' if generation == 0 else 'ok'),
                    code=refusal or 'ok', generation=generation, height=height,
                    tip=trace.blocks[height].block_hash, progress=int(bool(generation) and not refusal and not detached),
                    head=head, pending=None, jobs=None, captured=None, issued=[], occurrence=occurrence)
    equal({k: v for k, v in row.items() if k != 'state'}, expected, label)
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
    equal(requests, plan, 'retained commands')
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
        installed = observation(rows[h+1], alternative, h, profile, h+1, h+1, good)
        refused = observation(rows[h+2], alternative, h, profile, h+2, h+1, good, refusal='finish')
        equal(refused, installed, 'failed switch changed installed state')
    else:
        detached = observation(rows[h+1], trace, h-1, profile, h+1, h-1, frames[h-2], detached=True)
        equal(detached, baseline[h-1], 'detach changed parent')
    restored = observation(rows[-1], trace, h, profile, len(plan), len(plan), frames[h-1])
    equal(restored, baseline[h], 'original boundary not restored')


def controls(requests, rows, verify):
    """Rebind the changed streams independently of the outer archive seal."""
    class Replacement:
        def __init__(self, source, index, changed):
            self.source, self.index, self.changed = source, index % len(source), changed

        def __len__(self):
            return len(self.source)

        def __getitem__(self, key):
            if isinstance(key, slice):
                lo, hi, step = key.indices(len(self))
                selected = self.source[key]
                if self.index not in range(lo, hi, step):
                    return selected
                return Replacement(selected, (self.index - lo) // step, self.changed)
            return self.changed if range(len(self))[key] == self.index else self.source[key]

        def __iter__(self):
            for i, row in enumerate(self.source):
                yield self.changed if i == self.index else row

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
        substitute = Replacement(stream, index, changed)
        commands, replies = (substitute, rows) if input_control else (requests, substitute)
        try:
            verify(commands, replies)
        except ValueError as exc:
            require(reason in str(exc), f'{name}: wrong refusal: {exc}')
            rejected[name] = dict(rowSha256=rebound, reason=str(exc))
        else:
            raise ValueError('branch reader accepted ' + name)
    return rejected
