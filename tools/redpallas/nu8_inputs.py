#!/usr/bin/env python3
"""Issue or independently read back source-bound NU8 RedPallas block products."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))

from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource
import nu8_acceptance_projection as projection
import nu8_generated_blocks as mining
import nu8_generated_mixed as mixed
import nu8_generated_shielded as notes
import nu8_header_provider as headers
import nu8_suffix as suffix
from nu8_suffix_cases import _created, _entry, _v7_input
import typed_coin_cases as coin
import typed_coin_reference as coins
import v7_authorization_cases as cases
import v7_authorization_reference as authorization
import v7_digest_reference as signing
import v7_legacy_cases as push
import v7_legacy_reference as legacy
import v7_pq_reference as pq
import v7_reference as wire
import v7_state_tree_reference as trees
import v7_transparent_cases as transparent

from nu8_inputs_native import Native, compare_native, read_native

REVISION = 'nu8-redpallas-inputs-v1'
BRANCH, HEIGHT, MAX = legacy.EPOCH, 603, 1_250_000_000
ORCHARD_SEED = sha256(b'NU8 RedPallas public historical Orchard fixture').hexdigest()
ORCHARD_CHANGE = 6181
POOL_TYPES = {'orchard': 3, 'ironwood': 4}
SOURCE = {
    'MixedFixtures/h603.raw': '79bc43f3cffdf8f39abe7361bab7c51c5665cd79511cbaefb2c679bbac647098',
    'MixedFixtures/h604-continuation.raw': '5d1710e9436adb9e15cb186e5ac4c664774fae2c18ad4e8528dbd296e7581554',
    'Campaign/cold-02-h602.json': '037e4c5be0cae5a3ef02df1acb590e23afc96be5dc1126a2dea965a36c21c9b2',
    **{f'MixedFixtures/{name}.raw': notes.BLOCKS[name] for name in mixed.PREFIX},
}
FAILURES = {'action-invalid': ('actionSignature', 1), 'action-repeated': ('actionSignature', 1),
            'binding-invalid': ('binding', None), 'proof-invalid': ('aggregateProof', None)}
FIRST = ('mixed', *FAILURES, 'replacement')
CHILDREN = {'successor': 'mixed', 'replacement-successor': 'replacement'}
POOLS = ('sapling', 'orchard', 'ironwood')


def digest(raw):
    return sha256(raw).hexdigest()


def exact(actual, expected, message):
    if actual != expected:
        raise ValueError(message)


def expect(condition, message):
    if not condition:
        raise ValueError(message)


def load(path):
    return json.loads(path.read_bytes())


def save(path, data):
    with path.open('x') as out:
        out.write(json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n')


def tip(raw):
    return mining_key(raw)[::-1].hex()


def mining_key(raw):
    return sha256(sha256(raw[:1487]).digest()).digest()


TREE = 'ShieldedFixtures/h602-ironwood.json'
# Canonical JSON with only blocks[].file removed. Those three issuer-local
# paths have no role in the tree replay, which uses the original block hashes.
PORTABLE_TREE = '8be99baec0b6f5b57d7127436004a711e22753b6f6d7d605b74678616de82f3f'


def project_tree(inputs):
    tree = json.loads(notes._pinned(inputs / TREE, notes.PARENT_TREE))
    for block in tree['blocks']:
        del block['file']
    data = (json.dumps(tree, sort_keys=True, separators=(',', ':')) + '\n').encode()
    exact(digest(data), PORTABLE_TREE, 'unexpected parent tree projection')
    return data


def portable_cut(inputs):
    """Select the same pinned prefix and H602 maps without requiring private path metadata."""
    paths = ['Prefix-complete/' + n for n in ('initialize.jsonl', 'advance.jsonl', 'h599.json')]
    files = {path: notes.PREFIX_PINS[path] for path in paths}
    files.update({f'MixedFixtures/{name}.raw': pin for name, pin in notes.BLOCKS.items()})
    for path, pin in files.items():
        notes._pinned(inputs / path, pin)
    notes._pinned(inputs / TREE, PORTABLE_TREE)
    # The original manifest identifies the full issuer input, not its projection.
    files[TREE] = notes.PARENT_TREE
    boot = load(inputs / paths[0])
    parent = tip(bytes.fromhex(boot['consensus']['genesis']['rawHex']))
    with (inputs / paths[1]).open('rb') as lines:
        for i, line in enumerate(lines):
            row = json.loads(line)
            block, = row['blocks']
            raw = bytes.fromhex(block['request']['sourceHex'])
            exact((row['op'], row['generation'], raw[4:36][::-1].hex()), ('advance', i, parent), 'prefix link')
            parent = tip(raw)
    exact((i + 1, parent), (599, (inputs / 'MixedFixtures/h600.raw').read_bytes()[4:36][::-1].hex()),
          'prefix to modern parent')
    start = load(inputs / paths[2])['state']
    exact(start['snapshot'][0]['state']['tip'], parent, 'prefix state')
    end = load(inputs / 'Campaign/cold-02-h602.json')['observed']['historical']
    spent = {p: {notes._reverse(n) for n, _ in end['maps'][p + 'Nullifiers']} for p in POOLS}
    anchors = {p: {notes._reverse(a) for a, _ in start['maps'][p + 'Anchors']} for p in POOLS}
    cut = dict(profile=boot['profileSha256'], revision=wire.SOURCE, activation='600', maxSubsidy=str(MAX),
               parentId=notes._reverse(notes.PARENT), parent='602', height='603')
    return spent, anchors, projection._history(inputs, 'h602')['root'], cut, files


def parent_sources(inputs, corpus=None, *, portable=False):
    for path, pin in SOURCE.items():
        notes._pinned(inputs / path, pin)
    if portable:
        spent, anchors, history, cut, files = portable_cut(inputs)
    else:
        _, spent, anchors, _, _, history, cut, economics, files = notes._source(inputs, corpus)
    files |= SOURCE
    original, donors, reserve = mixed._source(inputs)
    original['h604'] = (inputs / 'MixedFixtures/h604-continuation.raw').read_bytes()
    h602 = load(inputs / 'Campaign/cold-02-h602.json')['observed']['historical']['snapshot'][0]['state']
    exact((h602['tip'], h602['profileSha256'], h602['nsmValueBalance'], h602['history']['root']),
          (tip(original['h602']), cut['profile'], reserve, history), 'foreign parent snapshot')
    if not portable:
        exact(economics[-1]['reserve'], reserve, 'wrong parent reserve')
    state = load(inputs / 'Prefix-complete/h599.json')['state']['snapshot'][0]['state']
    epoch = HistoryEpoch(3, BRANCH)
    frontier, pools = HistoryFrontier(epoch), projection._pool_trees(state)
    for height, name in enumerate(mixed.PREFIX, 600):
        raw = original[name]
        frontier, pools = append_history(frontier, pools, raw, height, None,
            lambda pool, before, leaves: projection._tree(inputs, name, raw, before, leaves, pool=pool))
    cache = frontier.cache()
    exact(({k: cache[k] for k in h602['history']}, pools),
          (h602['history'], projection._pool_trees(h602)), 'wrong retained history or trees')
    for pool in POOLS:
        anchors[pool].add(pools[pool]['root'])
    return original, donors[0], reserve, spent, anchors, frontier, pools, cut, files


def append_history(frontier, pools, raw, height, parsed, tree):
    effects, counts = projection._note_effects(parsed if parsed is not None else projection._parsed(raw))
    child = {p: tree(p, pools[p], effects[p]['leaves']) for p in POOLS}
    source = HistorySource(mining_key(raw), raw[100:108], tuple(counts), (0, 0))
    roots = tuple(bytes.fromhex(child[p]['root']) for p in POOLS)
    return frontier.append(source.leaf(height, roots, frontier.epoch)), child


def request(group, cut, parent):
    q = cases._base()
    q['context'] = dict(cut)
    q['funding']['cut'] = dict(cut)
    q['entries'] = [_entry(parent)] if parent else []
    q['transactions'] = [{'source': coin._source(raw), 'ordinal': str(i), 'selection': None}
                         for i, raw in enumerate(group)]
    return q


def tagged(parts, field):
    return [(str(typ), '0', str(parts[pool][field])) for pool, typ in POOL_TYPES.items()
            if field != 'balance' or parts[pool][field]]


def payment(parts, spent, payouts, unlocks):
    prev = [(_v7_input(c), int(c['value'])) for c in spent]
    return suffix.v7_transaction(BRANCH, legacy_inputs=prev[:1], pq_inputs=prev[1:],
        legacy_outputs=[transparent.legacy(value, b'\x51') for value in payouts], unlocks=unlocks,
        fee=17, effects=tagged(parts, 'effect'), auths=tagged(parts, 'auth'), deltas=tagged(parts, 'balance'))


def spend_donor(parent, key):
    public = legacy.public_key(REVISION)
    lock = b'\x76\xa9\x14' + legacy.digest('hash160', public) + b'\x88\xac'
    body = push.push(key) + b'\xba'
    pq_value = 131_071
    raw = suffix.v7_transaction(BRANCH, legacy_inputs=[(_v7_input(parent), int(parent['value']))],
        legacy_outputs=[transparent.legacy(int(parent['value']) - pq_value - 11, lock)],
        pq_outputs=[pq_value.to_bytes(8, 'little') + b'\x00\x01' + pq.commitment(body)], unlocks=[b''], fee=11)
    return raw, [_created(raw, BRANCH, HEIGHT, 1, i) for i in (0, 1)], public, body


def coinbase(height, economy):
    return suffix.old_coinbase(6, BRANCH, height, [transparent.legacy(economy['subsidy'] + economy['minerFees'], b'\x51')])


def sign_pools(native, parts, plan):
    signed = {p['pool']: native.fixture(p['pool'], [c['args']['message'] for c in p['calls']
              if c['args']['kind'] == 'signature']) for p in plan}
    for pool in parts:
        exact(signed[pool]['effect'], parts[pool]['effect'], f'{pool} fixture effects moved while signing')
        exact(signed[pool]['balance'], parts[pool]['balance'], f'{pool} fixture balance moved while signing')
    return signed


def shielded_only(native, cut, reserve, parts):
    # No transparent component, not even a component with empty input lists.
    fee = sum(p['balance'] for p in parts.values())
    cb = coinbase(HEIGHT, suffix.configured_economics(HEIGHT, MAX, reserve, [fee], []))

    def encode(bundles):
        raw = transparent.envelope(extra_effects=tagged(bundles, 'effect'), extra_auths=tagged(bundles, 'auth'),
            extra_deltas=[*tagged(bundles, 'balance'), ('5', '0', str(-fee))])
        return raw[:8] + BRANCH.to_bytes(4, 'little') + raw[12:]

    q = request([cb, encode(parts)], cut, None)
    return [cb, encode(sign_pools(native, parts, authorization.inventory(q, 1)))]


def signed_payment(native, cut, parent, cb, donor, parts, spent, public, body, payouts):
    draft = payment(parts, spent, payouts, [b'', push.push(b'') + push.push(body)])
    q = request([cb, donor, draft], cut, parent)
    signed = sign_pools(native, parts, authorization.inventory(q, 2))
    digests = signing.expected(coins._digest_request(q, q['transactions'][2], 'all', spent))
    messages = {(s['kind'], s['index']): bytes.fromhex(s['digest']) for s in digests['signatures']}
    sig = legacy.sign(messages['legacy', 0], label=REVISION)
    key, pqsig = native.sign_pq(messages['pq', 0])
    exact(body, push.push(key) + b'\xba', 'wrong PQ fixture public key')
    unlocks = [push.push(sig) + push.push(public), push.push(pqsig) + push.push(body)]
    return payment(signed, spent, payouts, unlocks)


def altered(raw, plans, alternate, which, cut, parent, group):
    q = request(group, cut, parent)
    orchard = cases._read_pool(q, 2, 3)
    role, index = FAILURES[which]
    if role == 'aggregateProof':
        field = orchard['proof']
        data = bytes.fromhex(field[2]); replacement = data[:-1] + bytes([data[-1] ^ 1])
    else:
        field = (orchard['binding'] if index is None else orchard['signatures'][index])['signature']
        donor, donor_index = (plans, 0) if which == 'action-repeated' else (alternate, index)
        args = next(c['args'] for c in donor[0]['calls'] if (c['role'], c['index']) == (role, donor_index))
        replacement = bytes.fromhex(args['signature'])
    start, stop = map(int, field[:2])
    expect(raw[start:stop] != replacement, 'no-op mutation')
    cases._replace(q, 2, field, replacement)
    mutant = bytes.fromhex(q['transactions'][2]['source']['bytes'])
    original_calls = deepcopy(plans)
    item = next(c for c in original_calls[0]['calls'] if (c['role'], c['index']) == (role, index))
    if role == 'aggregateProof':
        original_calls[0]['bundle']['proof'] = item['args']['proof'] = replacement.hex()
    else:
        site = original_calls[0]['bundle']['binding'] if index is None else original_calls[0]['bundle']['actions'][index]['auth']
        site['signature'] = item['args']['signature'] = replacement.hex()
    exact(authorization.inventory(q, 2), original_calls, f'{which} changed a different original obligation')
    return mutant


def templates(native, bound):
    original, parent, reserve, _, _, _, _, cut, _ = bound
    h603 = suffix.configured_economics(HEIGHT, MAX, reserve, [11, 17], [])
    cb = coinbase(HEIGHT, h603)
    parts = {p: native.fixture(p, []) for p in POOL_TYPES}
    key, _ = native.sign_pq(b'')
    donor, spent, public, body = spend_donor(parent, key)
    total = sum(int(c['value']) for c in spent) + sum(p['balance'] for p in parts.values()) - 17
    first = signed_payment(native, cut, parent, cb, donor, parts, spent, public, body, [total])
    second = signed_payment(native, cut, parent, cb, donor, parts, spent, public, body, [total - 713, 713])
    groups = {'mixed': [cb, donor, first], 'replacement': [cb, donor, second]}
    first_plan, second_plan = [authorization.inventory(request(groups[n], cut, parent), 2)
                               for n in ('mixed', 'replacement')]
    messages = [c['args']['message'] for plans in (first_plan, second_plan) for p in plans for c in p['calls']
                if c['args']['kind'] == 'signature']
    exact(len(set(messages)), 12, 'expected twelve distinct fresh shielded messages')
    for name in FAILURES:
        groups[name] = [cb, donor, altered(first, first_plan, second_plan, name, cut, parent, groups['mixed'])]
    groups['shielded-only'] = shielded_only(native, cut, reserve, parts)
    header = original['h603'][:1487]
    return groups, header, h603


def checked_header(raw):
    header = raw[:1487]
    bits = int.from_bytes(header[104:108], 'little')
    shift = 8 * ((bits >> 24) - 3)
    target = (bits & 0x7fffff) << shift if shift >= 0 else (bits & 0x7fffff) >> -shift
    expect(headers.verify(header, 200, 9) and int.from_bytes(mining_key(raw), 'little') <= target,
           'invalid mined Equihash header or insufficient work')


def mine(name, template, output, miner, threads):
    argv = [str(miner), template[:140].hex(), str(threads)]
    proc = subprocess.run(argv, capture_output=True, text=True, check=True, timeout=1800)
    raw = bytes.fromhex(proc.stdout.strip()) + template[1487:]
    exact((len(raw), raw[:108]), (len(template), template[:108]), 'miner changed candidate source')
    checked_header(raw)
    save(output / f'{name}.mining.json', {'command': ['miner', *argv[1:]], 'exit': proc.returncode,
         'stdout': proc.stdout, 'stderr': proc.stderr, 'sha256': digest(raw)})
    (output / f'{name}.raw').write_bytes(raw)
    print(name, digest(raw), flush=True)
    return raw


def issue(args, output, native, bound):
    _, _, _, _, _, frontier, pools, cut, _ = bound
    groups, header, h603 = templates(native, bound)
    h604 = suffix.configured_economics(HEIGHT + 1, MAX, h603['reserve'], [], [])
    child_header = bound[0]['h604'][:1487]

    def first(name):
        template, _ = suffix.block_candidate(header, groups[name], frontier.cache()['root'], BRANCH, cut)
        return name, mine(name, template, output, args.miner, args.threads)

    def child_template(raw):
        new_frontier, _ = append_history(frontier, pools, raw, HEIGHT, None, native.trees.append)
        child_cut = cut | {'parentId': mining_key(raw).hex(), 'parent': '603', 'height': '604'}
        template, _ = suffix.block_candidate(child_header[:4] + mining_key(raw) + child_header[36:],
                    [coinbase(HEIGHT + 1, h604)], new_frontier.cache()['root'], BRANCH, child_cut)
        return template

    with ThreadPoolExecutor(args.jobs) as executor:
        pending = {name: executor.submit(first, name) for name in groups}
        result = dict(pending[name].result() for name in ('mixed', 'replacement'))
        children = {name: executor.submit(mine, name, child_template(result[parent]), output, args.miner, args.threads)
                    for name, parent in CHILDREN.items()}
        result.update(pending[name].result() for name in (*FAILURES, 'shielded-only'))
        result.update({name: job.result() for name, job in children.items()})
    return result


def contextual(name, raw, bound, finished, tree):
    original, parent, reserve, spent, anchors, frontier, pools, cut, _ = bound
    height = HEIGHT + (name in CHILDREN)
    if name in CHILDREN:
        frontier, pools, reserve, previous, _ = finished[CHILDREN[name]]
        cut = cut | {'parentId': mining_key(previous).hex(), 'parent': '603', 'height': '604'}
        exact(raw[100:108], original['h604'][100:108], 'H604 time or difficulty changed')
    else:
        previous = original['h602']
        exact(raw[100:108], original['h603'][100:108], 'H603 time or difficulty changed')
    exact(raw[4:36], mining_key(previous), 'incorrect block ancestry')
    checked_header(raw)
    parsed = projection._parsed(raw)
    group = [bytes.fromhex(t['rawHex']) for t in parsed['occurrences']]
    use_parent = parent if name in FIRST else None
    _, frames, effects, _ = projection._project_transactions(
        [projection._entry(parent)] if use_parent else [], parsed, height)
    if use_parent:
        exact([c['kind'] for c in frames[2][1]], ['legacy', 'pq'], 'missing simultaneous resolved typed spends')
        exact([c['creator'] for c in frames[2][1]], ['1', '1'], 'not the original same-block creator')
    for pool in POOLS:
        nfs = effects[pool]['nullifiers']
        expect(len(nfs) == len(set(nfs)) and not (set(nfs) & spent[pool]), f'{name}: repeated {pool} nullifier')
    for occurrence in group[1:]:
        for p, pool in zip(projection._modern_pools(coin._source(occurrence)), POOLS, strict=True):
            if p.get('anchor') is not None:
                expect(p['anchor'][2] in anchors[pool], f'{name}: missing reachable {pool} anchor')
    econ = suffix.configured_economics(height, MAX, reserve, [f[4] for f in frames[1:]], [f[5] for f in frames[1:]])
    exact(group[0], coinbase(height, econ), 'incorrect source economics')
    rebuilt, commitments = suffix.block_candidate(raw[:1487], group, frontier.cache()['root'], BRANCH, cut)
    exact(raw, rebuilt, 'original commitments do not match spent-context ancestry')
    q = request(group, cut, use_parent)
    plans = [(i, authorization.inventory(q, i)) for i in range(1, len(group))]
    plans = [(i, ps) for i, ps in plans if ps]
    if name == 'shielded-only':
        version, txid, cb, inputs, outputs, detail = coins._frame(q, q['transactions'][1])
        exact((version, cb, inputs, outputs, detail), (7, False, [], [], None), 'unexpected transparent component')
        messages = [c['args']['message'] for _, ps in plans for p in ps for c in p['calls']
                    if c['args']['kind'] == 'signature']
        expect(len(set(messages)) == 6 and txid not in messages, 'shielded-only site digest collapsed')
    if use_parent or name == 'shielded-only':
        ordinal = 2 if use_parent else 1
        exact([(i, [p['pool'] for p in ps]) for i, ps in plans], [(ordinal, ['orchard', 'ironwood'])], 'pool ownership')
        for p in plans[0][1]:
            exact([(c['role'], c['index']) for c in p['calls']], [('aggregateProof', None),
                ('actionSignature', 0), ('actionSignature', 1), ('binding', None)], 'incomplete per-site inventory')
    old_history = frontier.cache()['root']
    if name not in FAILURES:
        frontier, pools = append_history(frontier, pools, raw, height, parsed, tree)
    summary = {'height': height, 'parent': tip(previous), 'historyParent': old_history, 'tip': tip(raw),
               'sha256': digest(raw), 'bytes': len(raw), 'file': f'{name}.raw', 'native': f'{name}.native.json',
               'receivedAt': int.from_bytes(raw[100:104], 'little') + 1,
               'status': 'shielded authorization' if name in FAILURES else 'ok',
               'transactionIds': [t['txid'] for t in commitments['occurrences']],
               'commitments': {k: commitments[k] for k in ('transactionRoot', 'authorizationRoot', 'combinedCommitment')},
               'spent': [f[1] for f in frames], 'economics': econ}
    if name == 'shielded-only':
        summary['zeroTransparent'] = True
    if name in FAILURES:
        role, index = FAILURES[name]
        summary['firstFailed'] = {'transaction': 2, 'pool': 'orchard', 'role': role, 'index': index}
    else:
        summary['historyChild'] = frontier.cache()['root']
        summary['treeRoots'] = {p: pools[p]['root'] for p in POOLS}
    return (frontier, pools, econ['reserve'], raw, summary), (plans, parsed, group, q, frames)


def check_siblings(evidence, cut, parent):
    first_plans, _, first_group, _, _ = evidence['mixed']
    replacement_plans, _, replacement_group, _, _ = evidence['replacement']
    exact(first_group[:2], replacement_group[:2], 'replacement moved the reward or funding transaction')
    messages = [c['args']['message'] for plans in (first_plans, replacement_plans)
                for _, group in plans for p in group for c in p['calls'] if c['args']['kind'] == 'signature']
    exact((len(messages), len(set(messages))), (12, 12), 'replacement did not re-sign every site')
    for name in FAILURES:
        _, _, group, _, _ = evidence[name]
        mutant = altered(first_group[2], first_plans[0][1], replacement_plans[0][1], name, cut, parent, first_group)
        exact(group, [*first_group[:2], mutant], f'{name} is not the isolated original mutation')


def inspect(args, bound, products, native=None):
    output = args.output
    finished, evidence_by_case = {}, {}
    with ExitStack() as stack:
        transcript = None if native else load(output / 'tree.json')
        tree = native.trees if native else stack.enter_context(trees.Trees(transcript=transcript))
        for name in (*FIRST, *CHILDREN, 'shielded-only'):
            raw = products[name]
            finished[name], evidence = contextual(name, raw, bound, finished, tree.append)
            evidence_by_case[name] = evidence
            if native:
                save(output / f'{name}.native.json', compare_native(native, name, raw, evidence, FAILURES.get(name)))
            else:
                read_native(load(output / f'{name}.native.json'), name, raw, evidence, FAILURES.get(name))
        if native:
            save(output / 'tree.json', tree.export())
    check_siblings(evidence_by_case, bound[-2], bound[1])
    accepted = finished['mixed'][-1]
    for name in FAILURES:
        rejected = finished[name][-1]
        exact(rejected['transactionIds'], accepted['transactionIds'], f'{name} changed transaction identity')
        expect(rejected['commitments']['authorizationRoot'] != accepted['commitments']['authorizationRoot'],
               f'{name} did not change authorization identity')
    return {'schema': REVISION, 'source': wire.SOURCE, 'sources': bound[-1],
            'parent': {'height': 602, 'tip': notes.PARENT, 'activation': 600, 'legacyH600': True,
                       'historyRoot': bound[5].cache()['root'], 'profileSha256': bound[-2]['profile']},
            'cases': {name: result[-1] for name, result in finished.items()},
            'scenarios': {'retry': [*FAILURES, 'mixed', 'successor'],
                          'replacement': ['mixed', 'replacement', 'replacement-successor'],
                          'shielded-only': ['shielded-only']}}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=('generate', 'read'))
    p.add_argument('--inputs', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--portable-tree', action='store_true', help='read the pinned path-free H602 projection')
    for k in ('miner', 'shielded-factory', 'ironwood-factory', 'shielded', 'pq', 'tree', 'typed'):
        p.add_argument('--' + k, type=Path)
    p.add_argument('--threads', type=int, default=3)
    p.add_argument('--jobs', type=int, default=2)
    args = p.parse_args()
    path = args.output / 'manifest.json'
    if args.mode == 'generate':
        expect(not args.portable_tree, 'issuance requires the original tree receipt')
        expect(all(getattr(args, k) for k in ('miner', 'shielded_factory', 'ironwood_factory',
               'shielded', 'pq', 'tree', 'typed')), 'generation requires the pinned native programs')
        args.output.mkdir()
        with TemporaryDirectory(prefix='corpus-', dir=args.output.parent) as tmp, ExitStack() as stack:
            bound = parent_sources(args.inputs, Path(tmp))
            native = Native(args, stack, Path(tmp), ORCHARD_SEED, ORCHARD_CHANGE)
            originals = issue(args, args.output, native, bound)
            save(path, inspect(args, bound, originals, native))
        native.finish()
    else:
        bound = parent_sources(args.inputs, portable=args.portable_tree)
        originals = {name: (args.output / f'{name}.raw').read_bytes() for name in (*FIRST, *CHILDREN, 'shielded-only')}
        exact(inspect(args, bound, originals), load(path), 'manifest differs from original-byte reconstruction')
    print(f'{len(originals)} source-bound blocks, {len(FAILURES)} isolated native failures')


if __name__ == '__main__':
    main()
