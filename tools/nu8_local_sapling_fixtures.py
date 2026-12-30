#!/usr/bin/env python3
"""Stage original causal NU8 inputs and mine the changed §5 siblings once.

Use the retained nu8-sapling-cases packet and the inputs/ and lanes/fork/
from the preceding publication checkpoint. This is an issuance command, not
a validator. Transfer the resulting inputs directory unchanged between hosts.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
import json
import os
from pathlib import Path
import shutil

import nu8_acceptance_projection as projection
from nu8_funded_prefix_mine import decode
from nu8_parallel_batch_publication import PINS as PUBLICATION_PINS, seal, wire
import nu8_sapling_lifecycle_issue as lifecycle
from nu8_sapling_lifecycle_read import PINS as LIFECYCLE_PINS
from nu8_sapling_lifecycle_reference import header, need, original_rows, same, sha
from nu8_suffix import block_candidate

LEGACY = ('h600', 'h601', 'h602', lifecycle.HISTORICAL, lifecycle.SUFFIX,
          lifecycle.FIRST, lifecycle.NEXT, lifecycle.REPEAT, lifecycle.HEALTHY)
MUTATIONS = {'swap-spend-proofs': 'local-sapling-proof',
             'swap-output-proofs': 'local-sapling-proof',
             'wrong-anchor': 'local-sapling-proof',
             'swap-spend-signatures': 'local-sapling-spend'}
COMPOSED = 'h601-sapling-ironwood'
BAD_BINDING = 'h601-bad-sapling-binding'
HEAVY = 'heavy600-local-sapling'
PRE_V7 = 'light599-before-nu8'
LIFECYCLE_INDEX = '43b7936aee6185a956dc856300cb02e60a65f52513418d27a0fc6e55699ea164'
FORK_SNAPSHOTS = '5e9232c6686ecdc00fd910dcbf82a1827a5dea8270c956dd9c115958555d190a'
ORIGINALS = ('profile.json', 'initialize.jsonl', 'advance.jsonl', *[f'{n}.raw' for n in LEGACY],
             'expected.json', 'retained-h599.json', 'retained-h602.json')
FORK_ORIGINALS = {f'fork/{name}': PUBLICATION_PINS[f'fork/{name}'] for name in (
    'profile.json', 'initialize.jsonl', 'light.jsonl', 'heavy.jsonl', 'live-h600.raw', 'live-h601.raw',
    'live-h602.raw', 'heavy600.raw')}
FORK_ORIGINALS['fork/replay.jsonl'] = '4961e2a53466bf2870f537c7fc6256ff79176a915d46126eabbe22bbe72e996d'
DONOR = '6dc67eeba8347f95dadb5983dbe1ce8519c545bb68e96231eaa1b82eeca8c341'


def lines(path):
    with path.open('rb') as f:
        yield from map(json.loads, f)


def load(path):
    return json.loads(path.read_bytes())


def save(path, value):
    with path.open('xb') as f:
        f.write(wire(value))


def copy(origin, target, digest):
    same(seal(origin)['sha256'], digest, f'retained original {origin.name}')
    shutil.copyfile(origin, target)


def residual(row):
    frame, = row['blocks']
    envelope = frame['finalize']
    rows = envelope['receipts']
    return row | {'blocks': [frame | {'finalize': envelope | {'receipts':
        [entry for entry in rows if entry['job']['kind'] != 6]}}]}


def transactions(raw):
    return [raw[a:b] for t in projection._parsed(raw)['occurrences'] for a, b in [t['span']]]


def sapling(raw, tx):
    a, b = projection._parsed(raw)['occurrences'][tx]['span']
    row, = [p for p in projection._modern_pools(dict(bytes=raw.hex(), start=str(a), limit=str(b)))
            if p['type'] == '2']
    same(row['status'], 'projected', 'original nonempty V7 Sapling body')
    return row


def change(raw, dst, payload):
    begin, end = map(int, dst[:2])
    need(len(payload) == end - begin and raw[begin:end] != payload, 'unchanged or resized mutation')
    raw[begin:end] = payload


def swap(raw, fields):
    a, b = fields
    change(raw, a, bytes.fromhex(b[2]))
    change(raw, b, bytes.fromhex(a[2]))


def mutation(raw, label, old_anchor):
    owned = sapling(raw, 1)
    changed = bytearray(raw)
    if label == 'swap-spend-proofs':
        swap(changed, owned['spendProofs'])
    elif label == 'swap-output-proofs':
        swap(changed, owned['outputProofs'])
    elif label == 'swap-spend-signatures':
        swap(changed, [r['signature'] for r in owned['signatures']])
    elif label == 'wrong-anchor':
        change(changed, owned['anchor'], bytes.fromhex(old_anchor))
    else:
        raise ValueError(f'unknown Sapling association control {label}')
    return transactions(bytes(changed))


def block_template(original, txs, history, scope):
    return block_candidate(original[:1487], txs, history, lifecycle.BRANCH, scope)[0]


def siblings(a, targets):
    def produce(entry):
        name, raw = entry
        mined = lifecycle.mine(a, name, raw)
        need(int.from_bytes(header(mined), 'little') <= decode(int.from_bytes(mined[104:108], 'little')),
             'mined header does not satisfy its target')
        with (a.out / name).open('xb') as f:
            f.write(mined)
    # Each miner already runs two solvers; leave capacity for other owners.
    with ThreadPoolExecutor(max_workers=2) as pool:
        for _ in pool.map(produce, targets):
            pass


def stage(a):
    legacy = a.out / 'legacy'
    fork = a.out / 'fork'
    legacy.mkdir(parents=True, exist_ok=False)
    fork.mkdir()
    index = a.lifecycle / 'seal.json'
    copy(index, legacy / 'retained-seal.json', LIFECYCLE_INDEX)
    seals = load(index)
    for name in ORIGINALS:
        copy(a.lifecycle / name, legacy / name, seals[name]['sha256'])
    for name in LIFECYCLE_PINS.keys() & {'profile.json', 'initialize.jsonl', 'h600.raw', 'h601.raw', 'h602.raw', 'h603-v7.raw'}:
        same(seal(legacy / name)['sha256'], LIFECYCLE_PINS[name], 'original shared lifecycle ' + name)
    for name, digest in FORK_ORIGINALS.items():
        copy(a.publication / 'inputs' / name, a.out / name, digest)
    for path in (legacy / 'advance.jsonl', fork / 'replay.jsonl', fork / 'light.jsonl', fork / 'heavy.jsonl'):
        with path.with_name(path.stem + '-residual.jsonl').open('xb') as f:
            for row in lines(path):
                f.write(wire(residual(row)))
    # Keep only the relevant expected snapshots, keyed by their actual tips.
    watched = {header((fork / f'{n}.raw').read_bytes())[::-1].hex() for n in ('live-h602', 'heavy600')}
    heavy_last, = list(islice(lines(fork / 'heavy.jsonl'), 93, 94))
    heavy_parent = bytes.fromhex(heavy_last['blocks'][0]['request']['sourceHex'])
    watched.add(header(heavy_parent)[::-1].hex())
    expected = {}
    for row in lines(a.publication / 'lanes/fork/replies.jsonl'):
        state = row['state']
        if row['tip'] in watched and state is not None:
            before = expected.setdefault(row['tip'], state)
            same(state, before, 'retained published state is not stable for the same tip')
    same(set(expected), watched, 'prior checkpoint did not install these original tips')
    path = fork / 'baseline-states.json'
    save(path, expected)
    same(seal(path)['sha256'], FORK_SNAPSHOTS, 'prior selected branch-state observations')
    stopped_profile(legacy)


def stop_objects(legacy):
    profile = load(legacy / 'profile.json')
    init = load(legacy / 'initialize.jsonl')
    same(init['consensus'], profile['consensus'], 'original legacy genesis profile')
    consensus = profile['consensus']
    same((consensus['activations'].get('nu8'), consensus.get('nu8Stop')), (None, None), 'original unscheduled profile')
    consensus['activations']['nu8'] = 600
    consensus['nu8Stop'] = 601
    return profile, init | dict(consensus=consensus, profileSha256=sha(wire(profile)))


def stopped_profile(legacy):
    profile, init = stop_objects(legacy)
    save(legacy / 'stopped-profile.json', profile)
    save(legacy / 'stopped-initialize.jsonl', init)


def association_templates(legacy):
    profile = seal(legacy / 'profile.json')['sha256']
    expected = load(legacy / 'expected.json')
    old = (legacy / f'{lifecycle.HISTORICAL}.raw').read_bytes()
    older_anchor = original_rows(old, 603)[1]['spends'][0]['anchor']['wire']
    prev = (legacy / f'{lifecycle.SUFFIX}.raw').read_bytes()
    raw = (legacy / f'{lifecycle.FIRST}.raw').read_bytes()
    hist = expected[lifecycle.SUFFIX]['mmr']['root']
    scope = lifecycle.cut(profile, prev, 604, 600)
    initial = transactions(raw)
    same(block_template(raw, initial, hist, scope), raw, 'original H604 independent commitments')
    messages = lifecycle.signer_messages(7, initial[1], initial[0], scope)
    need(len(set(messages)) == len(messages) == 3, 'two distinct indexed SpendAuth messages and Binding')
    for label in MUTATIONS:
        txs = mutation(raw, label, older_anchor)
        same(lifecycle.signer_messages(7, txs[1], txs[0], scope), messages, 'control changed unrelated signing messages')
        yield f'legacy/h604-{label}.raw', block_template(raw, txs, hist, scope)


def association_controls(a):
    siblings(a, list(association_templates(a.out / 'legacy')))


def donor(legacy, heavy_parent):
    old_state = load(legacy / 'retained-h599.json')['state']
    old, = [c for _, c in old_state['maps']['utxos'] if c['hash'] == DONOR and c['index'] == 0]
    newer, = [c for c in heavy_parent['entries'] if c['hash'] == DONOR and c['index'] == 0]
    same((old['originHeight'], old['originVersion'], old['coinbase'], old['value'], old['scriptPubKey']),
         (newer['created'], newer['version'], newer['coinbase'], newer['payload']['value'],
          newer['payload']['scriptPubKey']), 'common ancestor transparent donor in both genuine parents')
    same((old['originHeight'], old['coinbase'], old['value']), (109, False, 83333334), 'common donor identity')
    return projection._coin(newer)


def funded_messages(tx, cb, where, coin):
    plan, = [p for p in lifecycle.inventory(lifecycle.auth_request([cb, tx], where, coin), 1) if p['pool'] == 'sapling']
    binding, = plan['calls'][-1:]
    same(binding['role'], 'binding', 'Output-only authorization must have a Binding site')
    return [binding['args']['message']]


def zero_output_cases(a):
    legacy, fork = a.out / 'legacy', a.out / 'fork'
    profile = seal(legacy / 'profile.json')['sha256']
    parent, raw = [(legacy / f'h{h}.raw').read_bytes() for h in (600, 601)]
    txs = transactions(raw)
    where = lifecycle.cut(profile, parent, 601, 600)
    # H600 is the only preexisting leaf in the new history epoch. Reconstruct
    # its root from the retained installed parent and original coinbase.
    state = load(legacy / 'retained-h599.json')['state']['snapshot'][0]['state']
    pools = projection._pool_trees(state)
    with lifecycle.Trees(a.native) as oracle:
        mmr, _ = lifecycle.modern_history(lifecycle.HistoryFrontier(lifecycle.EPOCH), pools, parent, 600, oracle)
    hist = mmr.cache()['root']
    same(block_template(raw, txs, hist, where), raw, 'original H601 V5/V6/V7 and Ironwood commitments')
    heavy = (fork / 'heavy600.raw').read_bytes()
    heavy_parent = load(fork / 'baseline-states.json')[heavy[4:36][::-1].hex()]
    coin = donor(legacy, heavy_parent)
    suffix = lifecycle.suffix
    secret, public = suffix.historical_test_key()
    value = int(coin['value'])
    point = bytes.fromhex(coin['hash']) + int(coin['index']).to_bytes(4, 'little') + b'\xff' * 4

    def funded(data):
        def build(script):
            return suffix.v7_transaction(lifecycle.BRANCH, legacy_inputs=[(point, value)],
                legacy_outputs=[lifecycle.legacy(value, b'\x51')], unlocks=[script],
                effects=[('2', '0', data['effect'])], auths=[('2', '0', data['auth'])])
        return suffix.sign_legacy_input(build, [coin], lifecycle.BRANCH, len(txs), secret, public)['transaction']
    # The SDK pads the public, zero-valued test note to two genuine Outputs.
    # The prior coinbase's fee claim is unchanged.
    class FixtureHistory:
        cuts = {600: 0}
        outputs = ()
    a.prover_env = dict(os.environ, RAYON_NUM_THREADS='2')
    (tx, record), = lifecycle.prove(a, 'zero-output-only', FixtureHistory(), [], [(0xe0, 0)],
                                  [dict(version=7, height=601, fee=0, anchorCut=600, cb=txs[0], where=where,
                                        transaction=funded, messages=lambda tx: funded_messages(tx, txs[0], where, coin))])
    same((record['balance'], len(record['spends'])), (0, 0), 'zero output-only proof inventory')
    composed = block_template(raw, [*txs, tx], hist, where)
    body = sapling(composed, len(txs))
    same((len(body['spendProofs']), int(body['balance'])), (0, 0), 'original zero output-only bundle')
    need(bool(body['outputProofs']), 'missing zero-valued Outputs')
    bad = block_template(raw, binding_control(composed), hist, where)

    fprofile = seal(fork / 'profile.json')['sha256']
    heavy_where = dict(profile=fprofile, revision=where['revision'], activation='600', maxSubsidy=str(lifecycle.MAX),
                       parentId=heavy[4:36].hex(), parent='599', height='600')
    heavy_hist = heavy_parent['historical']['snapshot'][0]['state']['history']['root']
    same(block_template(heavy, transactions(heavy), heavy_hist, heavy_where), heavy, 'original greater-work activation')
    same(funded_messages(tx, transactions(heavy)[0], heavy_where, coin),
         funded_messages(tx, txs[0], where, coin), 'rechecked unchanged zero-only Binding message in fork')
    replacement = block_template(heavy, [*transactions(heavy), tx], heavy_hist, heavy_where)
    siblings(a, [(f'legacy/{COMPOSED}.raw', composed), (f'legacy/{BAD_BINDING}.raw', bad),
                 (f'fork/{HEAVY}.raw', replacement)])


def binding_control(raw):
    txs = transactions(raw)
    binding = sapling(raw, len(txs) - 1)['binding']['signature']
    damaged = bytearray(raw)
    val = bytes.fromhex(binding[2])
    change(damaged, binding, val[:32] + bytes([val[32] ^ 1]) + val[33:])
    return transactions(bytes(damaged))


def before_activation_template(root):
    legacy, fork = root / 'legacy', root / 'fork'
    last, = islice(lines(fork / 'light.jsonl'), 93, 94)
    historical, = last['blocks']
    original = bytes.fromhex(historical['request']['sourceHex'])
    commit, = [r['job'] for r in historical['finalize']['receipts'] if r['job']['kind'] == 13]
    same((commit['height'], commit['blockHash']), (599, header(original)[::-1].hex()),
         'history commitment context for original H599')
    tx = transactions((legacy / f'{COMPOSED}.raw').read_bytes())[-1]
    where = dict(profile=seal(fork / 'profile.json')['sha256'], revision=lifecycle.v7_reference.SOURCE,
                 activation='600', maxSubsidy=str(lifecycle.MAX), parentId=original[4:36].hex(),
                 parent='598', height='599')
    same(block_template(original, transactions(original), commit['history']['root'], where), original,
         'before-activation original history authorization commitment')
    return block_template(original, [*transactions(original), tx], commit['history']['root'], where)


def before_activation(a):
    siblings(a, [(f'fork/{PRE_V7}.raw', before_activation_template(a.out))])


def check_inputs(root):
    legacy, fork = root / 'legacy', root / 'fork'
    index = legacy / 'retained-seal.json'
    same(seal(index)['sha256'], LIFECYCLE_INDEX, 'retained lifecycle index')
    identities = load(index)
    for name in ORIGINALS:
        same(seal(legacy / name), identities[name], 'retained input changed: ' + name)
    for name, digest in FORK_ORIGINALS.items():
        same(seal(root / name)['sha256'], digest, 'retained fork input changed: ' + name)
    same(seal(fork / 'baseline-states.json')['sha256'], FORK_SNAPSHOTS, 'prior selected branch-state observations')
    profile, init = stop_objects(legacy)
    same((legacy / 'stopped-profile.json').read_bytes(), wire(profile), 'bounded deployment changed')
    same((legacy / 'stopped-initialize.jsonl').read_bytes(), wire(init), 'bounded deployment genesis changed')
    originals = [(legacy / 'h601.raw').read_bytes(), (fork / 'heavy600.raw').read_bytes()]
    composed = (legacy / f'{COMPOSED}.raw').read_bytes()
    heavy = (fork / f'{HEAVY}.raw').read_bytes()
    for control, base in zip((composed, heavy), originals, strict=True):
        same(transactions(control)[:-1], transactions(base), 'composition changed other original transactions')
        same(control[:36], base[:36], 'composition changed original parent')
        same(control[100:108], base[100:108], 'composition changed contextual time/difficulty')
    txs = transactions(composed)
    same([int.from_bytes(t[:4], 'little') & 0x7fffffff for t in txs], [6, 7, 5, 7, 7], 'mixed V5/V6/V7 source')
    same(transactions(heavy)[-1], txs[-1], 'greater-work branch changed original Sapling transaction')
    bundle = sapling(composed, len(txs) - 1)
    same((len(bundle['spendProofs']), len(bundle['outputProofs']), int(bundle['balance'])), (0, 2, 0),
         'zero-value Output-only inventory')
    bad = (legacy / f'{BAD_BINDING}.raw').read_bytes()
    same(transactions(bad), binding_control(composed), 'later Binding control changed another authorization site')
    same(bad[:36] + bad[100:108], composed[:36] + composed[100:108], 'later Binding control changed context')
    for name, template in (*association_templates(legacy), (f'fork/{PRE_V7}.raw', before_activation_template(root))):
        raw = (root / name).read_bytes()
        same((raw[:108], raw[1487:]), (template[:108], template[1487:]), 'mined control changed its source association')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action', choices=('stage', 'association', 'zero', 'boundary'))
    for name in ('out', 'lifecycle', 'publication', 'miner', 'factory', 'native'):
        p.add_argument('--' + name, type=lambda s: Path(s).resolve(), required=name == 'out')
    a = p.parse_args()
    required = {'stage': ('lifecycle', 'publication'), 'association': ('miner',),
                'zero': ('miner', 'factory', 'native'), 'boundary': ('miner',)}
    for name in required[a.action]:
        if getattr(a, name) is None:
            p.error(f'{a.action} requires --{name}')
    {'stage': stage, 'association': association_controls, 'zero': zero_output_cases,
     'boundary': before_activation}[a.action](a)


if __name__ == '__main__':
    main()
