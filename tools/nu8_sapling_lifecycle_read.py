#!/usr/bin/env python3
"""Relocatable original-byte Sapling lifecycle evidence reader.

Reads original proof/call observations without invoking a prover, miner, native
verifier or validator. Native verdicts and fixed-compression answers remain
identified observations, not proofs of their implementation or extraction.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import shutil
import sys

# -I deliberately removes the script directory; only the sealed local
# reader closure, not PYTHONPATH, may supply the first-party helpers.
sys.path.insert(0, str(Path(__file__).resolve().parent))

import nu8_acceptance_projection as projection
import nu8_suffix as suffix
from nu8_header_provider import verify
from nu8_sapling_lifecycle_issue import (BASELINE_CASES, EPOCH, FIRST, HEALTHY, HISTORICAL,
    NEXT, REPEAT, ROOT, SUFFIX, V4, candidate, cut, factory_input, load, make_tx, modern_history,
    previous_state, retarget, same_tree, save, signer_messages, subsidy, time_bits, verify_openings)
from nu8_sapling_lifecycle_reference import (SaplingHistory, fixture_proof_openings, header, need, opening,
    original_blocks, original_rows, reverse, same, sha, witness_path)
from nu8_sapling_lifecycle_worker import (anchor_registry, compare_native, input_seals, lines, native_checks,
    native_plan, raw_case, register_sapling_root, schedule)
from historical_nu63_evidence import HistoryFrontier
from v7_state_tree_reference import Trees

PINS = {
    'profile.json': 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e',
    'initialize.jsonl': '1f5cbda8e0e0e43d425578c078ba265feb8056af09dfa33e4c578c3300b1ec76',
    'advance.jsonl': 'f976bcaccde6d97deffa52a78332d7df5e831378db104052fa174f833f9de268',
    'retained-h599.json': 'e982fadeba7629b7b13a4d9025eef8d95adec9b29b27ea683e573b5ecd82fe7c',
    'h600.raw': '9f19a2f41112f040a6ae4420fffb78b8c5b5af8e45f0394837581074bfd15735',
    'h601.raw': 'f6f2124ecd4e811599414650685cef2cdce518b0bf8ad5f24034bfba4eba19cc',
    'h602.raw': '3e8d4f9c5aeed5f01a10b10e3931517aa30db9f12139cbc619f05edd98de69bb',
    'h603-v7.raw': '3d3964140154c6916029145abfb8a25184eed53480cd2c974351d970b9fa4597',
}
LANES = (HISTORICAL, SUFFIX, FIRST, NEXT, REPEAT, HEALTHY)
PARENTS = ('h602', 'h602', SUFFIX, FIRST, NEXT, NEXT)


def build_history(root):
    history = SaplingHistory()
    for h, raw in enumerate(original_blocks(root / 'initialize.jsonl', root / 'advance.jsonl')):
        history.append(raw, h)
    expected = load(root / 'expected.json')
    same(h, expected[V4]['height'] - 1 if V4 in expected else 599, 'retained ancestry extent')
    return history


def compare_historical_worker(root, requests, replies, prefix_end):
    sent = iter(lines(requests))
    received = iter(lines(replies))
    init = load(root / 'initialize.jsonl')
    same(next(sent), init, 'physical historical genesis input')
    initial = next(received)
    same((initial['outcome'], initial['height'], initial['blockHash']),
         ('initialized', 0, reverse(header(bytes.fromhex(init['consensus']['genesis']['rawHex'])).hex())),
         'physical historical genesis result')

    def snapshot(first):
        h = first['state']['height']
        anchors, page = [], 0
        for row in received:
            if row['outcome'] == 'snapshot_end':
                same(len(anchors), row['counts']['saplingAnchors'], 'incomplete historical Sapling registry')
                return h, anchor_registry([[root, root] for root in anchors])
            same(row['outcome'], 'snapshot_page', 'malformed historical snapshot page')
            if row['component'] == 'saplingAnchors':
                same(row['ordinal'], page, 'historical Sapling registry page order')
                page += 1
                anchors.extend(row['entries'])
        raise ValueError('incomplete historical snapshot')

    for h, row in enumerate(lines(root / 'advance.jsonl'), 1):
        block, = row['blocks']
        raw = bytes.fromhex(block['request']['sourceHex'])
        first = next(sent)
        if first['command'] == 'snapshot':
            same(snapshot(next(received))[0], h - 1, 'historical checkpoint is not the current cut')
            first = next(sent)
        same((first['command'], first['block']['rawSha256'], first['receivedAt']),
             ('prepare', sha(raw), block['receivedAt']), 'historical worker original prepare request')
        finalized = block['finalize']
        answer = next(received)
        same((answer['outcome'], answer['jobs']), ('prepared', [r['job'] for r in finalized['receipts']]),
             'historical worker same typed receipt roster')
        same(next(sent), finalized, 'physical historical finalize input')
        accepted = next(received)
        same((accepted['outcome'], accepted['height'], accepted['blockHash']),
             ('accepted', h, reverse(header(raw).hex())), 'physical historical installed occurrence')
    same(h, prefix_end, 'historical worker accepted entire supplied prefix')
    same(next(sent)['command'], 'snapshot', 'final historical worker state snapshot request')
    height, anchors = snapshot(next(received))
    same(height, prefix_end, 'missing final historical state snapshot')
    same((next(sent)['command'], next(received)['outcome']), ('close', 'closed'), 'historical worker close')
    same((next(sent, None), next(received, None)), (None, None), 'surplus historical worker exchanges')
    return anchors


def compare_historical_native(root, execution, prefix_end):
    participants = {}
    pin = sha((root / 'profile.json').read_bytes())
    for name in ('indexed', 'modern'):
        sent = iter(lines(execution / f'{name}.stdin.raw'))
        received = iter(lines(execution / f'{name}.stdout.raw'))
        same(next(sent)['command'], 'hello', 'historical native hello request')
        hello = next(received)
        same((hello['outcome'], hello['profileSha256']), ('ok', pin), 'historical native exact deployment')
        participants[name] = (sent, received)
    init = load(root / 'initialize.jsonl')
    genesis = init['consensus']['genesis']['rawHex']
    nu5 = init['consensus']['activations']['nu5']

    def bound_exchange(h, raw_hex, receipts):
        sent, received = participants['indexed' if h < nu5 else 'modern']
        project = next(sent)
        same((project['command'], project['rawBlock']), ('project', raw_hex), 'historical native original source')
        actual = next(received)
        same((actual['outcome'], actual['block']['rawSha256']), ('ok', sha(bytes.fromhex(raw_hex))),
             'historical native projected source')
        execute = next(sent)
        same((execute['command'], execute['jobs']), ('execute', [r['job'] for r in receipts]), 'historical native actual jobs')
        done = next(received)
        same((done['outcome'], done['receipts']), ('ok', receipts), 'historical native observed receipts')

    bound_exchange(0, genesis, [init['receipt']])
    for h, row in enumerate(lines(root / 'advance.jsonl'), 1):
        block, = row['blocks']
        bound_exchange(h, block['request']['sourceHex'], block['finalize']['receipts'])
    same(h, prefix_end, 'historical native complete prefix')
    for sent, received in participants.values():
        same((next(sent)['command'], next(received)['outcome']), ('close', 'closed'), 'historical native close')
        same((next(sent, None), next(received, None)), (None, None), 'surplus historical native exchange')


def creator_receipt(root, origin):
    """Select an actually captured historical authorization row, never by CMU search."""
    with (root / 'advance.jsonl').open('rb') as src:
        for h, line in enumerate(src, 1):
            if h == origin['height']:
                raw, = json.loads(line)['blocks']
                break
        else:
            raise ValueError('missing creator historical block/receipt')
    proof_job, = [r for r in raw['finalize']['receipts'] if r['job']['txIndex'] == origin['ordinal'] and r['job']['kind'] == 6]
    same(proof_job['ok'], True, 'historical creator native proof did not pass')
    job = proof_job['job']
    same((job['height'], job['blockHash'], job['rawSha256']),
         (origin['height'], reverse(origin['block']), origin['sourceSha256']), 'historical creator proof receipt owner')
    field = 'saplingV4Authorization' if origin['format'] == 'v4' else 'saplingAuthorization'
    authorization = proof_job[field]
    same((authorization['format'], authorization['queued'], authorization['validated']),
         (int(origin['format'][1]), True, True), 'historical creator verifier evidence')
    output = authorization['outputs'][origin['index']]
    same((output['cmu'], output['ephemeralKey'], output['proof']),
         (origin['cmu']['wire'], origin['epk']['wire'], origin['proof']['wire']), 'historical creator original Output receipt')


def semantics(root):
    expected = load(root / 'expected.json')
    v4 = V4 in expected
    names, parents = ((V4,), ('root',)) if v4 else (LANES, PARENTS)
    same(set(expected), set(names), 'missing, duplicate or replaced lifecycle case roster')
    if not v4:
        retained_tape = root / 'retained-advance.jsonl'
        for name, pin in PINS.items():
            p = retained_tape if name == 'advance.jsonl' and retained_tape.is_file() else root / name
            same(sha(p.read_bytes()), pin, 'changed retained original ' + name)
        if retained_tape.is_file():
            for old, new in zip(lines(retained_tape), lines(root / 'advance.jsonl'), strict=True):
                prior, current = old['blocks'][0], new['blocks'][0]
                same((old['generation'], prior['request'], prior['receivedAt']),
                     (new['generation'], current['request'], current['receivedAt']),
                     'refreshed historical receipts for a different original')
    orig = build_history(root)
    profiles = load(root / 'profile.json')
    activation = len(orig.cuts)
    if v4:
        historical = root / 'historical-worker'
    else:
        historical = root / 'refresh'
    retained = compare_historical_worker(root, historical / 'worker.stdin.raw', historical / 'worker.stdout.raw',
                                         activation - 1)
    compare_historical_native(root, historical, activation - 1)
    statepath = root / ('retained-parent.json' if v4 else 'retained-h599.json')
    start = previous_state(statepath)
    same((start['height'], start['tip']), (activation - 1, reverse(orig.tip.hex())), 'retained prefix observation has a foreign owner')
    start_pools = projection._pool_trees(start)
    states = {'root': (orig, HistoryFrontier(EPOCH), start_pools, start['nsmValueBalance'], start['saplingValueBalance'])}
    profile_pin = sha((root / 'profile.json').read_bytes())
    original_state = load(statepath)['state']
    if not v4:
        same(anchor_registry(original_state['maps']['saplingAnchors']), retained, 'different retained Sapling registry')
    anchors = {'root': retained}
    inventories = {'root': [projection._typed_legacy(c) for _, c in original_state['maps']['utxos']]}
    result = {}
    with Trees(transcript=load(root / 'compressions.json')) as oracle:
        same_tree(start_pools['sapling'], orig.tree(oracle, activation - 1).observe())
        ancestry = ('root', *BASELINE_CASES)
        if not v4:
            for i, current in enumerate(BASELINE_CASES):
                previous = ancestry[i]
                h, mmr, pools, reserve, bal = states[previous]
                h = deepcopy(h)
                raw = raw_case(root, current)
                parsed = projection._parsed(raw)
                txs = [bytes.fromhex(t['rawHex']) for t in parsed['occurrences']]
                previous_raw = h.tip_header
                prior_mmr = mmr.cache()['root'] if mmr.leaf_count else start['history']['root']
                rebuilt = candidate(previous_raw, txs, prior_mmr, cut(profile_pin, previous_raw, 600 + i, 600), raw[100:108])
                same((rebuilt[:108], rebuilt[1487:]), (raw[:108], raw[1487:]), 'retained activation original previous-chain commitment')
                h.append(raw, 600 + i)
                mmr, pools = modern_history(mmr, pools, raw, 600 + i, oracle)
                entries, frames, _, _ = projection._project_transactions(inventories[previous], parsed, 600 + i)
                economics = suffix.configured_economics(600 + i, 1_250_000_000, reserve,
                                                       [r[4] for r in frames], [r[5] for r in frames])
                inventories[current] = entries
                states[current] = (h, mmr, pools, economics['reserve'], bal - sum(r[3][0] for r in frames))
                anchors[current] = register_sapling_root(anchors[previous], pools)
            observed = load(root / 'retained-h602.json')
            hist, mmr, pools, reserve, bal = states['h602']
            same((hist.tip.hex(), mmr.cache(), pools, reserve, bal),
                 (observed['tip'], observed['mmr'], observed['pools'], observed['reserve'], observed['saplingBalance']),
                 'retained H602 cache, reserve and Sapling value')
        for name, parent in zip(names, parents, strict=True):
            actual = expected[name]
            history, mmr, pools, reserve, balance_before = states[parent]
            raw = raw_case(root, name)
            height = len(history.cuts)
            same((actual['parent'], actual['height'], actual['sourceSha256']), (parent, height, sha(raw)), 'original case ancestry')
            need(raw[4:36] == history.tip, 'wrong chronological suffix / parent')
            need(verify(raw[:1487], 200, 9), 'false original Equihash solution')
            expected_bits = retarget(list(history.recent), int(profiles['consensus']['pow']['powLimit'], 16))
            same(time_bits(raw)[1], expected_bits, 'candidate original contextual target')
            rows = original_rows(raw, height)
            spans = rows[1] if len(rows) == 2 else None
            version = int(rows[0]['format'][1])
            txs = [raw[s['txSpan'][0]:s['txSpan'][1]] for s in rows]
            entries, frames, _, _ = projection._project_transactions(inventories[parent], projection._parsed(raw), height)
            same(sum(r[4] for r in frames), actual['fee'], 'same-occurrence fee from original transparent and shielded values')
            same([c[3][0] for c in frames], [t['balance'] for t in rows], 'same-occurrence Sapling balance delta')
            inventories[name] = entries
            prev = history.tip_header
            location = cut(profile_pin, prev, height, activation)
            if name != HISTORICAL:
                cb, reserve_after = subsidy(profiles, height, reserve, actual['fee'], version)
                same(txs[0], cb, 'original transparent coinbase fee and subsidy')
            else:
                # The signed H603 original predates this issuer; check its original
                # coinbase amount, not the byte spelling chosen for new coinbases.
                fees = suffix.configured_economics(height, 1_250_000_000, reserve, [11], [])
                reserve_after = fees['reserve']
                projection.check_coinbase(profiles['consensus'], height, projection._parsed(raw)['occurrences'][0],
                                          frames[0], fees['subsidy'], (0, 0), 11)
            previous_mmr = mmr.cache()['root'] if mmr.leaf_count else start['history']['root']
            rebuilt = candidate(prev, txs, previous_mmr, location, raw[100:108])
            same((rebuilt[:108], rebuilt[1487:]), (raw[:108], raw[1487:]), 'header transaction/auth/previous history commitment')
            if spans is not None:
                same(spans, actual['spans'], 'claimed original spend/output occurrence')
                old = actual['old']
                recovered = [actual['opening']] if name == HISTORICAL else actual['opening']['spends']
                for spec, witness in zip(old, recovered, strict=True):
                    if spec.get('zero'):
                        continue
                    origin = history.select(witness['position'], spec)
                    if origin['height'] < activation:
                        creator_receipt(root, origin)
                    else:
                        creator_name, = (n for n in result if result[n]['header'] == origin['block'])
                        same(expected[creator_name]['spans']['outputs'][origin['index']]['proof'], origin['proof'], 'suffix creator original Output proof')
                        creator, = (w for w in expected[creator_name]['opening']['outputs'] if w['index'] == origin['index'])
                        same(witness['opening'], creator['opening'], 'recovered opening differs from selected suffix Output')
                if name == HISTORICAL:
                    o = actual['opening']
                    spec, = old
                    same(load(root / 'recover.json'), factory_input(history, actual['anchorCut'], old),
                         'creator factory recovery input differs from original bytes or eligible leaves')
                    same(load(root / 'recover.stdout.json'), [o], 'frozen creator opening differs from factory recovery output')
                    same(o['opening']['cmu'], spec['cmu'], 'frozen creator opening')
                    same(o['opening']['value'], actual['spans']['balance'], 'frozen old value and contribution')
                    s, = spans['spends']
                    same(s['nf']['wire'], opening(o['opening'], spec['seed'], o['position']), 'frozen nullifier preimage')
                    tree = history.tree(oracle, actual['anchorCut'])
                    same(reverse(tree.observe().root), s['anchor']['wire'], 'frozen eligible anchor')
                    witness_path(oracle, tree, o['siblings'], o['position'], o['opening']['cmu'], o['opening']['value'], s['anchor']['wire'])
                else:
                    verify_openings(oracle, history, actual['anchorCut'], spans, old, actual['opening'], actual['destinations'])
                    source = NEXT if name == REPEAT else name
                    same(load(root / 'factory' / f'{source}.json'),
                         factory_input(history, actual['anchorCut'], old, name=source, outputs=actual['destinations']),
                         'creator factory input differs from original bytes or eligible leaves')
                    replies = list(lines(root / 'factory' / f'{source}.jsonl'))
                    signed = replies[1] if name == NEXT else replies[-1]
                    same(txs[1], make_tx(int(spans['format'][1]), height, actual['fee'], signed['response']),
                         'factory proved and signed bytes were not used at selected occurrence')
                    same(signed['request']['messages'], signer_messages(int(spans['format'][1]), txs[1], txs[0], location), 'factory signature request used wrong site message')
                    same({k: signed['response'][k] for k in ('spends', 'outputs')},
                         {k: actual['opening'][k] for k in ('spends', 'outputs')}, 'factory opening assignment did not flow to exact receipt')
                    test = load(root / 'commitment-openings' / f'{source}.json')
                    same(test['effect'], signed['response']['effect'], 'fixture opening replay changed original effect bytes')
                    plan, _, _ = native_plan(raw, actual, profile_pin)
                    fixture_proof_openings(test, plan['bundle'], actual['opening'], old, actual['destinations'])
            if name == REPEAT:
                wanted = [s['nf']['wire'] for s in spans['spends']]
                same([o['cmu']['wire'] for o in spans['outputs']],
                     [o['cmu']['wire'] for o in expected[NEXT]['spans']['outputs']], 'genuine repeated commitment bytes')
                need(spans['transactionSha256'] != expected[NEXT]['spans']['transactionSha256'],
                     'repeated commitments were copied from the same original transaction')
                same([history.nullifiers[n][0] for n in wanted], [605, 605], 'repeat not a fresh-vs-old-anchor separator')
                need(all(actual['anchorCut'] < history.nullifiers[n][0] for n in wanted), 'old anchor is not older than repeated insertion')
                result[name] = dict(header=header(raw).hex(), disposition='repeated in complete current prefix')
                continue
            history = deepcopy(history)
            history.append(raw, height)
            mmr, pools = modern_history(mmr, pools, raw, height, oracle)
            child = history.tree(oracle, height).observe()
            same_tree(pools['sapling'], child)
            balance = balance_before - sum(t['balance'] for t in rows)
            same((actual['reserve'], actual['saplingBalance'], actual['mmr'], actual['sapling']),
                 (reserve_after, balance, mmr.cache(), pools['sapling']), 'independent installed state/economic expectation')
            states[name] = (history, mmr, pools, reserve_after, balance)
            anchors[name] = register_sapling_root(anchors[parent], pools)
            result[name] = dict(header=header(raw).hex(), disposition='genuine original, independently reconstructed')
    if not v4:
        same(result[SUFFIX]['header'] == result[HISTORICAL]['header'], False, 'same-height branch omitted')
        same(states[HEALTHY][2]['sapling']['root'], states[NEXT][2]['sapling']['root'], 'repeated root omitted')
    return result, orig, states, anchors


def compare_worker(root, lane, history, anchors, *, generation_control=False):
    launch = load(lane / 'launch.json')
    same(load(lane / 'exit.json'), {'exit': 0}, 'worker execution not complete')
    same(launch['inputSeals'], input_seals(root), 'worker original input seals')
    requests = iter(lines(lane / 'requests.jsonl'))
    replies = iter(lines(lane / 'stdout.jsonl'))
    def exchange(q=None):
        if q is not None:
            same(next(requests), q, 'transport used foreign block, predecessor or command')
        return next(replies)
    schedule(root, exchange, late=launch['late'], primary=history, anchors=anchors, generation_control=generation_control)
    same((next(requests, None), next(replies, None)), (None, None), 'surplus selection command/reply')
    return dict(binary=launch['worker'], revision=launch['revision'], lateComparison=launch['late'])


def challenges(root, states):
    """Semantic controls of this reader (not claims that a worker was attacked)."""
    expected = load(root / 'expected.json')
    if V4 in expected:
        return []
    observations = []
    unsupported = load(root / 'controls' / 'a431-profile.json')['consensus']['activations']
    same((unsupported['nu7'], unsupported['nu8']), (430, 431), 'earliest invalid A431 test profile')
    need('NU7 activation height is outside the supported domain' in
         (root / 'controls' / 'a431-loader.stderr').read_text(), 'missing actual A431 deployment refusal')
    observations.append(dict(challenge='unsupported A431 deployment', reached='native profile loader rejected the NU7 schedule; not block rejection'))
    with Trees(transcript=load(root / 'compressions.json')) as oracle:
        current = states[SUFFIX][0]
        v = expected[FIRST]
        def stopped(label, check, classification):
            try:
                check()
            except ValueError as exc:
                need(classification in str(exc), f'{label} died at unrelated boundary: {exc}')
                observations.append(dict(challenge=label, reached=str(exc)))
            else:
                raise ValueError(f'{label} escaped semantic comparison')
        def openings(edited, src=None):
            verify_openings(oracle, current, 603, v['spans'], v['old'] if src is None else src, edited, v['destinations'])
        swapped = deepcopy(v['opening'])
        swapped['spends'][0]['index'], swapped['spends'][1]['index'] = swapped['spends'][1]['index'], swapped['spends'][0]['index']
        stopped('swap extracted rows with indices repaired', lambda: openings(swapped), 'source nullifier PRF equation')
        foreign = deepcopy(v['old'])
        foreign[0]['transactionSha256'] = '00' * 32
        stopped('repair creator coordinates onto different bytes', lambda: openings(v['opening'], foreign), 'wrong creator occurrence')
        wrong_path = deepcopy(v['opening'])
        old_sibling = wrong_path['spends'][0]['siblings'][0]
        wrong_path['spends'][0]['siblings'][0] = ('00' * 32 if old_sibling != '00' * 32 else '01' + '00' * 31)
        stopped('nonzero spend cannot use a different path sibling', lambda: openings(wrong_path), 'witness sibling is not from selected cut')
        wrong_opening = deepcopy(v['opening'])
        rseed = wrong_opening['outputs'][0]['opening']['randomness']
        wrong_opening['outputs'][0]['opening']['randomness'] = ('00' * 32 if rseed != '00' * 32 else 'ff' * 32)
        stopped('same creator commitment does not certify a substituted opening', lambda: openings(wrong_opening),
                'fixture note commitment equation')
        stopped('reverse accepted suffix', lambda: deepcopy(states['h602'][0]).append(raw_case(root, FIRST), 603), 'wrong chronological suffix')
        profile = sha((root / 'profile.json').read_bytes())
        plan, derived, _ = native_plan(raw_case(root, FIRST), v, profile)
        native = next(r for r in lines(root / 'native.jsonl') if r['request']['scope']['case'] == v['sourceSha256'])
        compare_native(native['request'], native['response'], plan, derived)
        wrong_message = deepcopy(native['response'])
        wrong_message['calls'][1]['args']['message'] = plan['calls'][3]['args']['message']
        need(wrong_message['calls'][1] != plan['calls'][1], 'nonseparating source signature messages')
        stopped('substitute local-index message', lambda: compare_native(native['request'], wrong_message, plan, derived),
                'native source-bound proof and signature call inventory')
        omit_binding = native['response'] | {'calls': native['response']['calls'][:-1]}
        stopped('omit binding from receipt inventory', lambda: compare_native(native['request'], omit_binding, plan, derived),
                'native source-bound proof and signature call inventory')
        mismatch = (root / 'controls' / 'different-zero-proof-anchor.raw').read_bytes()
        same(mismatch[4:36], raw_case(root, NEXT)[4:36], 'alternate zero proof is not on the same parent')
        selected_tx = original_rows(mismatch, 605)[1]
        different = load(root / 'controls' / 'different-zero-proof-anchor.json')
        negative = dict(v, spans=selected_tx, sourceSha256=sha(mismatch), height=605)
        nplan, nd, nscope = native_plan(mismatch, negative, profile)
        same(different['request']['scope'], nscope, 'negative native request owner')
        same(different['request']['bundle'], nplan['bundle'], 'negative original Sapling bundle')
        zero_spec, = [w for s, w in zip(expected[NEXT]['old'], expected[NEXT]['opening']['spends'], strict=True) if s.get('zero')]
        i = zero_spec['index']
        compare_native(different['request'], different['response'], nplan, nd, rejected=('spendProof', i))
        positive = expected[NEXT]['spans']['spends'][i]
        same(selected_tx['spends'][i]['anchor'], positive['anchor'], 'negative moved the declared public anchor')
        same(selected_tx['spends'][i]['nf'], positive['nf'], 'negative changed the zero note or position')
        need(selected_tx['spends'][i]['proof']['wire'] != positive['proof']['wire'], 'zero proof control did not separate proof operands')
        observations.append(dict(challenge='zero-value proof constructed for a different public anchor',
                                 reached=f'native rejected Spend proof {i}; other calls accepted'))
        # Compile and execute a coupled weakened freshness consumer over the
        # same signed original. The correct result is not inferred from a hash
        # or from an unrelated elaboration/transport failure.
        scope = {}
        code = 'def eligible(inventory, nfs, cut):\n    return all(n not in inventory or inventory[n][0] > cut for n in nfs)\n'
        exec(compile(code, '<omitted-current-prefix>', 'exec'), scope)
        spent = states[NEXT][0].nullifiers
        nfs = [s['nf']['wire'] for s in expected[REPEAT]['spans']['spends']]
        anchor = expected[REPEAT]['anchorCut']
        need(scope['eligible'](spent, nfs, anchor) and any(nf in spent for nf in nfs), 'prefix mutation failed to distinguish the signed repeated spend')
        observations.append(dict(challenge='compiled weakened freshness consumer', reached='old-anchor-only accepts a current-prefix repeat'))
        # Two equal CMUs remain different events in the purely structural
        # selector; neither a collision nor an accepted-block claim is made.
        model = deepcopy(current)
        a, b = [v['position'] for v in expected[FIRST]['old']]
        model.outputs[b]['cmu'] = model.outputs[a]['cmu']
        same(model.select(a, None)['cmu'], model.select(b, None)['cmu'], 'equal-leaf model setup')
        stopped('equal CMU / wrong coordinate (model only)', lambda: model.select(a, model.select(b, None)), 'wrong creator occurrence')
    return observations


def file_seal(root):
    return {p.relative_to(root).as_posix(): dict(sha256=sha(p.read_bytes()), bytes=p.stat().st_size)
            for p in sorted(root.rglob('*')) if p.is_file() and p != root / 'seal.json' and '__pycache__' not in p.parts}


def freeze(root):
    """Copy the reader's imported local closure, preserve the issuer's source."""
    tools = ROOT / 'tools'
    tool_files = {Path(m.__file__).resolve() for m in list(sys.modules.values()) if getattr(m, '__file__', None)}
    tool_files |= {Path(__file__).resolve(), tools / 'nu8_sapling_lifecycle_factory.rs',
                   tools / 'nu8_sapling_lifecycle_rehash_control.py', tools / 'nu8_sapling_lifecycle_build.sh',
                   tools / 'nu8_transport_exchange.py'}
    for p in sorted(p for p in tool_files if p.is_relative_to(tools)):
        dest = root / p.relative_to(ROOT)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, dest)
    for rel in ('crates/bonsai-native/Cargo.lock', 'crates/offline-native/Cargo.lock', 'crates/shielded-native/Cargo.lock'):
        dest = root / rel
        if not dest.exists():
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, dest)
    save(root / 'seal.json', file_seal(root))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('packet', type=Path)
    p.add_argument('--seal', action='store_true')
    p.add_argument('--fixture-only', action='store_true', help='read original fixtures and primitive controls only; no worker claim')
    args = p.parse_args()
    root = args.packet.resolve()
    if not args.seal:
        same(file_seal(root), load(root / 'seal.json'), 'missing, foreign or damaged evidence file')
    source, history, states, anchors = semantics(root)
    mutation = challenges(root, states)
    primitive = native_checks(root, root / 'native.jsonl')
    executions = []
    if not args.fixture_only:
        directories = sorted(p for p in root.glob('worker-*') if p.is_dir())
        need(bool(directories), 'no integrated selection worker execution; use --fixture-only for weaker claim')
        executions = [compare_worker(root, lane, history, anchors) for lane in directories]
        need(any(not x['lateComparison'] for x in executions), 'required production selection execution absent')
        if V4 not in source:
            need(any(x['lateComparison'] for x in executions), 'required late replacement control absent')
            control = root / 'generation-control'
            same(load(control / 'launch.json'), load(root / 'worker-production' / 'launch.json'),
                 'live generation control did not use the unmodified production launch')
            actual = compare_worker(root, control, history, anchors, generation_control=True)
            mutation.append(dict(challenge='live saved-ticket generation mismatch',
                                 reached='production selector refused the still-saved ticket without validation or publication',
                                 execution=actual))
    if args.seal:
        freeze(root)
    print(json.dumps(dict(status='read', source=source, native=primitive, worker=executions, challenges=mutation), sort_keys=True))


if __name__ == '__main__':
    main()
