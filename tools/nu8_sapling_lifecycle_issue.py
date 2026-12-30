#!/usr/bin/env python3
"""Issue new signed Sapling lifecycle candidates; retain original historical bytes.

This never labels mining, decryption or proving as acceptance. Execution and
readback are separate. Factory inputs and recovered fixture openings are never
sent to a production validator.
"""
import argparse
from collections import deque
from copy import deepcopy
from itertools import chain, islice
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import nu8_acceptance_projection as projection
from nu8_header_provider import verify
from nu8_funded_prefix_mine import retarget
from nu8_sapling_lifecycle_reference import (SaplingHistory, creator_payload, header, need, opening, original_blocks,
    original_rows, reverse, same, sha, wire, witness_path)
import nu8_shielded_fixtures as shielded
import nu8_suffix as suffix
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource
from v7_authorization_reference import inventory
from v7_state_tree_reference import Trees
import v7_reference
from v7_transparent_cases import legacy
import zip229_reference
import zip244_reference

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools' / 'redpallas'))
from nu8_inputs import request as auth_request
from nu8_route_inputs import program

BRANCH = projection.BRANCH
EPOCH = HistoryEpoch(3, BRANCH)
BASELINE_CASES = ('h600', 'h601', 'h602')
HISTORICAL = 'h603-v7'
SUFFIX = 'h603-v6-creator'
FIRST = 'h604-v7-creator'
NEXT = 'h605-v7-continuation'
REPEAT = 'h606-repeat-nullifier'
HEALTHY = 'h606-healthy'
V4 = 'v7-spend-v4'
MAX = 1_250_000_000
DIRECT_SEED = 0xf4
DIRECT_POSITION = 120


def load(p):
    return json.loads(p.read_bytes())


def save(p, v):
    p.write_bytes(wire(v))


def cut(profile, previous, height, activation):
    return dict(profile=profile, revision=v7_reference.SOURCE, activation=str(activation), maxSubsidy=str(MAX),
                parentId=header(previous).hex(), parent=str(height - 1), height=str(height))


def modern_history(mmr, pools, raw, height, oracle):
    effects, counts = projection._note_effects(projection._parsed(raw))
    updated = {p: oracle.append(p, pools[p], effects[p]['leaves']) for p in projection.POOLS}
    roots = tuple(bytes.fromhex(updated[p]['root']) for p in projection.POOLS)
    leaf = HistorySource(header(raw), raw[100:108], tuple(counts), (0, 0)).leaf(height, roots, EPOCH)
    return mmr.append(leaf), updated


def previous_state(path):
    raw = load(path)
    return raw['state']['snapshot'][0]['state']


def same_tree(expected, actual):
    same(expected, dict(root=reverse(actual.root), frontier=actual.frontier, count=actual.count), 'full ordered Sapling tree')


def selector(origin):
    return {k: origin[k] for k in ('height', 'ordinal', 'index', 'format', 'block', 'sourceSha256', 'txSpan', 'transactionSha256', 'position')}


def selected(origin, seed, value):
    return selector(origin) | dict(seed=seed, value=value, zip212='on') | creator_payload(origin)


def signer_messages(version, tx, coinbase, where):
    if version == 7:
        plan, = [p for p in inventory(auth_request([coinbase, tx], where, None), 1) if p['pool'] == 'sapling']
        return [r['args']['message'] for r in plan['calls'] if r['args']['kind'] == 'signature']
    parser = zip244_reference if version == 5 else zip229_reference
    parsed = parser.parse(tx)
    site = dict(target='shielded', inputIndex=None, hashType=None, previousOutputs=[])
    digest = parser.signature_tree(parsed, site)['digest']
    # The proof factory accepts one digest per row even for common-message formats.
    return [digest] * (len(parsed.sapling_spends) + 1)


def make_tx(version, height, fee, data, *, allow_zero_transparent=False):
    balance = data['balance']
    need(balance >= fee, 'fixture withdrawal cannot cover its fee')
    output = [legacy(balance - fee, b'\x51')] if balance > fee else []
    if version == 7:
        effects, auths = [('2', '0', data['effect'])], [('2', '0', data['auth'])]
        deltas = [('2', '0', str(balance))] if balance else []
        if allow_zero_transparent and not output and not fee:
            from v7_transparent_cases import envelope
            raw = bytearray(envelope(extra_effects=effects, extra_auths=auths, extra_deltas=deltas))
            raw[8:12] = BRANCH.to_bytes(4, 'little')
            return bytes(raw)
        return suffix.v7_transaction(BRANCH, legacy_outputs=output, fee=fee,
                                     effects=effects, auths=auths, deltas=deltas)
    raw = suffix.old_transaction(version, BRANCH, height, [], output)
    tail = 4 if version == 6 else 3
    same(raw[-tail:], bytes(tail), 'old empty bundle suffix')
    return raw[:-tail] + shielded.legacy_bundle('sapling', data) + bytes(tail - 2)


def subsidy(profile, height, reserve, fee, version=7):
    if height >= 600:
        p = suffix.configured_economics(height, MAX, reserve, [fee], [])
        claim = p['subsidy'] + p['minerFees']
        if version != 7:
            return suffix.old_coinbase(version, BRANCH, height, [legacy(claim, b'\x51')]), p['reserve']
        return suffix.v7_coinbase(BRANCH, height, p['subsidy'], [], [legacy(claim, b'\x51')],
                                  claimed_fees=fee, mandatory_fees=p['mandatoryFees']), p['reserve']
    scheduled, additional, locks = projection.subsidy_terms(profile['consensus'], height, reserve)
    locked = [(i, n) for i, n in enumerate(locks) if n]
    mandatory = 6 * fee // 10
    amount = scheduled + additional
    claim = amount + fee - mandatory - sum(locks)
    return suffix.v7_coinbase(BRANCH, height, amount, locked, [legacy(claim, b'\x51')],
                              claimed_fees=fee, mandatory_fees=mandatory), reserve - additional + mandatory


def candidate(previous, transactions, prev_history, location, time_bits):
    hdr = previous[:4] + header(previous) + bytes(64) + time_bits + bytes(32) + b'\xfd\x40\x05' + bytes(1344)
    raw, _ = suffix.block_candidate(hdr, transactions, prev_history, BRANCH, location)
    return raw


def mine(a, name, raw):
    cmd = [str(a.miner), raw[:140].hex(), '2']
    call = subprocess.run(cmd, capture_output=True, timeout=160)
    with (a.out / 'mining.jsonl').open('ab') as tape:
        tape.write(wire(dict(case=name, argv=cmd, exit=call.returncode,
                             stdout=call.stdout.decode(), stderr=call.stderr.decode())))
    call.check_returncode()
    mined = bytes.fromhex(call.stdout.decode().strip())
    same(mined[:108], raw[:108], 'miner changed candidate fields')
    need(len(mined) == 1487 and verify(mined, 200, 9), 'invalid original Equihash proof')
    return mined + raw[1487:]


def factory_input(history, anchor_cut, spends, *, name=None, outputs=()):
    leaves = [o['cmu']['wire'] for o in history.outputs[:history.cuts[anchor_cut]]]
    result = dict(leaves=leaves, spends=spends)
    if name is not None:
        result.update(outputs=[dict(seed=s, value=v) for s, v in outputs], proverSeed=sha(name.encode()))
    return result


def prove(a, name, history, spend_specs, outputs, arrangements, *, allow_zero_transparent=False):
    primary, *alternate = arrangements
    directory = a.out / 'factory'
    directory.mkdir(exist_ok=True)
    save(directory / f'{name}.json', factory_input(history, primary['anchorCut'], spend_specs, name=name, outputs=outputs))
    with (directory / f'{name}.stderr').open('wb') as err, (directory / f'{name}.jsonl').open('wb') as tape:
        with subprocess.Popen([str(a.factory), str(directory / f'{name}.json')], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=err, env=a.prover_env) as proc:
            def call(messages):
                request = dict(messages=messages)
                proc.stdin.write(wire(request))
                proc.stdin.flush()
                reply = proc.stdout.readline()
                need(bool(reply), f'{name}: prover closed stdout')
                answer = json.loads(reply)
                tape.write(wire(dict(request=request, response=answer)))
                return answer
            unsigned = call([])
            balance = sum(s['value'] for s in spend_specs) - sum(v for _, v in outputs)
            same(unsigned['balance'], balance, 'old notes less output notes')

            def sign(v):
                version, height, fee = (v[k] for k in ('version', 'height', 'fee'))
                cb, where = v['cb'], v['where']
                messages = signer_messages(version, make_tx(version, height, fee, unsigned,
                                           allow_zero_transparent=allow_zero_transparent), cb, where)
                signed = call(messages)
                same({k: signed[k] for k in ('effect', 'balance', 'spends', 'outputs')},
                     {k: unsigned[k] for k in ('effect', 'balance', 'spends', 'outputs')}, 'signing changed proved rows')
                tx = make_tx(version, height, fee, signed, allow_zero_transparent=allow_zero_transparent)
                same(signer_messages(version, tx, cb, where), messages, 'signed source changed its messages')
                return tx, signed

            answer = [sign(primary), *(sign(v) for v in alternate)]
            proc.stdin.close()
            same(proc.wait(timeout=10), 0, 'factory exit')
    return answer


def verify_openings(oracle, history, anchor_cut, selected_tx, specs, openings, destinations):
    tree = history.tree(oracle, anchor_cut)
    anchor = reverse(tree.observe().root)
    spends = selected_tx['spends']
    outputs = selected_tx['outputs']
    same(len(openings['spends']), len(spends), 'complete indexed spends')
    same(len(openings['outputs']), len(outputs), 'complete indexed outputs')
    same(sorted(w['index'] for w in openings['spends']), list(range(len(spends))), 'Spend witness assignment permutation')
    same(sorted(w['index'] for w in openings['outputs']), list(range(len(outputs))), 'Output witness assignment permutation')
    for spec, w in zip(specs, openings['spends'], strict=True):
        spend = spends[w['index']]
        same(spend['anchor']['wire'], anchor, 'spend uses selected eligible anchor')
        ow, pos = w['opening'], w['position']
        same(ow['value'], spec['value'], 'selected old value')
        if not spec.get('zero'):
            need(pos < history.cuts[anchor_cut], 'creator is outside eligible cut')
            origin = history.select(pos, spec)
            same(ow['cmu'], origin['cmu']['wire'], 'selected original creator commitment')
        same(spend['nf']['wire'], opening(ow, spec['seed'], pos), 'source nullifier PRF equation')
        witness_path(oracle, tree, w['siblings'], pos, ow['cmu'], ow['value'], anchor)
    for (seed, value), w in zip(destinations, openings['outputs'], strict=True):
        ow = w['opening']
        same(ow['value'], value, 'selected output value')
        same(outputs[w['index']]['cmu']['wire'], ow['cmu'], 'selected output commitment')
        opening(ow, seed)
    same(selected_tx['balance'], sum(s['value'] for s in specs) - sum(v for _, v in destinations), 'same-occurrence Sapling balance')


def make_arrangement(profile, parent, height, activation, fee, version, reserve, anchor_cut):
    cb, new_reserve = subsidy(profile, height, reserve, fee, version)
    where = cut(sha(profile['bytes']), parent, height, activation)
    return dict(height=height, fee=fee, version=version, anchorCut=anchor_cut, cb=cb, where=where, reserve=new_reserve)


def time_bits(raw):
    return int.from_bytes(raw[100:104], 'little'), int.from_bytes(raw[104:108], 'little')


def save_case(a, name, previous, parent_history, v, txs, headers):
    timestamp = time_bits(previous)[0] + 75
    bits = retarget(list(headers), int(a.profile['consensus']['pow']['powLimit'], 16))
    raw = candidate(previous, txs, parent_history, v['where'], timestamp.to_bytes(4, 'little') + bits.to_bytes(4, 'little'))
    original = mine(a, name, raw)
    (a.out / f'{name}.raw').write_bytes(original)
    return original


def issue_payment(a, name, history, spends, destinations, arrange, parent, mmr, headers):
    if a.reuse_suffix is None or not (a.reuse_suffix / f'{name}.raw').is_file():
        (tx, record), = prove(a, name, history, spends, destinations, [arrange])
        return save_case(a, name, parent, mmr.cache()['root'], arrange, [arrange['cb'], tx], headers), record
    prior = a.reuse_suffix
    raw = (prior / f'{name}.raw').read_bytes()
    line, signed = [json.loads(row) for row in (prior / 'factory' / f'{name}.jsonl').read_bytes().splitlines()]
    same(line['request'], {'messages': []}, 'unsigned fixture exchange')
    record = signed['response']
    version, height, fee = (arrange[k] for k in ('version', 'height', 'fee'))
    tx = make_tx(version, height, fee, record)
    same(signed['request']['messages'], signer_messages(version, tx, arrange['cb'], arrange['where']), 'reused original signature sites')
    same(time_bits(raw)[1], retarget(list(headers), int(a.profile['consensus']['pow']['powLimit'], 16)), 'reused suffix target')
    rebuilt = candidate(parent, [arrange['cb'], tx], mmr.cache()['root'], arrange['where'], raw[100:108])
    same((raw[:108], raw[1487:]), (rebuilt[:108], rebuilt[1487:]), 'reused original finalized candidate')
    need(verify(raw[:1487], 200, 9), 'reused suffix Equihash')
    (a.out / f'{name}.raw').write_bytes(raw)
    matching, = [l for l in (prior / 'mining.jsonl').read_bytes().splitlines(keepends=True)
                 if json.loads(l)['case'] == name]
    with (a.out / 'mining.jsonl').open('ab') as f:
        f.write(matching)
    (a.out / 'factory').mkdir(exist_ok=True)
    for ext in ('.json', '.jsonl', '.stderr'):
        entry = name + ext
        shutil.copyfile(prior / 'factory' / entry, a.out / 'factory' / entry)
    return raw, record


def copy_input(a, name):
    shutil.copyfile(a.inputs / name, a.out / name)
    return a.out / name


def issue(a):
    a.out.mkdir(parents=True, exist_ok=False)
    a.prover_env = dict(os.environ, RAYON_NUM_THREADS='2')
    for p in (*BASELINE_CASES, HISTORICAL):
        copy_input(a, p + '.raw')
    init, advances, profile_path = (copy_input(a, p) for p in ('initialize.jsonl', 'advance.jsonl', 'profile.json'))
    profile = load(profile_path) | {'bytes': profile_path.read_bytes()}
    a.profile = profile
    start = previous_state(a.h599)
    shutil.copyfile(a.h599, a.out / 'retained-h599.json')
    history = SaplingHistory()
    headers = deque(maxlen=113)
    for h, raw in enumerate(original_blocks(init, advances)):
        history.append(raw, h)
        headers.append(time_bits(raw))
    same((h, history.tip.hex()), (599, reverse(start['tip'])), 'original historical parent')
    origin = history.select(DIRECT_POSITION, None)
    same((origin['height'], origin['format'], origin['ordinal'], origin['index']), (426, 'v6', 2, 0), 'fixed historical source coordinate')
    spend = selected(origin, DIRECT_SEED, 50000)
    with Trees(a.native) as oracle:
        pools = projection._pool_trees(start)
        same_tree(pools['sapling'], history.tree(oracle, 599).observe())
        mmr = HistoryFrontier(EPOCH)
        parent = raw
        for h, name in enumerate(BASELINE_CASES, 600):
            parent = (a.out / f'{name}.raw').read_bytes()
            history.append(parent, h)
            headers.append(time_bits(parent))
            mmr, pools = modern_history(mmr, pools, parent, h, oracle)
        retained = load(a.inputs / 'reconsumed' / 'h602.json')['observed']['historical']['snapshot'][0]['state']
        same({k: mmr.cache()[k] for k in retained['history']}, retained['history'], 'reconstructed H602 history')
        same(pools, projection._pool_trees(retained), 'reconstructed H602 pools')
        base = dict(height=602, tip=header(parent).hex(), mmr=mmr.cache(), pools=pools,
                    reserve=retained['nsmValueBalance'], saplingBalance=retained['saplingValueBalance'])
        save(a.out / 'retained-h602.json', base)
        direct = (a.out / f'{HISTORICAL}.raw').read_bytes()
        direct_tx = original_rows(direct, 603)[1]
        same(direct_tx['balance'], 50000, 'existing historical V7 withdrawal')
        verification = dict(prover=program(a.factory), miner=program(a.miner), primitive=program(a.native),
                            profiles=[sha(profile['bytes'])], beforeModern=start['height'])
        save(a.out / 'programs.json', verification)
        # Preserve this untouched sibling's original note opening; do not make a new proof.
        recovery = factory_recover(a, spend, history, 599)
        old = recovery['opening']
        same(direct_tx['spends'][0]['nf']['wire'], opening(old, DIRECT_SEED, DIRECT_POSITION), 'unchanged historical spend nullifier')
        witness_path(oracle, history.tree(oracle, 599), recovery['siblings'], DIRECT_POSITION, old['cmu'], old['value'],
                     direct_tx['spends'][0]['anchor']['wire'])
        account = {}
        def add_case(name, raw, prior, arrange, parent_mmr, parent_pools, hc, before, specs, out, record):
            ht = arrange['height']
            own_tx = original_rows(raw, ht)[1]
            verify_openings(oracle, hc, arrange['anchorCut'], own_tx, specs, record, out)
            rows, child, _ = hc.append(raw, ht, oracle)
            next_mmr, next_pools = modern_history(parent_mmr, parent_pools, raw, ht, oracle)
            same_tree(next_pools['sapling'], child.observe())
            after = before - sum(t['balance'] for t in rows)
            account[name] = dict(height=ht, parent=prior, sourceSha256=sha(raw), anchorCut=arrange['anchorCut'],
                                 spans=own_tx, old=specs, destinations=out, opening=record, fee=arrange['fee'],
                                 reserve=arrange['reserve'], saplingBalance=after, mmr=next_mmr.cache(), sapling=next_pools['sapling'])
            return next_mmr, next_pools, after

        deepcopy(history).append(direct, 603)
        direct_mmr, direct_pools = modern_history(mmr, pools, direct, 603, oracle)
        account[HISTORICAL] = dict(height=603, parent='h602', sourceSha256=sha(direct), anchorCut=599, spans=direct_tx,
            old=[spend], fee=11, reserve=suffix.configured_economics(603, MAX, base['reserve'], [11], [])['reserve'],
            opening=recovery, saplingBalance=base['saplingBalance'] - 50000, mmr=direct_mmr.cache(), sapling=direct_pools['sapling'])
        ht = 603
        arr = make_arrangement(profile, parent, ht, 600, 11, 6, base['reserve'], 599)
        destinations = [(0xa2, 17000), (0xa3, 23000)]
        old_raw, record = issue_payment(a, SUFFIX, history, [spend], destinations, arr, parent, mmr, headers)
        headers.append(time_bits(old_raw))
        mmr1, pools1, balance1 = add_case(SUFFIX, old_raw, 'h602', arr, mmr, pools, history, base['saplingBalance'], [spend], destinations, record)
        seeds = [(s, v) for s, v in destinations]
        spends = [selected(history.outputs[base['pools']['sapling']['count'] + w['index']], s, v)
                  for w, (s, v) in zip(record['outputs'], seeds, strict=True)]
        arr1 = make_arrangement(profile, old_raw, 604, 600, 17, 7, arr['reserve'], 603)
        destinations = [(0xa4, 18000), (0xa5, 21000)]
        new_raw, record1 = issue_payment(a, FIRST, history, spends, destinations, arr1, old_raw, mmr1, headers)
        headers.append(time_bits(new_raw))
        mmr2, pools2, balance2 = add_case(FIRST, new_raw, SUFFIX, arr1, mmr1, pools1, history, balance1, spends, destinations, record1)
        real = selected(history.outputs[pools1['sapling']['count'] + record1['outputs'][0]['index']], 0xa4, 18000)
        spends = [real, dict(zero=True, seed=0xa6, value=0)]
        arr2 = make_arrangement(profile, new_raw, 605, 600, 19, 7, arr1['reserve'], 604)
        destinations = [(0xa7, 17000), (0xa8, 0)]
        # V7 shielded messages use the independently projected coin rows (none
        # here) and effect/auth contexts. Re-sign before assembling the next header.
        arr_repeat_signing = make_arrangement(profile, new_raw, 606, 600, 23, 7, arr2['reserve'], 604)
        (tx2, record2), (tx_repeat, repeat_record) = prove(a, NEXT, history, spends, destinations, [arr2, arr_repeat_signing])
        cont_raw = save_case(a, NEXT, new_raw, mmr2.cache()['root'], arr2, [arr2['cb'], tx2], headers)
        headers.append(time_bits(cont_raw))
        mmr3, pools3, balance3 = add_case(NEXT, cont_raw, FIRST, arr2, mmr2, pools2, history, balance2, spends, destinations, record2)
        arr_repeat = make_arrangement(profile, cont_raw, 606, 600, 23, 7, arr2['reserve'], 604)
        same(signer_messages(7, tx_repeat, arr_repeat['cb'], arr_repeat['where']),
             signer_messages(7, tx_repeat, arr_repeat_signing['cb'], arr_repeat_signing['where']), 'replay message changed with installed parent')
        repeated = save_case(a, REPEAT, cont_raw, mmr3.cache()['root'], arr_repeat, [arr_repeat['cb'], tx_repeat], headers)
        rep_tx = original_rows(repeated, 606)[1]
        verify_openings(oracle, history, 604, rep_tx, spends, repeat_record, destinations)
        same([s['nf']['wire'] for s in rep_tx['spends']], [s['nf']['wire'] for s in account[NEXT]['spans']['spends']], 'repeat aliases original nullifier preimages')
        same([s['cmu']['wire'] for s in rep_tx['outputs']], [s['cmu']['wire'] for s in account[NEXT]['spans']['outputs']], 'same proved outputs occur on different original transactions')
        account[REPEAT] = dict(height=606, parent=NEXT, sourceSha256=sha(repeated), anchorCut=604,
                               spans=rep_tx, opening=repeat_record, fee=23, old=spends, destinations=destinations)
        healthy = make_arrangement(profile, cont_raw, 606, 600, 0, 7, arr2['reserve'], 605)
        end = save_case(a, HEALTHY, cont_raw, mmr3.cache()['root'], healthy, [healthy['cb']], headers)
        history.append(end, 606)
        mmr4, pools4 = modern_history(mmr3, pools3, end, 606, oracle)
        account[HEALTHY] = dict(height=606, parent=NEXT, sourceSha256=sha(end), fee=0, reserve=healthy['reserve'],
                                saplingBalance=balance3, mmr=mmr4.cache(), sapling=pools4['sapling'])
        save(a.out / 'compressions.json', oracle.export())
    save(a.out / 'expected.json', account)


def factory_recover(a, spend, history, anchor_cut):
    path = a.out / 'recover.json'
    save(path, factory_input(history, anchor_cut, [spend]))
    cmd = [str(a.factory), str(path), '--recover-only']
    call = subprocess.run(cmd, capture_output=True, env=a.prover_env, timeout=30)
    (a.out / 'recover.stderr').write_bytes(call.stderr)
    save(a.out / 'recover.launch.json', dict(argv=cmd, exit=call.returncode))
    call.check_returncode()
    (a.out / 'recover.stdout.json').write_bytes(call.stdout)
    item, = json.loads(call.stdout)
    return item


def issue_v4(a):
    """Use one verified historical replay under one adjusted future schedule."""
    a.out.mkdir(parents=True, exist_ok=False)
    a.prover_env = dict(os.environ, RAYON_NUM_THREADS='2')
    profile_path = a.out / 'profile.json'
    if a.v4_source:
        shutil.copyfile(a.v4_profile, profile_path)
    else:
        for n in ('profile.json', 'initialize.jsonl', 'advance.jsonl', 'retained-parent.json'):
            copy_input(a, n)
    profile = load(profile_path) | {'bytes': profile_path.read_bytes()}
    a.profile = profile
    profile_pin = sha(profile['bytes'])
    consensus = profile['consensus']
    activation = consensus['activations']['nu8']
    same(consensus['activations']['nu7'] + 1, activation, 'V4-prefix deployment transition')
    if a.v4_source:
        producer_file = a.v4_source / 'fixture.json'
        producer = load(producer_file)
        start = producer['observedStates'][-1]
        originals = islice(original_blocks(a.inputs / 'initialize.jsonl', a.inputs / 'advance.jsonl'), 429)
        branch = []
        for h, row in enumerate(producer['blocks'], 429):
            file = a.v4_source / 'blocks' / f'{h:010}.raw'
            raw = file.read_bytes()
            same((row['height'], row['rawSha256'], row['blockHash']), (h, sha(raw), reverse(header(raw).hex())),
                 'V4 producer original historical occurrence')
            branch.append(raw)
        originals = chain(originals, branch)
        shutil.copyfile(producer_file, a.out / 'retained-creator-producer.json')
    else:
        start = previous_state(a.out / 'retained-parent.json')
        originals = original_blocks(a.out / 'initialize.jsonl', a.out / 'advance.jsonl')
    history = SaplingHistory()
    headers = deque(maxlen=113)
    for h, raw in enumerate(originals):
        history.append(raw, h)
        headers.append(time_bits(raw))
    same((h, history.tip.hex(), start['profileSha256']), (activation - 1, reverse(start['tip']), profile_pin),
         'V4-prefix proof uses wrong original deployment or historical parent')
    origin = history.select(124, None)
    same((origin['height'], origin['format'], origin['ordinal'], origin['index'], origin['sourceSha256']),
         (429, 'v4', 0, 2, '7540771781aa725bd0f58337e12c9c69ec28d46a4f67a2f828c9578285f56c49'),
         'not the genuine V4Cases creator selector')
    spends = [selected(origin, 0xa1, 50000)]
    destinations = [(0xa9, 49000), (0xaa, 0)]
    arrange = make_arrangement(profile, raw, activation, activation, 13, 7, start['nsmValueBalance'], 429)
    with Trees(a.native) as oracle:
        pools = projection._pool_trees(start)
        same_tree(pools['sapling'], history.tree(oracle, h).observe())
        (tx, record), = prove(a, V4, history, spends, destinations, [arrange])
        finished = save_case(a, V4, raw, start['history']['root'], arrange, [arrange['cb'], tx], headers)
        rows = original_rows(finished, activation)
        verify_openings(oracle, history, 429, rows[1], spends, record, destinations)
        same(rows[1]['spends'][0]['nf']['wire'], '85d76b6557741cb57d8869cc58b3dcca90b5ff514901d9189878ea55efe28fc4',
             'cross-package fixture nullifier')
        _, tree, _ = history.append(finished, activation, oracle)
        mmr, child_pools = modern_history(HistoryFrontier(EPOCH), pools, finished, activation, oracle)
        same_tree(child_pools['sapling'], tree.observe())
        account = dict(height=activation, parent='root', sourceSha256=sha(finished), spans=rows[1], anchorCut=429,
                       old=spends, destinations=destinations, opening=record, fee=13,
                       reserve=arrange['reserve'], saplingBalance=start['saplingValueBalance'] - rows[1]['balance'],
                       sapling=child_pools['sapling'], mmr=mmr.cache())
        save(a.out / 'compressions.json', oracle.export())
    save(a.out / 'programs.json', dict(prover=program(a.factory), miner=program(a.miner), primitive=program(a.native),
                                      profiles=[profile_pin], beforeModern=start['height']))
    save(a.out / 'expected.json', {V4: account})


def attach_v4_replay(root, native_capture):
    """Wrap the existing same-profile checked attempts; do not rewrite receipts."""
    profile = root / 'profile.json'
    profile_pin = sha(profile.read_bytes())
    original = native_capture / 'initialize.jsonl'
    init = load(original)
    same((init['consensus'], init['profileSha256']), (load(profile)['consensus'], profile_pin), 'foreign historical replay deployment')
    producer = load(root / 'retained-creator-producer.json')
    target = producer['observedStates'][-1]
    events = native_capture / 'attempts.jsonl'
    parent = header(bytes.fromhex(init['consensus']['genesis']['rawHex']))
    with events.open('rb') as f, (root / 'advance.jsonl').open('xb') as tape:
        for i, line in enumerate(f, 1):
            attempt = json.loads(line)
            raw = bytes.fromhex(attempt['request']['sourceHex'])
            tip = header(raw)
            same(raw[4:36], parent, 'historical input sequence was not the selected V4 branch')
            for receipt in attempt['finalize']['receipts']:
                job = receipt['job']
                same((job['height'], job['profileSha256'], job['blockHash'], job['rawSha256']),
                     (i, profile_pin, reverse(tip.hex()), sha(raw)), 'same-profile historical job owner')
            if i >= producer['blocks'][0]['height']:
                value = producer['blocks'][i - producer['blocks'][0]['height']]
                same((i, sha(raw), reverse(tip.hex())), (value['height'], value['rawSha256'], value['blockHash']),
                     'replay did not use original V4Cases prefix bytes')
            tape.write(wire(dict(op='advance', generation=i - 1, observe=False, blocks=[attempt])))
            parent = tip
    same((i, reverse(parent.hex())), (target['height'], target['tip']), 'historical replay extent')
    snapshot = []
    coins = []
    accepted = []
    with (native_capture / 'worker.stdout.raw').open('rb') as f:
        for line in f:
            row = json.loads(line)
            if row['outcome'] == 'accepted':
                accepted.append(row['height'])
            if row['outcome'] == 'snapshot_begin':
                snapshot = [row] if row['state']['height'] == i else []
            elif snapshot and row['outcome'] in ('snapshot_page', 'snapshot_end'):
                snapshot.append(row)
                if row.get('component') == 'utxos':
                    coins.extend(row['entries'])
                if row['outcome'] == 'snapshot_end':
                    break
    need(snapshot and snapshot[-1]['outcome'] == 'snapshot_end', 'incomplete captured historical snapshot')
    # The source of the stable snapshot is the checked history worker; the
    # fixture's Zebra observation supplies the separately measured coordinates.
    same(snapshot[0]['state'], target, 'historic reference/worker parent snapshot')
    same(accepted, list(range(1, i + 1)), 'historical worker did not accept each original')
    save(root / 'retained-parent.json', {'state': {'snapshot': snapshot,
         'maps': {'utxos': [[dict(hash=c['hash'], index=c['index']), c] for c in coins]}}})
    shutil.copyfile(original, root / 'initialize.jsonl')
    historical = root / 'historical-worker'
    historical.mkdir()
    for name in ('worker', 'indexed', 'modern'):
        for direction in ('stdin', 'stdout', 'stderr'):
            log = f'{name}.{direction}.raw'
            shutil.copyfile(native_capture / log, historical / log)
    shutil.copyfile(native_capture / 'launches.json', historical / 'launches.json')


def collect_commitment_openings(root, factory):
    out = root / 'commitment-openings'
    out.mkdir()
    records = []
    for path in sorted((root / 'factory').glob('*.json')):
        cmd = [str(factory), str(path), '--open-test-commitments']
        call = subprocess.run(cmd, capture_output=True, timeout=30)
        (out / f'{path.stem}.json').write_bytes(call.stdout)
        (out / f'{path.stem}.stderr').write_bytes(call.stderr)
        records.append(dict(argv=cmd, exit=call.returncode, inputSha256=sha(path.read_bytes())))
        call.check_returncode()
    save(out / 'launch.json', dict(factory=program(factory), calls=records))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ('inputs', 'out', 'native', 'factory', 'miner'):
        p.add_argument('--' + k, type=Path)
    p.add_argument('--open-test-commitments', type=Path, metavar='ISSUED_PACKET')
    p.add_argument('--attach-v4-replay', type=Path, metavar='HISTORICAL_CAPTURE')
    p.add_argument('--h599', type=Path)
    p.add_argument('--reuse-suffix', type=Path)
    p.add_argument('--v4', action='store_true')
    p.add_argument('--v4-source', type=Path, help='use original Zebra producer bytes; attach same-profile replay evidence later')
    p.add_argument('--v4-profile', type=Path)
    a = p.parse_args()
    if a.attach_v4_replay:
        if a.out is None:
            p.error('supply the existing A433 issued packet as --out')
        return attach_v4_replay(a.out, a.attach_v4_replay)
    if a.open_test_commitments:
        if a.factory is None:
            p.error('supply the deterministic fixture factory')
        return collect_commitment_openings(a.open_test_commitments, a.factory)
    if not all(getattr(a, k) for k in ('inputs', 'out', 'native', 'factory', 'miner')):
        p.error('issuance requires --inputs, --out, --native, --factory and --miner')
    if (a.v4_source is None) != (a.v4_profile is None):
        p.error('--v4-source and --v4-profile must be paired')
    if a.v4:
        issue_v4(a)
    elif a.h599 is not None:
        issue(a)
    else:
        p.error('supply the retained H599 observation for the A600 lane')


if __name__ == '__main__':
    main()
