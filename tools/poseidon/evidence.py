#!/usr/bin/env python3
"""Prepare controlled-only original byte inputs and reconsume the Poseidon qualification."""

import argparse
from dataclasses import asdict
import json
from pathlib import Path

from poseidon import lifecycle, reference as ref
from review_transport import digest, load
from utxo_provenance_reference import read_original
from v5_cases import parse_v5
from v6_reference import parse_v6
import zip244_reference as v5
import zip229_reference as v6

need = ref.need
HEIGHTS = (422, 424, 426)
OWNERS = ((422, 'orchard'), (424, 'orchard'), (424, 'ironwood'), (426, 'ironwood'))
LINKS = (('orchard', 422, 0, 424, 0, 26041667), ('ironwood', 424, 0, 426, 0, 17351111))
STEPS = (*(f'candidate-{height}' for height in HEIGHTS), *lifecycle.FORK,
         'orchard-funded-fork', 'ironwood-funded-fork')
ACTION_FIELDS = {'nullifier': 'nullifier', 'rk': 'rk', 'cv': 'cv', 'cmx': 'cmx',
                 'ephemeralKey': 'ephemeral_key', 'spendAuthSig': 'spend_auth_sig'}
CIPHERTEXT_FIELDS = {'encryptedCiphertext': 'encrypted_ciphertext', 'outCiphertext': 'out_ciphertext'}


def put(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + '\n')


def rows(path):
    with path.open() as stream:
        return [json.loads(row) for row in stream]


def bundle_context(root, height, pool):
    raw = (root / f'{height:010}.raw').read_bytes()
    block = read_original(raw)
    t = block.transactions[1]
    need(not t.inputs and t.version in (5, 6), 'selected transaction domain (shielded digest with no prevouts)')
    mod = v5 if t.version == 5 else v6
    tx = mod.parse(raw, *t.interval)
    need(tx.stop == t.interval[1], 'transaction interval')
    fields = ('actions', 'flags', 'value_balance', 'anchor', 'proof', 'binding_sig')
    comp = ({k: getattr(tx, 'orchard_' + k) for k in fields} if mod is v5 and pool == 'orchard'
            else asdict(getattr(tx, pool)))
    action = lambda a: {k: v.hex() for k, v in (a.items() if isinstance(a, dict) else asdict(a).items())}
    component = {k: [action(a) for a in v] if k == 'actions' else v.hex() for k, v in comp.items()}
    signing = dict(target='shielded', inputIndex=None, hashType=None, previousOutputs=[])
    msg = mod.signature_tree(tx, signing)['digest']
    return (block.record(height) | dict(transactionId=t.txid, transactionInterval=list(t.interval)), raw,
            dict(height=height, tx=1, pool=pool, message=msg, component=component))


def source_material(root):
    contexts = {(h, p): bundle_context(root, h, p) for h, p in OWNERS}
    proofs = [contexts[owner][2] for owner in OWNERS]
    openings = []
    for pool, ch, ci, sh, si, _ in LINKS:
        creator = contexts[ch, pool][2]['component']['actions'][ci]
        spender = contexts[sh, pool][2]['component']['actions'][si]
        openings.append(dict(case=f'{pool}-{ch}-{sh}', pool=pool, creator=creator, spender=spender))
    return contexts, proofs, openings


def prepare(route, out):
    out.mkdir(exist_ok=True)
    put(out / 'lifecycle-state.json', lifecycle.retain(route, out))
    selected = {row['step']: row['evidence'] for row in rows(route / 'observed/lifecycle.jsonl')
                if row['step'] in STEPS}
    need(set(selected) == set(STEPS), 'retained route slice coverage')
    put(out / 'lifecycle-slice.json', selected)
    launch = load(route / 'observed/launch.json')
    put(out / 'producer.json', {k: launch[k] for k in ('architecture', 'profile', 'executables', 'schema', 'sourcePin')}
        | {'originalLaunchSha256': digest(route / 'observed/launch.json'),
           'originalLifecycleSha256': digest(route / 'observed/lifecycle.jsonl'),
           'scope': 'unaltered selected records under original producer identity'})
    _, proofs, openings = source_material(out)
    put(out / 'proof-input.json', proofs)
    put(out / 'opening-input.json', openings)


def checked_source(route, slice_, contexts, openings, results):
    need(set(slice_) == set(STEPS), 'original slice families')
    for height in HEIGHTS:
        route.candidate(height, slice_[f'candidate-{height}'])
    for step in lifecycle.FORK:
        route.fork(step, slice_[step], slice_['candidate-424']['actions'])
    locations = {}
    for (height, pool), (block, raw, request) in contexts.items():
        evidence = slice_[f'candidate-{height}']
        rows_ = [item for item in evidence['actions'] if item['pool'] == pool]
        component = request['component']
        need(len(rows_) == len(component['actions']), 'accepted indexed bundle count')
        balance = int.from_bytes(bytes.fromhex(component['value_balance']), 'little', signed=True)
        start, stop = block['transactionInterval']
        if height not in locations:
            version = int.from_bytes(raw[start:start+4], 'little') & 0x7fffffff
            positions = (parse_v5 if version == 5 else parse_v6)(raw, start, stop)
            need(positions['stop'] == stop, 'original positioned transaction span')
            locations[height] = positions
        positioned = locations[height][pool]['actions']
        for i, (row, action, original) in enumerate(zip(rows_, component['actions'], positioned, strict=True)):
            source = block | dict(transactionIndex=1, actionIndex=i, nullifier=action['nullifier'],
                                  commitment=action['cmx'])
            need(row['source'] == source and row['revision'] == 'postNu63', 'original Action source association')
            spans = {key: original[key]['location'] for key in ACTION_FIELDS if key != 'spendAuthSig'}
            spans.update(ordinal=original['index'], action=original['location'],
                         signature=original['spendAuthSig']['location'])
            need(row['sourceSpans'] == spans and spans['ordinal'] == i and
                 all(original[key]['wireHex'] == action[field]
                     for fields in (ACTION_FIELDS, CIPHERTEXT_FIELDS) for key, field in fields.items()),
                 'exact original Action span, fields and separate authorization signature')
            need(row['anchor'] == component['anchor'] and
                 row['flags'] == int(component['flags'], 16) and row['bundleBalance'] == balance,
                 'original bundle ordinal, anchor, flags or signed value')
            need(row['spendAuth'] == dict(message=request['message'], rk=action['rk'],
                 signature=action['spend_auth_sig']), 'original SpendAuth and common digest')
    for link, request, observed in zip(LINKS, openings, results, strict=True):
        pool, ch, ci, sh, si, amount = link
        need(observed['case'] == request['case'] and observed['rho'] == request['creator']['nullifier'] and
             observed['value'] == request['spender']['nullifier'] and observed['noteAmount'] == amount,
             'controlled SDK output is not the selected old note and source nullifier')
        pos = ref.point(observed['cm'])
        need(pos is not None and ref.encode(pos[0]) == request['creator']['cmx'], 'full commitment extraction')
        evidence = slice_[f'{pool}-funded-fork']
        created = [row for row in slice_[f'candidate-{ch}']['actions'] if row['pool'] == pool][ci]
        selected = [row for row in slice_[f'candidate-{sh}']['actions'] if row['pool'] == pool][si]
        need(evidence['created']['creator'] == created['source'] and evidence['selected'] == selected and
             evidence['created']['controlledValue'] == amount and evidence['created']['path'] == created['newPath']
             and evidence['created']['creatorRevision'] == created['revision']
             and evidence['created']['creatorBundleFlags'] == created['flags'], 'same original creator/spend indices')
        route.link(pool, ch, sh, evidence)
    return {'originalBundles': len(contexts), 'realSpends': len(LINKS), 'forkEvidence': 'scoped retained control',
            'exactCandidateActions': sum(len(slice_[f'candidate-{h}']['actions']) for h in HEIGHTS),
            'exactForkIntervals': sum(len(slice_[s]['routes']) for s in lifecycle.FORK),
            'retiredPublicationRefusals': len(lifecycle.STALE)}


def arithmetic(root, tables, k):
    results = load(root / 'sdk-openings.json')
    # Every fixture operation is also checked after rebinding one witness field to the *other* Action.
    data = ref.cases(tables, k)
    for opening in results:
        data.append({**opening, 'op': 'derive'})
    for field in ('nk', 'rho', 'psi', 'cm'):
        data.append({**results[0], 'op': 'derive', 'case': 'wrong-source-' + field, field: results[1][field]})
    return data


def check(root):
    tables = ref.table(root / 'poseidonperm_x5_pallas_3.sage')
    k = ref.base()
    audit = ref.audit_tables(root / 'Constants.lean', root / 'sdk-fp.rs', tables,
                             load(root / 'sdk-parameters.json'), k)
    contexts, proofs, openings = source_material(root)
    need(load(root / 'proof-input.json') == proofs and load(root / 'opening-input.json') == openings,
         'native requests not regenerated from exact raw originals')
    verified = [dict(height=s['height'], tx=s['tx'], pool=s['pool'], message=s['message'], proof=True,
                spends=[True] * len(s['component']['actions']), binding=True,
                nullifiers=[a['nullifier'] for a in s['component']['actions']]) for s in proofs]
    need(load(root / 'sdk-verified.json') == verified, 'proof, exact public nullifiers or authorization')
    source = checked_source(lifecycle.Route(root), load(root / 'lifecycle-slice.json'),
                            contexts, openings, load(root / 'sdk-openings.json'))
    operations = arithmetic(root, tables, k)
    need(operations == load(root / 'arithmetic-input.json'), 'independent arithmetic inventory')
    expected = [dict(case=s['case'], value=ref.expected(s, tables, k)) for s in operations]
    want = {x['case']: x['value'] for x in expected}
    need(len(want) == len(operations), 'ambiguous case label')
    for s in operations:
        if s['case'].startswith('wrong-source'):
            need(want[s['case']] not in (None, want['orchard-422-424']),
                 'wrong same-witness association was not distinguished')
    for s in load(root / 'sdk-openings.json'):
        need(want[s['case']] == s['value'], 'genuine nullifier disagreement')
    for implementation in ('sdk-arithmetic', 'lean-interpreted', 'lean-compiled'):
        need(load(root / f'{implementation}.json') == expected, implementation + ' operation results')
    _, trace = ref.permute((1, 2, ref.CAPACITY), tables)
    expected_trace = {str(cut): list(words) for cut, words in trace.items()}
    for name in ('lean-rounds', 'lean-rounds-compiled'):
        need(load(root / f'{name}.json') == expected_trace, 'ungrouped intermediate projection: ' + name)
    controls = ref.controls(tables, k)
    need(controls == load(root / 'controls.json'), 'expected separating controls')
    return {'table': audit, 'source': source, 'arithmetic': len(operations), 'intermediateStates': len(trace),
            'referenceCountermodels': len(controls), 'sourceControls': 4}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('prepare', 'arithmetic', 'check'))
    parser.add_argument('out', type=Path)
    parser.add_argument('--route', type=Path)
    args = parser.parse_args()
    if args.mode == 'prepare':
        prepare(args.route, args.out)
    elif args.mode == 'arithmetic':
        tables = ref.table(args.out / 'poseidonperm_x5_pallas_3.sage')
        k = ref.base()
        put(args.out / 'arithmetic-input.json', arithmetic(args.out, tables, k))
        put(args.out / 'controls.json', ref.controls(tables, k))
    else:
        print(json.dumps(check(args.out), sort_keys=True))


if __name__ == '__main__':
    main()
