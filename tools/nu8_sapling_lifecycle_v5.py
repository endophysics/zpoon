#!/usr/bin/env python3
"""Issue/run/read the distinct NU8 V5 Sapling creator → V7 spender delta.

The sealed A600 base supplies the original prefix, runtime identity and reader
helpers; this delta supplies only the two new signed blocks and their evidence.
The deterministic test openings never enter the validator transport.
"""
import argparse
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import shutil
import sys

# The corrected A600 packet seals the reader closure as well as the observations.
BASE_PIN = '43b7936aee6185a956dc856300cb02e60a65f52513418d27a0fc6e55699ea164'
BASE_ARCHIVE = 'e2e8d2a89e53b13e3fd8bba03792b7a58cce01981e8d38a1d1f65a765240fc12'
SOURCE = (1, 120, 0xf4, 50000)  # tx ordinal in the new blocks, old leaf position, seed, value
ACTIVATION = 600
BASELINE = ('h600', 'h601', 'h602')
CASES = ('h603-v5-creator', 'h604-v7-spend-v5')
DESIGN = ((5, 6, 13, ((0xb1, 19000), (0xb2, 23000))),
          (7, 7, 23, ((0xb3, 17000), (0xb4, 23000))))


def need(ok, what):
    if not ok:
        raise ValueError(what)


def same(got, wanted, what):
    need(type(got) is type(wanted) and got == wanted, what)


def load(path):
    return json.loads(path.read_bytes())


def sha(raw):
    return sha256(raw).hexdigest()


def identity(path):
    with path.open('rb') as f:
        return dict(sha256=file_digest(f, 'sha256').hexdigest(), bytes=path.stat().st_size)


def seal(path):
    return {f.relative_to(path).as_posix(): identity(f) for f in path.rglob('*')
            if f.is_file() and f != path / 'seal.json' and '__pycache__' not in f.parts}


def write(path, data):
    path.write_text(json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n')


def base_binding(base):
    same(identity(base / 'seal.json')['sha256'], BASE_PIN, 'foreign immutable A600 parent seal')
    same(seal(base), load(base / 'seal.json'), 'incomplete or altered immutable A600 parent')
    return dict(archive='nu8-sapling-cases.tar.xz', archiveSha256=BASE_ARCHIVE,
                packet='cases', sealSha256=BASE_PIN)


def operations(a):
    """Use only measured, hash-checked helpers from the immutable base."""
    from bonsai_session import Session
    from historical_nu63_evidence import HistoryFrontier
    from nu8_header_provider import verify
    import nu8_acceptance_projection as projection
    import nu8_shielded_fixtures as shielded
    import nu8_suffix as suffix
    from nu8_sapling_lifecycle_issue import (EPOCH, MAX, candidate, collect_commitment_openings, cut,
        factory_input, make_tx, modern_history, retarget, prove, save_case, selected, signer_messages,
        same_tree, subsidy, time_bits, verify_openings)
    from nu8_sapling_lifecycle_read import build_history, creator_receipt
    from nu8_sapling_lifecycle_reference import fixture_proof_openings, frame, header, original_rows, reverse, wire
    from nu8_sapling_lifecycle_worker import (anchor_registry, compare_native, lines, meta, native_plan, raw_case,
        register_sapling_root, verify_anchors, verify_attempt, verify_installed)
    from nu8_route_inputs import program
    from nu8_funded_prefix_mine import decode
    from v7_state_tree_reference import Trees

    base, out = a.base, a.out
    profile_path = base / 'profile.json'
    profile_pin = identity(profile_path)['sha256']
    profile = load(profile_path) | {'bytes': profile_path.read_bytes()}
    a.profile = profile
    base_program = load(base / 'worker-production' / 'launch.json')

    def prefix(oracle):
        history = build_history(base)
        state = load(base / 'retained-h599.json')['state']
        stat = state['snapshot'][0]['state']
        mmr, pools = HistoryFrontier(EPOCH), projection._pool_trees(stat)
        reserve, value = stat['nsmValueBalance'], stat['saplingValueBalance']
        inventory = [projection._typed_legacy(c) for _, c in state['maps']['utxos']]
        anchors = {'root': anchor_registry(state['maps']['saplingAnchors'])}
        roots = anchors['root']
        for h, n in enumerate(BASELINE, ACTIVATION):
            raw = raw_case(base, n)
            history.append(raw, h)
            mmr, pools = modern_history(mmr, pools, raw, h, oracle)
            roots = anchors[n] = register_sapling_root(roots, pools)
            inventory, frames, _, _ = projection._project_transactions(inventory, projection._parsed(raw), h)
            econ = suffix.configured_economics(h, MAX, reserve, [x[4] for x in frames], [x[5] for x in frames])
            reserve, value = econ['reserve'], value - sum(row[3][0] for row in frames)
        retained = load(base / 'retained-h602.json')
        same(dict(height=602, tip=history.tip.hex(), mmr=mmr.cache(), pools=pools, reserve=reserve, saplingBalance=value),
             retained, 'reconstructed original H602')
        return history, mmr, pools, reserve, value, inventory, anchors

    def proposed(oracle, issuing=False):
        history, mmr, pools, reserve, value, inventory, anchors = prefix(oracle)
        ordinal, position, seed, amount = SOURCE
        historical = history.select(position, None)
        same((historical['height'], historical['format'], historical['ordinal'], historical['index']),
             (426, 'v6', 2, 0), 'fixed historical funding note')
        creator_receipt(base, historical)
        specs = [selected(historical, seed, amount)]
        generated = {}
        expected = None if issuing else load(out / 'expected.json')
        if expected is not None:
            same(set(expected), set(CASES), 'missing or substituted V5 evidence role')
        for h, (name, pattern) in enumerate(zip(CASES, DESIGN, strict=True), 603):
            version, cbv, fee, destinations = pattern
            anchor_cut = 599 if version == 5 else 603
            parent = 'h602' if version == 5 else CASES[0]
            previous = history.tip_header
            cb, next_reserve = subsidy(profile, h, reserve, fee, cbv)
            arrange = dict(height=h, fee=fee, version=version, anchorCut=anchor_cut, cb=cb,
                           where=cut(profile_pin, previous, h, ACTIVATION))
            old_leaves = len(history.outputs)
            if issuing:
                (tx, record), = prove(a, name, history, specs, destinations, [arrange])
                raw = save_case(a, name, previous, mmr.cache()['root'], arrange, [cb, tx], history.recent)
            else:
                raw = raw_case(out, name)
                for spec in expected[name]['old']:
                    history.select(spec['position'], spec)
                same(expected[name]['old'], specs, 'original creator coordinate roster and fixture inputs')
                same(load(out / 'factory' / f'{name}.json'),
                     factory_input(history, anchor_cut, specs, name=name, outputs=destinations),
                     'creator factory input differs from original bytes or eligible leaves')
                unsigned, signed = list(lines(out / 'factory' / f'{name}.jsonl'))
                same(unsigned['request'], {'messages': []}, 'unsigned fixture factory input')
                record = signed['response']
                tx = make_tx(version, h, fee, record)
                same(signed['request']['messages'], signer_messages(version, tx, cb, arrange['where']),
                     'original signer site messages')
                same({k: unsigned['response'][k] for k in ('effect', 'balance', 'spends', 'outputs')},
                     {k: record[k] for k in ('effect', 'balance', 'spends', 'outputs')}, 'signing changed proved occurrences')
            same(raw[4:36], history.tip, 'wrong original parent header')
            need(verify(raw[:1487], 200, 9), 'invalid original Equihash')
            bits = time_bits(raw)[1]
            same(bits, retarget(list(history.recent), int(profile['consensus']['pow']['powLimit'], 16)),
                 'contextual PoW target')
            need(int.from_bytes(header(raw), 'little') <= decode(bits), 'header hash exceeds original PoW target')
            rebuilt = candidate(previous, [cb, tx], mmr.cache()['root'], arrange['where'], raw[100:108])
            same((raw[:108], raw[1487:]), (rebuilt[:108], rebuilt[1487:]), 'transaction/auth roots and previous chain')
            cbrow, row = original_rows(raw, h)
            same((cbrow['format'], row['format'], row['ordinal']), (f'v{cbv}', f'v{version}', ordinal),
                 'original creator/spender format and occurrence')
            need(raw != raw_case(base, 'h603-v6-creator' if version == 5 else 'h604-v7-creator'),
                 'substitute reused A600 creator/spender original')
            verify_openings(oracle, history, anchor_cut, row, specs, record, destinations)
            if version == 7:
                creator_openings = {w['index']: w['opening'] for w in generated[CASES[0]]['opening']['outputs']}
                for spec, w in zip(specs, record['spends'], strict=True):
                    same(w['opening'], creator_openings[spec['index']],
                         'fixture spender opening differs from selected V5 Output opening')
            inventory, frames, _, _ = projection._project_transactions(inventory, projection._parsed(raw), h)
            same((frames[ordinal][1], sum(x[4] for x in frames), frames[ordinal][3][0]),
                 ([], fee, row['balance']), 'typed resolver, fee and Sapling value delta')
            history.append(raw, h)
            mmr, pools = modern_history(mmr, pools, raw, h, oracle)
            same_tree(pools['sapling'], history.tree(oracle, h).observe())
            anchors[name] = register_sapling_root(anchors[parent], pools)
            value -= row['balance']
            reserve = next_reserve
            item = dict(height=h, parent=parent, sourceSha256=sha(raw), anchorCut=anchor_cut, spans=row,
                        old=specs, destinations=[list(x) for x in destinations], opening=record, fee=fee,
                        reserve=reserve, saplingBalance=value, mmr=mmr.cache(), sapling=pools['sapling'])
            if expected is not None:
                same(item, expected[name], 'original occurrence/effective state expectations')
                test = load(out / 'commitment-openings' / f'{name}.json')
                same(test['effect'], record['effect'], 'fixture opening replay changed original effect bytes')
                plan, _, _ = native_plan(raw, item, profile_pin)
                fixture_proof_openings(test, plan['bundle'], record, specs, destinations)
            generated[name] = item
            if version == 5:
                specs = [selected(history.outputs[old_leaves + w['index']], s, v)
                         for w, (s, v) in zip(record['outputs'], destinations, strict=True)]
                need(all((s['height'], s['ordinal'], s['format'], s['sourceSha256']) == (603, ordinal, 'v5', sha(raw))
                         for s in specs), 'not original V5 creator positions')
        return generated, anchors

    def native(exchange, expectations):
        for name in CASES:
            raw = raw_case(out, name)
            plan, derived, scope = native_plan(raw, expectations[name], profile_pin)
            request = dict(scope=scope, pool='sapling', revision='Sapling', bundle=plan['bundle'])
            need(all(call['accepted'] for call in plan['calls']), 'independent signature equations')
            compare_native(request, exchange(request), plan, derived)

    def schedule(exchange, expectations, anchors):
        reply = exchange()
        original = load(base / 'retained-h599.json')['state']['snapshot'][0]['state']
        same((reply['status'], reply['height'], reply['tip'], int(reply['work']), reply['issued']),
             ('checked', 599, original['tip'], int(original['chainWork']), []), 'original historical ancestry replay')
        verify_anchors(reply['state'], anchors['root'])
        history = build_history(base)
        session = reply['owner'][0]
        states, path = [reply['state']], []
        score = int(original['chainWork'])
        original_rows_by_rank = [None]

        def send(op, status, *, observe=False, **fields):
            nonlocal reply
            before = reply
            reply = exchange(dict(op=op, owner=before['owner'], observe=observe, **fields))
            same(reply['status'], status, (op, [(x.get('status'), x.get('reason')) for x in reply.get('attempts', [])]))
            same(reply['owner'][0], session, 'wrong worker session')
            if status != 'published':
                same((reply['tip'], reply['height']), (before['tip'], before['height']), 'premature publication')
            return before, reply

        def publish(ranks):
            _, plan = send('plan', 'checked')
            ticket = plan['ticket']
            same(ticket['rank'], ranks[-1], 'greatest work selected wrong chain')
            before, installed = send('publish', 'published', observe=True, ticket=ticket['owner'], budget=len(ranks))
            same(installed['progress'], len(ranks), 'full publish span')
            for i, (rank, attempt) in enumerate(zip(ranks, installed['attempts'], strict=True)):
                raw, wanted = original_rows_by_rank[rank]
                generation = before['owner'][1] + i
                verify_attempt(attempt, raw, states[rank - 1], wanted, generation, session)
                path.append([rank, session, generation, frame(raw)['receivedAt']])
            same(installed['issued'], path, 'chronological published original owner spine')
            verify_anchors(installed['state'], anchors[(*BASELINE, *CASES)[ranks[-1] - 1]])
            same(installed['state'], states[ranks[-1]], 'publish differed from checked selected state')
            same(int(installed['work']), score, 'original cumulative chain work on published branch')
            return installed

        send('policy', 'checked', limits=dict(anchor='research', retainedFrom=599, maxUndo=None))
        for i, name in enumerate((*BASELINE, *CASES), 1):
            raw = raw_case(base if name in BASELINE else out, name)
            wanted = expectations.get(name)
            original_rows_by_rank.append((raw, wanted))
            _, arrived = send('receive', 'pending', parent=i - 1, notice=frame(raw))
            same(arrived['rank'], i, 'original notice identity')
            before, checked = send('check', 'checked', rank=i, block=frame(raw), budget=1)
            attempt, = checked['attempts']
            verify_attempt(attempt, raw, states[-1], wanted, before['owner'][1], session)
            _, observed = send('inspect', 'checked', rank=i)
            states.append(observed['detail'])
            verify_anchors(states[-1], anchors[name])
            history.append(raw, 599 + i)
            score += (1 << 256) // (decode(time_bits(raw)[1]) + 1)
            same(int(meta(states[-1])['chainWork']), score, 'original checked chain work')
            if wanted:
                verify_installed(states[-1], raw, wanted, history, ACTIVATION)
            if name == CASES[0]:
                publish(range(1, i + 1))
        final = publish([len(CASES) + len(BASELINE)])
        return dict(height=final['height'], tip=final['tip'], work=final['work'], published=final['issued'])

    def actor_arguments(input_dir):
        argv = base_program['argv'].copy()
        for n in ('profile.json', 'initialize.jsonl', 'advance.jsonl'):
            i, = [i for i, word in enumerate(argv) if Path(word).name == n]
            argv[i] = str(input_dir / n)
        return argv

    def operate(expectations, anchors):
        lane = out / 'worker'
        lane.mkdir()
        argv = actor_arguments(base)
        same(program(Path(argv[0])), base_program['worker'], 'changed measured worker binary')
        for key, observed in base_program['providers'].items():
            path, = [word for word in argv if Path(word).name == observed['name']]
            same(program(Path(path)), observed, 'changed measured provider ' + key)
        deploy = Path(base_program['cwd'])
        for name, pin in base_program['runtimeDependencies'].items():
            same(identity(deploy / name)['sha256'], pin, 'changed runtime dependency ' + name)
        os.environ['LEAN_NUM_THREADS'] = '1'
        write(lane / 'launch.json', base_program | {'argv': argv, 'inputSeals': launch_seals()})
        with Session(argv, cwd=deploy, timeout=600, step_timeout=180, stdout_path=lane / 'stdout.jsonl',
                     stderr_path=lane / 'stderr') as child, (lane / 'requests.jsonl').open('xb') as sent:
            def exchange(request=None):
                if request is None:
                    return child.receive()
                encoded = wire(request)
                sent.write(encoded)
                sent.flush()
                return child.exchange(encoded)
            result = schedule(exchange, expectations, anchors)
            child.finish()
        write(lane / 'exit.json', dict(exit=0, result=result))

    def launch_seals():
        return ({'base/' + n: identity(base / n)['sha256'] for n in ('profile.json', 'initialize.jsonl', 'advance.jsonl')}
                | {n: identity(out / n)['sha256'] for n in ('expected.json', *(name + '.raw' for name in CASES))})

    base_issuers = load(base / 'programs.json')
    wanted_issuers = dict(factory=base_issuers['prover'], miner=base_issuers['miner'],
                          openings=load(base / 'commitment-openings' / 'launch.json')['factory'],
                          native=base_program['providers']['native'])

    if a.operation == 'issue':
        same({k: program(getattr(a, k)) for k in wanted_issuers}, wanted_issuers, 'changed measured issuer executables')
        out.mkdir()
        a.prover_env = os.environ | {'CARGO_BUILD_JOBS': '2', 'RAYON_NUM_THREADS': '2'}
        with Trees(a.native) as oracle:
            expectations, _ = proposed(oracle, issuing=True)
            write(out / 'compressions.json', oracle.export())
        write(out / 'expected.json', expectations)
        write(out / 'base.json', a.binding)
        collect_commitment_openings(out, a.openings)
        path = Path(actor_arguments(base)[-2])
        same(program(path), base_program['providers']['shielded'], 'changed standalone shielded provider')
        with (out / 'native.jsonl').open('x') as tape, shielded.Factory(path, tape) as process:
            native(process.exchange, expectations)
        write(out / 'native.launch.json', dict(argv=[str(path)], program=program(path), exit=0))
        write(out / 'issuers.json', wanted_issuers)
    elif a.operation == 'run':
        same(load(out / 'base.json'), a.binding, 'delta does not bind supplied A600 base')
        with Trees(transcript=load(out / 'compressions.json')) as oracle:
            expectations, anchors = proposed(oracle)
        operate(expectations, anchors)
    else:
        same(load(out / 'base.json'), a.binding, 'delta does not bind supplied A600 base')
        if not a.seal:
            same(load(out / 'seal.json'), seal(out), 'incomplete or altered V5 evidence delta')
        same(load(out / 'issuers.json'), wanted_issuers, 'original proving/mining identity')
        with Trees(transcript=load(out / 'compressions.json')) as oracle:
            expectations, anchors = proposed(oracle)
        for name, row in zip(CASES, lines(out / 'mining.jsonl'), strict=True):
            raw = raw_case(out, name)
            same((row['case'], row['exit'], row['stderr'], bytes.fromhex(row['stdout'].strip())),
                 (name, 0, '', raw[:1487]), 'actual selected mining output')
            same((Path(row['argv'][0]).name, bytes.fromhex(row['argv'][1])[:108], row['argv'][2:]),
                 (wanted_issuers['miner']['name'], raw[:108], ['2']), 'original selected mining invocation')
        packets = iter(lines(out / 'native.jsonl'))

        def primitive(request):
            row = next(packets)
            same(row['request'], request, 'original native verification request')
            return row['response']

        native(primitive, expectations)
        same(next(packets, None), None, 'surplus native observations')
        native_launch = load(out / 'native.launch.json')
        same((native_launch['program'], native_launch['exit']), (base_program['providers']['shielded'], 0),
             'native observation identity')
        lane = out / 'worker'
        run = load(lane / 'launch.json')
        original_base, = [Path(arg).parent for arg in run['argv'] if Path(arg).name == 'profile.json']
        same(run, base_program | {'argv': actor_arguments(original_base), 'inputSeals': launch_seals()},
             'unchanged worker and original launch contract')
        requests = iter(lines(lane / 'requests.jsonl'))
        replies = iter(lines(lane / 'stdout.jsonl'))

        def captured(request=None):
            if request is not None:
                same(next(requests), request, 'actual selection command not bound to original source')
            return next(replies)

        result = schedule(captured, expectations, anchors)
        same((next(requests, None), next(replies, None)), (None, None), 'surplus actual selection observation')
        same(load(lane / 'exit.json'), dict(exit=0, result=result), 'complete production publication')
        if a.seal:
            shutil.copyfile(Path(__file__), out / 'read.py')
            write(out / 'seal.json', seal(out))
        print(json.dumps(dict(status='read', base=BASE_PIN, cases={n: expectations[n]['sourceSha256'] for n in CASES},
                              creator=[{k: row[k] for k in ('height', 'ordinal', 'index', 'position', 'format', 'sourceSha256')}
                                       for row in expectations[CASES[1]]['old']],
                              worker=run['worker'], revision=run['revision'], published=result), sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('operation', choices=('issue', 'run', 'read'))
    parser.add_argument('--base', required=True, type=lambda s: Path(s).resolve())
    parser.add_argument('--out', required=True, type=lambda s: Path(s).resolve())
    for key in ('factory', 'openings', 'miner', 'native'):
        parser.add_argument('--' + key, type=lambda s: Path(s).resolve())
    parser.add_argument('--seal', action='store_true')
    a = parser.parse_args()
    if a.operation == 'issue' and not all((a.factory, a.openings, a.miner, a.native)):
        parser.error('issuance requires the measured factories, miner and primitive provider')
    a.binding = base_binding(a.base)
    sys.path.insert(0, str(a.base / 'tools'))
    operations(a)


if __name__ == '__main__':
    main()
