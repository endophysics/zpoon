#!/usr/bin/env python3
"""Relocatable NU8 §6 reader: actual capture, independent expectations, prior witnesses."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
import re
import shutil
import tempfile

from nu8_acceptance_scripts import check_scripts
from nu8_local_recovery_cases import (OLD_SEALS, OVERLAY, digest, emit, frame, identity, launch_options,
                                     load, need, rows, same, source, tip, wire)
from nu8_local_recovery_read import ACCEPT, LATE, local_row, outcome_state, sdk_positive
from nu8_resource_counts import signing_sites
from nu8_script_mixed import BAD, GOOD, HEIGHT, MINER_SOURCE, MODES, old_digest, templates, valid
from nu8_script_run import (AUTHORITY, BOUND, HISTORY_LANES, LOCK, MIXED_PINS, ORIGINALS, PROXY, REFUSAL,
                            REUSED_STATES, SHIELDED_PROXY, TRANSPORT, VECTOR_ACTOR, WORKERS, raw_inputs, schedule)
import nu8_script_vectors as vectors
import nu8_acceptance_projection as projection
import v7_legacy_reference as reference

MODES_BY_LANE = {'native': None, 'hashes': 'hashes', 'ecdsa': 'ecdsa', 'combined': 'combined',
                 'hashes-ecdsa': 'combined', 'ecdsa-hashes': 'combined'}
HEX = re.compile(r'[a-f0-9]{64}')


def files(root):
    seen = {}
    for path in root.rglob('*'):
        name = path.relative_to(root).as_posix()
        need(not path.is_symlink() and (path.is_dir() or path.is_file()), 'irregular packet member ' + name)
        if path.is_file() and name != 'seal.json':
            with path.open('rb') as stream:
                head = stream.read(4)
                need(head not in (b'\xca\xfe\xba\xbe', b'\xca\xfe\xba\xbf', b'\xcf\xfa\xed\xfe', b'\xfe\xed\xfa\xcf', b'\x7fELF'),
                     'portable packet does not contain executable build artifacts: ' + name)
            seen[name] = identity(path)
    return seen


def check_seal(root, pin):
    need(HEX.fullmatch(pin), 'expected external seal digest')
    same(identity(root / 'seal.json')['sha256'], pin, 'external seal')
    same(load(root / 'seal.json'), files(root), 'exact sealed member inventory')


def legacy_jobs(occurrences, frames, resolved):
    observed = []
    for j, (occ, parsed, row) in enumerate(zip(occurrences, frames, resolved, strict=True)):
        ver, _, cb, _, _, tr = parsed
        if ver != 7 or cb or tr is None:
            continue
        for i, (inp, coin) in enumerate(zip(tr['inputs'], (c for c in row['spent'] if c['kind'] == 'legacy'), strict=True)):
            message, = [e['digest'] for e in row['signing']['signatures'] if e['kind'] == 'legacy' and e['index'] == i]
            ctx = {'unlock': inp['auth']['scriptSig'][2], 'lock': coin['script'], 'inputIndex': i,
                   'lockTime': 0 if tr['lockTime'] is None else int(tr['lockTime'][0]), 'outputCount': len(tr['outputs']),
                   'sequence': int(inp['sequence'][0]), 'message': message}
            result = reference.execute(ctx)
            observed.append({k: ctx[k] for k in ('unlock', 'lock', 'lockTime', 'sequence', 'message')} |
                            {'occurrence': j, 'index': i, 'events': result['events'], 'outcome': result['status']})
            if result['status'] != 'ok':
                return observed
    return observed


def old_jobs(occurrences, frames, resolved):
    """Independent exact reference for the two 1-of-2 old-mode fixture layouts."""
    expected = [{'transaction': 2, 'input': 0, 'events': []}]
    for j, (version, tag) in MODES.items():
        raw = bytes.fromhex(occurrences[j]['rawHex'])
        frame = frames[j]
        same(frame[0], version, 'independent V5 versus V6 raw dispatch')
        coin, = resolved[j]['spent']
        lock = coin['script']
        source, = frame[-1]['transparent']['inputs']
        unlock = bytes.fromhex(source['scriptSig']['wireHex'])
        dummy, sig = list(reference.instructions(unlock))
        same([dummy[3], sig[3][-1]], [b'', tag], 'exact old Script layout and hash type')
        op = list(reference.instructions(bytes.fromhex(lock)))
        one, good, wrong, two, last = op
        pc, ordinal, opcode, data = last
        same([one[2], two[2], opcode, data], [0x51, 0x52, 0xae, None], 'old multisig opcode layout')
        message = old_digest(version, raw, [coin], tag)
        need(message != old_digest(version, raw, [coin], 1), 'dynamic old-format message not ALL')
        der = sig[3][:-1]
        trials = []
        for k, (key, result) in enumerate(zip((wrong[3], good[3]), (False, True), strict=True)):
            same(reference.verify(key, der, message), result, 'independent old-format trial result')
            fields = {'phase': 'lock', 'program': lock, 'pc': pc, 'ordinal': ordinal,
                      'opcode': opcode, 'signatureIndex': 0, 'keyIndex': k, 'operand': sig[3].hex(), 'key': key.hex()}
            trials.extend((dict(kind='attempt', **fields),
                           dict(kind='verify', **fields, der=der.hex(), tag=tag, digest=message.hex(), result=result)))
        expected.append({'transaction': j, 'input': 0, 'events': trials})
    return expected


def state_of(row):
    return row['state'] if 'state' in row else row['observed']


def detail(state):
    return state['historical']['snapshot'][0]['state']


def installed(row):
    return [row[k] for k in ('height', 'phase', 'issued')] + [row.get('tip'), row.get('work'), state_of(row)]


def compare_attempt(a, name, data, parents, history, session, generation, parallel):
    height = HEIGHT if name in MIXED_PINS else int(name[1:4])
    status = 'rejected' if name == BAD else 'ok'
    received = history['receivedAt'] if name == 'h599' else frame(data)['receivedAt']
    same([a['profile'], a['parent'], a['receivedAt'], a['generation'], a['height'], a['status']],
         [OVERLAY, data[4:36][::-1].hex(), received, generation, height, status], 'attempt source and generation: ' + name)
    if name == 'h599':
        same([a['session'], a['raw']], [session, digest(data)], 'historical source occurrence')
        return None
    same(a.get('scriptMode'), 'combined', 'installed Script profile')
    same(a['scope'], dict(block=tip(data), fingerprint=digest(data), session=session, generation=generation), 'exact proposed scope')
    same([a['stages'], a.get('reason')], [LATE, REFUSAL] if name == BAD else [ACCEPT, None], 'exact reached acceptance barrier')
    need(('parallel' in a) == parallel, 'actual serial/parallel execution route')
    if parallel:
        p = a['parallel']
        same([p['session'], p['generation'], p['workers']], [session, generation, 2], 'parallel ownership')
        for t in p['tasks']:
            stamps = [p['startedNs'],t['dispatchNs'],t['startNs'],t['endNs'],t['joinNs'],p['finishedNs']]
            same(stamps, sorted(stamps), 'joined before publication or refusal')
    eq = a['localEquihash']
    same([eq['implementation'], eq['session'], eq['request']['raw'], eq['result']['valid']],
         ['lean-equihash-counted', session, data[:1487].hex(), True], 'local header reached on original bytes')
    parent = parents[a['parent']]
    _, occurrences, frames, _, _, _, child = signing_sites(data, a, session, parent['entries'])
    resolved = a['resolution']['rows']
    if name in MIXED_PINS:
        same([f[0] for f in frames], [7, 7, 5, 5, 6, 7], 'mixed original-format coverage')
        same(a['old'], old_jobs(occurrences, frames, resolved), 'original V5/V6 trial order, site and dynamic signing demand')
        reached = legacy_jobs(occurrences, frames, resolved)
        same(a['transparent']['legacy'], reached, 'original V7 site and variant-0 message')
        one, = reached
        same([one['occurrence'], one['index'], one['outcome'], [e['result'] for e in one['events'] if e['kind'] == 'verify']],
             [5, 0, 'falseTop' if name == BAD else 'ok', [name == GOOD]], 'selected V7 late verdict')
        for j in (2, 3, 4, 5):
            r = resolved[j]
            c, = r['spent']
            same([r['grossIn'], r['grossOut'], r['fee']], [c['value'], c['value'], '0'],
                 'same typed coin binds old/new accounting and signing')
        if name == GOOD:
            same(a['transparent']['pq'], parents['pq'], 'unchanged original Bonsai spend and reached trial')
            need(bool(a['transparent']['pq']), 'Bonsai was reached; its implementation is not this package')
        else:
            need('recovery' not in a, 'Script failure cannot publish later recovery')
    else:
        check_scripts(name, name, a, occurrences, frames, resolved, broad=True)
    if status == 'ok':
        same([a['actionMode'], a['saplingTreeMode']], ['local-sinsemilla', 'local-pedersen'], 'selected tree choices')
        coordinate = source(data, height)
        rec, = a['recovery']
        local_row(rec, data, a, coordinate, {digest(data): parents['recovery']}, False)
        if coordinate[2]:
            same([(x['pool'], x['role'], x['index'], x['accepted'], x['native']) for x in a['redpallas']],
                 [('ironwood', 'actionSignature', 0, True, True), ('ironwood', 'actionSignature', 1, True, True),
                  ('ironwood', 'binding', None, True, True)], 'local and native Ironwood signature observations')
    return child


def native_calls(folder, command, required):
    requests, replies = [], []
    unrelated = []
    for p in sorted((folder / 'native').iterdir()):
        row = load(p / 'launch.json')
        name, *argv = row['argv']
        same(name, command['paths']['@native'], 'actual pinned native invocation')
        same(row['script'], argv == ['--script-primitive-lines'], 'native process role')
        same(row['denied'], False, 'unneeded Script worker was never even invoked')
        if row['script']:
            same({f.name for f in p.iterdir()}, {'launch.json', 'stdin', 'stdout'}, 'captured native Script pipes')
            requests.extend(rows(p / 'stdin')); replies.extend(rows(p / 'stdout'))
        else:
            same({f.name for f in p.iterdir()}, {'launch.json'}, 'separately scoped native launches')
            unrelated.append(argv)
    same(list(zip(requests, replies, strict=True)), required, 'exact residual provider requests and replies')
    return {'nativeScriptExchanges': len(requests), 'otherNativeProcesses': len(unrelated)}


def shielded_calls(folder, command, expected):
    calls = Counter()
    for p in (folder / 'shielded').iterdir():
        same({x.name for x in p.iterdir()}, {'launch.json', 'stdin', 'stdout', 'stderr'}, 'actual native shielded pipe closure')
        same(load(p / 'launch.json'), {'argv': [command['paths']['@shielded']], 'exit': 0}, 'pinned native shielded invocation')
        same((p / 'stderr').read_bytes(), b'', 'no native shielded stream errors')
        for q, r in zip(rows(p / 'stdin'), rows(p / 'stdout'), strict=True):
            same(r['request'], q, 'native shielded original source echo')
            calls[digest(wire({'request': q, 'response': r}))] += 1
    same(calls, expected, 'actual native shielded stream versus independently joined attempt owners')
    return sum(calls.values())


def command(root, lane, backend):
    folder = root / 'lanes' / lane
    cmd = load(folder / 'command.json')
    vector = lane in MODES_BY_LANE
    if vector:
        actor = VECTOR_ACTOR
        deny = lane in ('combined', 'hashes-ecdsa', 'ecdsa-hashes')
        roles = ['@actor', *vectors.FLAGS[lane], '@missing' if deny else '@spy']
        inputs = {}
        programs = {'native': backend['programs']['native']}
    else:
        parallel, selected = HISTORY_LANES[lane]
        actor = 'nu8_selection' if selected else 'nu8_acceptance'
        deny = True
        programs = {k: backend['programs'][k] for k in WORKERS}
        fs = root / 'inputs'
        inputs = {k: identity(fs / n) for k,n in [('profile','profile.json'),('initialize','initialize.jsonl'),
                  ('advance','through598.jsonl' if selected else 'advance.jsonl')]}
        roles = ['@actor', '--local-script', *launch_options('local', parallel, legacy=True), '@profile', '@initialize',
                 '@advance', '@sha', '@blake', '@spy', '@pq', programs['pq']['sha256'], backend['source'][LOCK]['sha256'],
                 '@shielded-spy', *(['598'] if selected else [])]
    same([cmd['actor']['name'], cmd['roles'], cmd['providers'], cmd['stdinRoles'], cmd['timeout']],
         [actor, roles, programs, inputs, BOUND], 'original actor invocation and pinned inputs: ' + lane)
    same(cmd['argv'], [cmd['paths'].get(x, x) for x in roles], 'actual resolved invocation')
    same(cmd['environment']['NU8_SCRIPT_DENY'], str(int(deny)), 'sentinel execution policy')
    same(cmd['environment']['NU8_SCRIPT_NATIVE'], cmd['paths']['@native'], 'sentinel pins native actor')
    same(cmd['environment']['LEAN_NUM_THREADS'], '2', 'bounded run environment')
    if not vector:
        same(cmd['environment']['NU8_SCRIPT_SHIELDED'], cmd['paths']['@shielded'], 'shielded transport pins native actor')
    same(load(folder / 'exit.json'), {'exit': 0}, 'actual actor exit')
    return cmd


def check_vectors(root, backend):
    q = vectors.vectors(load(root / 'inputs/v7-original-controls.json'))
    expected = [reference.expected(request) for _,_,request in q]
    report, actual = {}, {}
    for name, mode in MODES_BY_LANE.items():
        p = root / 'lanes' / name
        cmd = command(root, name, backend)
        same((p / 'requests.jsonl').read_bytes(), b''.join(wire(r) for _,_,r in q), 'exact original vector input')
        same(list(rows(p / 'steps.jsonl')), [dict(label=n, status=None, sources=[]) for n,_,_ in q], 'vector occurrence roster')
        same((p / 'stderr').read_bytes(), b'', 'no vector transport refusal')
        got = list(rows(p / 'stdout.jsonl'))
        same([d.get('scriptMode') for d in got], [mode] * len(q), 'selected V7 probe Script profile')
        plain = [{k: v for k,v in d.items() if k != 'scriptMode'} for d in got]
        report[name] = vectors.compare(q, expected, plain) | native_calls(p, cmd, vectors.residual(q, expected, name))
        actual[name] = plain
    report['semanticControls'] = vectors.challenges(q, expected, actual['combined'])
    return report


def check_history(root, backend, name, references):
    parallel, selected = HISTORY_LANES[name]
    p = root / 'lanes' / name
    cmd = command(root, name, backend)
    attempts = iter(rows(p / 'stdout.jsonl'))
    requests = iter(rows(p / 'requests.jsonl'))
    steps = iter(rows(p / 'steps.jsonl'))
    init = last = next(attempts)
    acct = 'h598' if selected else 'h599'
    same(state_of(init), state_of(references[acct]), 'actual replayed original prefix state')
    raw = raw_inputs(root)
    history = load(root / 'inputs/h599.json')
    raw['h599'] = bytes.fromhex(history['request']['sourceHex'])
    exact_parents = {detail(state_of(r))['tip']: state_of(r) for r in references.values()}
    exact_parents['pq'] = references['h602']['attempts'][0]['transparent']['pq']
    # The retained native comparison supplies exact projected outputs, joined
    # below to unchanged original H602 coinbase action bytes in both siblings.
    old_recovery = references['h602']['attempts'][0]['recovery']
    native, = old_recovery
    _, _, _, request = source(raw['h602'], HEIGHT)
    same([native['exit'], native['request']], [0, request], 'original native Ironwood recovery provenance')
    exact_parents['recovery'] = sdk_positive(native['response'], request)
    gen = init['owner'][1] if selected else init['generation']
    session = init['owner'][0] if selected else init['session']
    charts = {}
    installed_sources = []
    expected_shielded = Counter()

    def compare_reply(label, q, status, blocks):
        nonlocal last, gen, installed_sources
        same(next(requests), q, 'exact command/source ticket: ' + label)
        same(next(steps), dict(label=label, status=status, sources=list(blocks)), 'required case inventory: ' + label)
        row = next(attempts)
        same(row['status'], status, 'public result: ' + label)
        child = None
        for a,b in zip(row['attempts'], blocks, strict=True):
            child = compare_attempt(a, b, raw[b], exact_parents, history, session, gen, parallel)
            expected_shielded.update(digest(wire(call)) for call in a.get('shielded', []))
            gen += 1
        same(row['owner'][:2] if selected else [row['session'], row['generation']], [session, gen], 'fresh producer ownership')
        if selected:
            coordinates = detail(state_of(row))
            same([row['tip'], row['work']], [coordinates['tip'], str(coordinates['chainWork'])], 'selector public tip and work')
            rev = last['owner'][2] + int(q['op'] in ('receive', 'policy', 'check'))
            same(row['owner'][2], rev, 'exact selector journal revision')
            if q['op'] == 'plan':
                same(row['ticket']['owner'], row['owner'], 'original source-bound plan owner')
                same(row['ticket']['cut'], 598 if label.endswith(GOOD) else 601, 'greatest work fork cut')
                candidates = [int(x['work']) for x in row['checked'] if x['status'] == 'checked']
                picked, = [x for x in row['checked'] if x['rank'] == row['ticket']['rank']]
                same(int(picked['work']), max(candidates), 'greatest admitted branch work')
        if status in ('ok', 'published'):
            b = blocks[-1]
            if selected:
                cut = 0 if b == GOOD else 3
                issued = {r['label'][8:]: r['reply']['rank'] for r in charts.values() if r['label'].startswith('receive-')}
                installed_sources = installed_sources[:cut] + [[issued[n], session, att['generation'], att['receivedAt']]
                                   for n,att in zip(blocks, row['attempts'], strict=True)]
            else:
                installed_sources = [att['generation'] for att in reversed(row['attempts'])] + installed_sources[len(q['detach']):]
            same([row['issued'], row['progress']], [installed_sources, len(blocks)], 'exact installed occurrences and progress')
            s = state_of(row)
            outcome_state(s, raw[b], HEIGHT if b == GOOD else int(b[1:4]), OVERLAY)
            same(projection._table(s['entries']), projection._table(child), 'independent installed typed inventory')
            if b in references:
                same(s, state_of(references[b]), 'full unchanged original child state')
            else:
                expected = detail(state_of(references['h602']))
                actual = detail(s)
                fields = [k for k in expected if k.endswith(('Balance','Root','Frontier','LeafCount'))]
                same({k: actual[k] for k in fields}, {k: expected[k] for k in fields}, 'unchanged funded/transparent/tree accounting')
        else:
            same(installed(row), installed(last), 'full published state survives private/failed work: ' + label)
        charts[label] = {'label': label, 'reply': row}
        last = row
        return row

    schedule(selected, init, compare_reply, raw, history)
    need(next(attempts, None) is None and next(requests, None) is None and next(steps, None) is None, 'complete ordered capture')
    record = (charts['publish-' + GOOD] if selected else charts['mixed'])['reply']
    end = last
    mixed = record['attempts'][-1]
    continuation = end['attempts'][-1]
    same([len(mixed['recovery'][0]['response']['outputs']), len(mixed['redpallas'])], [2, 3], 'consequential mixed recovery and signatures')
    need(len(mixed['action']) > 96 and all(r['source'] == 'local-sinsemilla' for r in mixed['action']),
         'consequential mixed local Action tree')
    need(len(continuation['sapling']) > 64 and
         all(r['source'] == 'local-pedersen' for r in continuation['sapling']), 'consequential continuation Sapling tree')
    same(continuation['redjubjub'], references['h603-v7']['attempts'][-1]['redjubjub'], 'original local/native RedJubjub spend and binding')
    same([(r['role'], r['native'], r['accepted']) for r in continuation['redjubjub']],
         [('spendSignature', True, True), ('binding', True, True)], 'consequential local Sapling signature checks')
    stats = native_calls(p, cmd, []) | {'nativeShieldedExchanges': shielded_calls(p, cmd, expected_shielded)}
    return record, end, {'cases': len(charts), 'installedHeight': end['height'], 'localIronwoodOutputs': 2,
                         'localSaplingSignatures': 2, **stats}


REUSED_COMPONENTS = {
    '02/index.json': 'b9cc2da194809965ec8b21294927f14ed249dd72075bf8b68795800237b80850',
    '02/readback.json': '04a48cb8a95eb3996adda83132926b0f97eb3cd26cc234722abe636c00084bbf',
    '02/semantic-controls.json': 'd7cc88b729c2c533d0887c6c4a55429dc2ecbf0c4416d30306ba44c990f1b0e9',
    '03/readback.json': '840952c3c97a636104df4b0a644dbc83755cc03c50387f2a42534f214cf793e9',
    '03/reader-controls.json': 'c19806d39b3522c63abbbaa3e951ee66419b48c04e90b34c9f66bb0be0ebae2f',
    '03/script-ecdsa-component.tar.xz.sha256': 'c2a647f085f71eccd80b874be2be38ca3d3a41c5613b2a64d669f2e6c65f0fe1',
}


def inputs(root):
    fs = root / 'inputs'
    same(identity(fs / AUTHORITY)['sha256'], OLD_SEALS['overlay/producer.json'], 'retained producer authority')
    retained = load(fs / AUTHORITY)
    same(identity(fs / 'profile.json')['sha256'], OVERLAY, 'selected immutable profile contract')
    same(identity(root / 'deployment/profiles/configured-regtest-nu7.json')['sha256'], OVERLAY, 'probe profile bytes')
    same(identity(root / 'deployment' / LOCK), retained['source'][LOCK], 'actual Bonsai lock')
    same((root / 'deployment/native-spy').read_text(), PROXY, 'actual native pass-through/sentinel helper')
    same((root / 'deployment/shielded-spy').read_text(), SHIELDED_PROXY, 'actual native shielded stream wrapper')
    same(identity(root / 'deployment' / TRANSPORT), retained['source'][TRANSPORT], 'actual historical transport helper')
    for f in ORIGINALS:
        same(identity(fs / f), retained['inputs'][f], 'original protocol occurrence ' + f)
    for name, (_, _, pin) in REUSED_STATES.items():
        same(identity(fs / 'reconsumed' / (name + '.json'))['sha256'], pin, 'immutable earlier state witness ' + name)
    for name, pin in REUSED_COMPONENTS.items():
        same(identity(fs / 'reused-components' / name)['sha256'], pin, 'reused primitive readback ' + name)
    return retained, {n: load(fs / 'reconsumed' / (n + '.json')) for n in REUSED_STATES}


def mining(root):
    fs = root / 'inputs'
    mixed = fs / 'mixed'
    templates_by_name, expected = templates(fs)
    actual = load(mixed / 'construction.json')
    same({k: actual[k] for k in expected}, expected, 'deterministic fixture derivation with retained witness binding')
    same(actual['minerSource'], {f: identity(mixed / 'miner-source' / f) for f in MINER_SOURCE}, 'miner source and locked builds')
    need(HEX.fullmatch(actual['miner']['sha256']) and 'arm64' in actual['miner']['architecture'], 'excluded actual miner identity')
    for name, (candidate, recipe) in templates_by_name.items():
        raw = (mixed / (name + '.raw')).read_bytes()
        same(digest(raw), MIXED_PINS[name], 'independently selected mined original')
        same((mixed / (name + '.candidate')).read_bytes(), candidate, 'committed header and transaction template')
        same(bytes.fromhex((mixed / (name + '.stdout')).read_text().strip()) + candidate[1487:], raw,
             'original miner output binds block bytes')
        result = load(mixed / (name + '.mining.json'))
        same([result['argv'][1:], result['exit'], result['roots']],
             [[candidate[:140].hex(), str(actual['workers'])], 0, recipe], 'exact miner invocation and commitments')
        same(Path(result['argv'][0]).name, actual['miner']['name'], 'same recorded miner')
        valid(candidate, raw)


def actors(root):
    d = root / 'actors'
    info = load(d / 'measured.json')
    same(info['track'], 'nu8', 'current actor branch')
    need(re.fullmatch(r'[a-f0-9]{40}', info['sourceRevision']), 'current actor source identity')
    need('Lean (version 4.37.1,' in info['compiler']['version'] and
         '6be762c4573d467cf3159beda61a8e74cc269a36' in info['compiler']['version'], 'current pinned compiler')
    graph = info['source']
    original = load(d / 'build/build.json')
    build = load(d / 'build/exit.json')
    same([original['revision'], build['exit'], build['log']],
         [info['sourceRevision'], 0, identity(d / 'build/build.log')['sha256']], 'actual successful deployment link provenance')
    for entry in graph['modules'].values():
        same(identity(d / 'source' / entry['source'])['sha256'], entry['sha256'], 'deployed transitive source ' + entry['source'])
    for name, pin in graph['locks'].items():
        same(identity(d / 'source/lean' / name)['sha256'], pin, 'deployed build pin ' + name)
    same(identity(d / 'source/lean/lakefile.toml')['sha256'], graph['configuration'], 'deployed package configuration')
    for lane in (*MODES_BY_LANE, *HISTORY_LANES):
        observed = load(root / 'lanes' / lane / 'command.json')['actor']
        name = observed['name']
        target = graph['targets'][name]['root']
        expect = info['workers'][name]
        same({k: observed[k] for k in ('sha256', 'bytes')}, expect['binary'], 'actual deployed executable hash')
        same(observed['architecture'], expect['architecture'], 'deployed binary architecture (not shipped)')
        original_info = original['programs'][name]
        same({k: observed[k] for k in ('sha256', 'bytes', 'architecture')},
             {k: original_info[k] for k in ('sha256', 'bytes', 'architecture')}, 'original build and deployment identify one actor')
        for ext, key in [('trace', 'trace'), ('rsp', 'response')]:
            same(identity(d / 'build' / (name + '.' + ext))['sha256'], original_info[key], 'original native link ' + key)
        trace = load(d / (name + '.trace'))
        same([trace['synthetic'], trace['outputs'], trace['inputs'][0][0]], [False, expect['output'], target + ':linkInfo'],
             'deployed target descriptor')
        rsp = (d / (name + '.rsp')).read_text()
        need(target.replace('.', '/') + '.c.o.export' in rsp, 'deployed root reached during link')
    return info['sourceRevision']


def validate(root, report_vectors=True):
    backend, refs = inputs(root)
    mining(root)
    revision = actors(root)
    vs = check_vectors(root, backend) if report_vectors else None
    h = {name: check_history(root, backend, name, refs) for name in HISTORY_LANES}
    serial_mixed, serial_last, _ = h['retained-serial']
    for name in ('retained-parallel', 'selection'):
        mixed, last, _ = h[name]
        same(state_of(mixed), state_of(serial_mixed), 'whole mixed state across actual consumers')
        same(state_of(last), state_of(serial_last), 'whole continuation state across actual consumers')
        for field in ('transparent', 'old'):
            same(mixed['attempts'][-1][field], serial_mixed['attempts'][-1][field], 'exact source-order transcript across actual consumers')
    applicability = {
        'lean/Zcash/Validation/Historical/ScriptHashes.lean': '0ee82e60a4f75b09fa22c31a5b6e7b8a7de2479a4214fb5761387a4781367edf',
        'lean/Zcash/Primitives/ScriptHash/Sha1.lean': 'aedba4ef74827defe18a9ea3d131d42bdad4ae5c8ce0153f7ea802a8f148c4aa',
        'lean/Zcash/Primitives/ScriptHash/Ripemd160.lean': '8dba3b74ca9a04bf3ef2bb287edc085d88059ffd26779853c04ab93c6097bcbb',
        'lean/Zcash/Validation/Historical/ScriptEcdsa.lean': 'c03aea00c41a72e63843982e160e3eafb568ecb8378b2fc6b670d9054d8fd9df',
    }
    for path, pin in applicability.items():
        same(identity(root / 'actors/source' / path)['sha256'], pin, 'unchanged original primitive owner')
    return {'scope': 'original native comparisons, current local executions, and prior scoped reconsumption; no universal equivalence',
            'actorRevision': revision, 'vectors': vs, 'history': {n: v[2] for n,v in h.items()},
            'mixedSource': MIXED_PINS,
            'reusedComponents': 'authenticated component reports for byte-identical selected primitive owners; full campaigns retained in prior archives',
            'identicalPrimitiveOwners': applicability}


def controls(root):
    backend, refs = inputs(root)
    passed = []

    def reseal(label, relative, update, check, expected):
        with tempfile.TemporaryDirectory(prefix='nu8-script-resealed-') as scratch:
            from os import link
            test = Path(scratch) / 'packet'
            shutil.copytree(root, test, copy_function=link)
            changed = test / relative
            replacement = changed.with_name(changed.name + '.change')
            if update is None:
                changed.unlink()
            else:
                update(changed, replacement)
                replacement.replace(changed)
            original = load(test / 'seal.json')
            (test / 'seal.json').unlink()
            if update is None:
                del original[relative]
            else:
                original[relative] = identity(changed)
            emit(test / 'seal.json', original)
            check_seal(test, identity(test / 'seal.json')['sha256'])
            try:
                check(test)
            except ValueError as exc:
                same(str(exc), expected, 're-sealed ' + label + ' discriminator')
            except FileNotFoundError as exc:
                same(Path(exc.filename).relative_to(test).as_posix(), relative, 'required absent role')
            else:
                raise ValueError('re-sealed control survived: ' + label)
        passed.append(label)

    def jsonl(transform):
        def replace(old, new):
            original = list(rows(old))
            transform(original)
            new.write_bytes(b''.join(map(wire, original)))
        return replace

    vec = 'lanes/combined/stdout.jsonl'
    reseal('omit-required-vector-role', vec, None, lambda r: check_vectors(r, backend), None)
    def exchange(records):
        records[-1] = dict(records[-2], id=records[-1]['id'])
    reseal('equal-count-vector-substitution', vec, jsonl(exchange), lambda r: check_vectors(r, backend),
           'local-untried-restored-suffix: different legacy execution response')
    reseal('stale-deployment-contract', 'inputs/profile.json',
           lambda old,new: new.write_bytes(old.read_bytes() + b' '), inputs, 'selected immutable profile contract')

    def wrong_old_message(records):
        a = records[3]['attempts'][0]
        old5, old6 = (r['events'][1] for r in a['old'] if r['transaction'] in MODES)
        need(old5['digest'] != old6['digest'] and old5['result'] == old6['result'] is False,
             'old source-blind countermodel still has same shape/result')
        old6['digest'] = old5['digest']

    history = 'lanes/retained-serial/stdout.jsonl'
    challenge = lambda r: check_history(r, backend, 'retained-serial', refs)
    reseal('foreign-old-format-message-repaired-coordinate', history, jsonl(wrong_old_message), challenge,
           'original V5/V6 trial order, site and dynamic signing demand')

    def bypass(records):
        before, failed = records[3:5]
        state = state_of(failed)
        state['entries'][0]['payload']['value'] += 1
        same(detail(state)['tip'], detail(state_of(before))['tip'], 'tip-only publication check admits countermodel')
        same(failed['issued'], before['issued'], 'handle-only publication check admits countermodel')

    reseal('unpublished-state-bypass', history, jsonl(bypass), challenge,
           'full published state survives private/failed work: late-refusal')
    return {'scope': 'resealed semantic contradictions and isolated weakened-check countermodels; not rebuilt mutants',
            'rejected': passed}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('packet', type=Path)
    p.add_argument('--pin', required=True)
    p.add_argument('--controls', action='store_true')
    a = p.parse_args()
    check_seal(a.packet, a.pin)
    result = controls(a.packet) if a.controls else validate(a.packet)
    print(wire(result).decode().rstrip())


if __name__ == '__main__':
    main()
