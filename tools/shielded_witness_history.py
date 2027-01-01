#!/usr/bin/env python3
"""Capture/reconsume a configured Orchard and Ironwood retained-witness campaign.

All heights are cuts after that many accepted positive-height occurrences.
Consequently a block at height h contributes to [h-1,h), not [h,h+1).
The SDK receives only leaves parsed independently from the original blocks;
its table is a concrete interpretation, not a way to authenticate a snapshot.
"""
from argparse import ArgumentParser
from contextlib import ExitStack
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import platform
import shutil
import subprocess

from branch_reference import _pairs
from branch_sessions import encode, iter_reports, iter_rows, read_rows
from historical_reports import HistoricalReader
from report_transport import array, canonical_sha, fixture_copy, iter_wire
from cross_pool_mixed_evidence import _snapshot, _snapshot_pages
from historical_capture import SessionCapture, read_hash_map, records, require
from historical_note_tree_reference import DEPTH, EMPTY_ROOT, encode_frontier, read_node
from historical_v5_bytes import QualificationError, _strict_equal as equal, _strict_projection
from mixed_block_context import _transitions
from mixed_block_reference import evaluate
from observations import identity
from review_transport import load
from shielded_witness_reference import check_reference
from utxo_provenance_reference import read_original
from v6_reference import NU63_INDEX_SHA256, NU63_MANIFEST_SHA256, parse_v6
from zip244_reference import parse as parse_v5


ROOT = Path(__file__).resolve().parents[1]
LAST = 428
POOLS = ('orchard', 'ironwood')
FORKS = (108, 419, 424)
PIN = '534549fe6b4c851b4785515fd03380cbea9e1a23'
ZERO = '00' * 32


def put(path, row):
    with path.open('wb') as stream:
        stream.writelines(iter_wire(row))


def put_rows(path, rows):
    with path.open('wb') as stream:
        for row in rows:
            stream.writelines(iter_wire(row))


def request(label, job, raw, parent=None):
    return dict(id=label, job=job, sourceHex=raw.hex(), start=0, limit=len(raw), parentHistoryRoot=parent)


def sibling(raw, height, parent):
    block = read_original(raw)
    if height in (108, 419):
        # Do not touch the transaction, authorization, history commitment or difficulty.
        time = int.from_bytes(raw[100:104], 'little') + 1
        return raw[:100] + time.to_bytes(4, 'little') + raw[104:]
    require(height == 424, 'unexpected sibling cut')
    start, stop = block.transactions[0].interval
    coinbase = parse_v6(raw, start, stop)
    require(all(not coinbase[pool]['actions'] for pool in POOLS) and coinbase['sapling']['valueBalance'] is None,
            'sibling fixture must have a transparent-only coinbase')
    value = coinbase['transparent']['outputs'][0]['value']
    require(value['value'] == 312510000, 'unexpected gross coinbase claim')
    a, b = value['location']
    # Drop the genuine dual-pool transaction entirely; its exact proof bytes
    # survive only on the canonical branch. Remove its 10,000-zat miner fee.
    raw = raw[:block.header_stop] + b'\x01' + raw[start:a] + (312500000).to_bytes(8, 'little') + raw[b:stop]
    computed = evaluate(request('transparent-sibling', 424, raw, parent))
    return (raw[:36] + bytes.fromhex(computed['transactionRoot'])[::-1] +
            bytes.fromhex(computed['combinedCommitment'])[::-1] + raw[100:])


def staged_native(runtime, frames, bad, output):
    """Keep exact earlier native project/execute observations for the selected proofs."""
    native = SessionCapture.at(runtime, 'primary-modern-primitives')
    hello_in, hello_out, _ = native.exchange(1)
    expected = {}
    for frame in [*frames, bad]:
        receipts = frame['finalize']['receipts']
        expected[receipts[0]['job']['rawSha256']] = [r for r in receipts if r['job']['kind'] in (11, 14, 15, 17)]
    seen = set()
    with (output/'retained-native.input.jsonl').open('wb') as sent, (output/'retained-native.output.jsonl').open('wb') as got:
        sent.write(hello_in)
        got.write(hello_out)
        for seq in native.select_requests(lambda row: row['command'] == 'project' and
                                         sha256(bytes.fromhex(row['rawBlock'])).hexdigest() in expected):
            p_in, p_out, _ = native.exchange(seq)
            n_in, n_out, _ = native.exchange(seq + 2)
            projected, = records(p_out)
            command, = records(n_in)
            reply, = records(n_out)
            key = projected['block']['rawSha256']
            if key in seen or command['command'] != 'execute' or reply['outcome'] != 'ok':
                continue
            selected = [r for r in reply['receipts'] if r['job']['kind'] in (11, 14, 15, 17)]
            if selected != expected[key]:
                continue
            seen.add(key)
            sent.write(p_in + n_in)
            got.write(p_out + n_out)
    equal(sorted(seen), sorted(expected), 'retained native proof inventory')


def stage(args):
    source, runtime, out = args.corpus, args.runtime, args.output
    out.mkdir(parents=True, exist_ok=False)
    (out/'blocks').mkdir()
    shutil.copyfile(args.profile, out/'profile.json')
    manifest = load(source/'manifest.json')
    for name in ('manifest.json', 'prefix.index.jsonl', 'controls.index.jsonl'):
        shutil.copyfile(source/name, out/('corpus-'+name))
    index = {row['height']: row for row in read_rows(source/'prefix.index.jsonl') if row['height'] <= LAST}
    capture = SessionCapture.at(runtime, 'primary-lean')
    steps = _transitions(capture, source, index, manifest, 'configured-regtest-nu63')
    (out/'initialize.jsonl').write_bytes(steps[0][0])
    put_rows(out/'prefix.index.jsonl', index.values())
    for row in index.values():
        shutil.copyfile(source/row['path'], out/row['path'])
    # Retain exact original jobs and receipts but only the consumed admission
    # fields of the old worker. Its history-provider launch path is not a claim.
    selected = [dict(height=h, prepare=steps[h][1], finalize=steps[h][3],
                     accepted={k: steps[h][5][k] for k in ('outcome', 'height', 'blockHash')})
                for h in range(1, LAST+1)]
    put_rows(out/'canonical.jsonl', selected)
    bad_index, = (row for row in read_rows(source/'controls.index.jsonl')
                  if row['path'] == 'controls/nu63-mixed-ironwood-proof-invalid.raw')
    bad = None
    for seq in capture.select_requests(lambda row: row.get('command') == 'prepare' and
                                       row.get('block', {}).get('rawSha256') == bad_index['rawSha256']):
        sent, response, _ = capture.exchange(seq)
        if records(response)[0]['outcome'] != 'prepared':
            continue
        finalize, refusal, _ = capture.exchange(seq+2)
        after, = records(refusal)
        if after['outcome'] != 'rejected':
            continue
        before, = records(sent)
        final, = records(finalize)
        if any(r['job']['kind'] == 15 and not r['ok'] for r in final['receipts']):
            bad = dict(height=424, prepare=before, finalize=final, accepted=after)
            break
    require(bad is not None, 'no stage-bound genuine Ironwood rejection')
    put(out/'rejected.jsonl', bad)
    shutil.copyfile(source/bad_index['path'], out/'rejected.raw')
    events = read_rows(runtime/'events.jsonl')
    reference = {row['height']: row for row in events if row.get('lane') == 'primary' and row.get('label') == 'accepted'
                 and row['kind'] == 'complete_state_equal' and row['height'] <= LAST}
    require(set(range(418, LAST+1)) <= reference.keys(), 'missing selected original-reference cuts')
    put_rows(out/'reference.jsonl', (reference[h] for h in sorted(reference)))
    staged_native(runtime, [selected[h-1] for h in (420, 424, 428)], bad, out)
    for h in FORKS:
        mine(out, args.miner, h, reference[h-1]['state']['history']['root'])
    prior = load(runtime/'identities.json')
    stage_data = load(runtime.parent/'stage-observation.json')
    toolchains = stage_data['toolchains']
    require(all(any(entry['sha256'] == binary['sha256'] and entry['bytes'] == binary['bytes']
                    for entry in stage_data['executables']) for binary in prior['binaries'].values()),
            'retained binary identity mismatch')
    put(out/'provenance.json', dict(architecture=platform.machine(), miner=binary_identity(args.miner),
                                   prior=prior, priorToolchains={k: toolchains[k] for k in ('cargo', 'rustc', 'lean')},
                                   qualification=load(runtime/'qualification.json')))


def binary_identity(path):
    return identity(path, executable=True) | {'path': path.name}


def mine(folder, miner, h, parent):
    template = sibling((folder/f'blocks/{h:010d}.raw').read_bytes(), h, parent)
    solved = subprocess.run([miner, template[:140].hex()], capture_output=True, check=True, timeout=300)
    header = bytes.fromhex(solved.stdout.decode().strip())
    block = read_original(template)
    require(len(header) == block.header_stop and header[:108] == template[:108], 'miner changed block template')
    (folder/f'fork-{h}.raw').write_bytes(header + template[block.header_stop:])


def fork_blocks(folder, originals, references):
    forks = {}
    for h in FORKS:
        alternate = read_original((folder/f'fork-{h}.raw').read_bytes())
        parent = references[h-1]['state']['history']['root']
        template = sibling(originals[h].raw, h, parent)
        equal(alternate.raw[:108], template[:108], f'H{h} sibling header template')
        equal(alternate.raw[alternate.header_stop:], template[originals[h].header_stop:], f'H{h} sibling transactions')
        require(alternate.block_hash != originals[h].block_hash, 'sibling did not fork')
        forks[h] = alternate
    return forks


def receipt_identity(finalize, block, height, profile, *, negative=False):
    receipts = finalize['receipts']
    require(receipts and receipts[0]['job']['kind'] == 0, 'missing original header receipt')
    for receipt in receipts:
        job = receipt['job']
        equal([job[k] for k in ('height', 'rawSha256', 'blockHash', 'parentHash', 'profileSha256')],
              [height, block.raw_sha256, block.block_hash, block.parent_hash, profile], f'H{height} receipt identity')
    failed = [r for r in receipts if r['ok'] is not True or r['code'] != 'ok']
    if negative:
        equal([(r['job']['txIndex'], r['job']['kind'], r['ok']) for r in failed], [(1, 15, False)], 'native refusal')
    else:
        equal(failed, [], 'positive native receipts')


def original_effects(block, height):
    pools = {p: [] for p in POOLS}
    # A positive bundle balance withdraws from the pool, once per bundle.
    deltas = dict.fromkeys(POOLS, 0)
    for i, tx in enumerate(block.transactions):
        if tx.format == 'v5':
            source = parse_v5(block.raw, *tx.interval)
            if source.orchard_actions:
                deltas['orchard'] -= int.from_bytes(source.orchard_value_balance, 'little', signed=True)
            bundles = {'orchard': [(x.cmx.hex(), x.nullifier.hex()) for x in source.orchard_actions]}
        elif tx.format == 'v6':
            source = parse_v6(block.raw, *tx.interval)
            for p in POOLS:
                if source[p]['actions']:
                    deltas[p] -= source[p]['valueBalance']['value']
            bundles = {p: [(x['cmx']['wireHex'], x['nullifier']['wireHex']) for x in source[p]['actions']]
                       for p in POOLS}
        else:
            continue
        for pool, stream in bundles.items():
            pools[pool].extend(dict(height=height, transactionIndex=i, actionIndex=j, commitment=cm, nullifier=nf)
                               for j, (cm, nf) in enumerate(stream))
    return pools, deltas


class Inputs:
    def __init__(self, path):
        self.path = path
        self.init, = read_rows(path/'initialize.jsonl')
        profile = load(path/'profile.json')
        self.digest = sha256((path/'profile.json').read_bytes()).hexdigest()
        equal([self.init['profileId'], self.init['profileSha256'], self.init['consensus']],
              ['configured-regtest-nu63', self.digest, profile['consensus']], 'checked deployment')
        provenance = load(path/'provenance.json')
        prior = provenance['prior']
        equal(prior, provenance['qualification']['identities'], 'retained source and execution identities')
        equal(prior['profileSha256'], self.digest, 'retained deployment')
        equal([s['revision'] for s in prior['sources'] if s['role'] == 'canopy'], [PIN], 'native source pin')
        manifest = path/'corpus-manifest.json'
        corpus_index = path/'corpus-prefix.index.jsonl'
        controls = path/'corpus-controls.index.jsonl'
        equal(sha256(manifest.read_bytes()).hexdigest(), NU63_MANIFEST_SHA256, 'frozen NU63 manifest')
        equal(sha256(corpus_index.read_bytes()).hexdigest(), NU63_INDEX_SHA256, 'frozen NU63 corpus index')
        frozen = load(manifest)
        equal(sha256(controls.read_bytes()).hexdigest(), frozen['controlsSha256'], 'frozen control index')
        equal(self.digest, frozen['profileSha256'], 'frozen deployment')
        self.activations = profile['consensus']['activations']
        rows = read_rows(path/'prefix.index.jsonl')
        equal(rows, read_rows(corpus_index)[:LAST+1], 'original slice of configured corpus')
        equal([r['height'] for r in rows], list(range(LAST+1)), 'prefix cut inventory')
        self.originals = []
        for h, row in enumerate(rows):
            equal(row['path'], f'blocks/{h:010d}.raw', 'portable raw block path')
            block = read_original((path/row['path']).read_bytes())
            equal([block.raw_sha256, block.block_hash, block.parent_hash],
                  [row['rawSha256'], row['blockHash'], self.originals[-1].block_hash if h else ZERO], 'original prefix')
            self.originals.append(block)
        equal(self.init['block']['rawSha256'], self.originals[0].raw_sha256, 'original genesis')
        reference_rows = read_rows(path/'reference.jsonl')
        equal([r['height'] for r in reference_rows], [h for h in frozen['selectedSnapshots'] if h <= LAST],
              'reference cut inventory')
        self.references = {r['height']: r for r in reference_rows}
        for h, row in self.references.items():
            check_reference(row, profile, provenance, h, self.originals[h].block_hash, self.digest)
        originals = read_rows(path/'canonical.jsonl')
        equal([row['height'] for row in originals], list(range(1, LAST+1)), 'canonical authorization inventory')
        self.canonical = {h: self.frame(f'original-{h}', h, self.originals[h], row)
                          for h, row in enumerate(originals, 1)}
        self.forks = fork_blocks(path, self.originals, self.references)
        self.bad = read_original((path/'rejected.raw').read_bytes())
        rejected_index, = (r for r in read_rows(controls) if r['path'] == 'controls/nu63-mixed-ironwood-proof-invalid.raw')
        equal(self.bad.raw_sha256, rejected_index['rawSha256'], 'original genuine proof-refusal bytes')
        rejected, = read_rows(path/'rejected.jsonl')
        self.rejected = self.frame('ironwood-proof-refusal', 424, self.bad, rejected, negative=True)
        equal(self.bad.parent_hash, self.originals[423].block_hash, 'rejection common parent')
        self.events, self.deltas = {}, {}
        for blocks in (enumerate(self.originals), self.forks.items()):
            for h, block in blocks:
                self.events[block.block_hash], self.deltas[block.block_hash] = original_effects(block, h)
        self.check_retained_native()

    def frame(self, label, h, block, row, negative=False):
        before, after = row['prepare'], row['accepted']
        equal(before['block']['rawSha256'], block.raw_sha256, 'captured prepare source')
        equal(after['outcome'], 'rejected' if negative else 'accepted', 'captured worker disposition')
        if not negative:
            equal([after['height'], after['blockHash']], [h, block.block_hash], 'captured worker admission')
        receipt_identity(row['finalize'], block, h, self.digest, negative=negative)
        return dict(request=request(label, h, block.raw), finalize=row['finalize'], receivedAt=before['receivedAt'])

    def check_retained_native(self):
        sent = read_rows(self.path/'retained-native.input.jsonl')
        got = read_rows(self.path/'retained-native.output.jsonl')
        check_hello(sent[0], got[0], self.digest)
        observed = {}
        for i in range(1, len(sent), 2):
            p, e = sent[i:i+2]
            projection, result = got[i:i+2]
            check_native_pair(p, e, projection, result)
            raw = p['rawBlock']
            require(raw not in observed, 'duplicate retained native occurrence')
            observed[raw] = [r for r in result['receipts'] if r['job']['kind'] in (11, 14, 15, 17)]
        frames = [self.canonical[h] for h in (420, 424, 428)] + [self.rejected]
        expected = {f['request']['sourceHex']: [r for r in f['finalize']['receipts'] if r['job']['kind'] in (11, 14, 15, 17)]
                    for f in frames}
        equal(observed, expected, 'retained genuine proof and rejection observations')
        require({11, 15} <= {r['job']['kind'] for r in expected[self.originals[424].raw.hex()]}, 'missing dual proof checks')


def check_hello(sent, got, profile):
    equal(sent, dict(schemaVersion=2, command='hello'), 'native identity request')
    equal([got['outcome'], got['profileId'], got['profileSha256'], got['sourcePin']],
          ['ok', 'configured-regtest-nu63', profile, PIN], 'native identity response')


def check_native_pair(p, e, projection, result):
    equal([p['command'], e['command'], projection['outcome'], result['outcome']],
          ['project', 'execute', 'ok', 'ok'], 'native project/execute')
    b = read_original(bytes.fromhex(p['rawBlock']))
    equal([projection['block'][k] for k in ('rawSha256', 'hash', 'parentHash')],
          [b.raw_sha256, b.block_hash, b.parent_hash], 'native original projection')
    receipts = result['receipts']
    require(receipts, 'empty native result')
    jobs = [r['job'] for r in receipts]
    expected = e['jobs']
    require(jobs == expected[:len(jobs)] and (len(jobs) == len(expected) or receipts[-1]['ok'] is False),
            'native primitive receipt coverage')


def wire(value):
    node = bytes.fromhex(value)
    require(len(node) == 32 and node.hex() == value, 'noncanonical raw node encoding')
    return node


def displayed(value):
    return wire(value)[::-1].hex()


def table_map(rows):
    table = {}
    for level, left, right, value in rows:
        require(type(level) is int and 0 <= level < 32, 'wrong CRH level')
        for node in (left, right, value):
            wire(node)
        key = level, left, right
        require(key not in table, 'duplicate CRH preimage')
        table[key] = value
    return table


def padded(leaves, table):
    """Independent level-wise finite reference; pad only one sibling per layer."""
    empty = '02' + '00' * 31
    levels = []
    for level in range(32):
        row = leaves + [empty] if len(leaves) % 2 else leaves
        levels.append((row, empty))
        leaves = [table[level, row[i], row[i+1]] for i in range(0, len(row), 2)]
        empty = table[level, empty, empty]
    return (leaves[0] if leaves else empty), levels


def model(events, query, height):
    cut, begin, end, position = [query[k] for k in ('cut', 'start', 'end', 'position')]
    bounded = 0 <= cut <= height
    prefix = [event for event in events if event['height'] <= cut] if bounded else []
    leaf = prefix[position] if position < len(prefix) else None
    if not bounded or not 0 <= begin <= end <= cut:
        return prefix, leaf, dict(status='invalid')
    hit = next((e for e in events if begin < e['height'] <= end and e['nullifier'] == query['nullifier']), None)
    return prefix, leaf, dict(status='absent') if hit is None else dict(status='present', occurrence=hit)


def compare_sdk(query, events, sdk, height):
    table = table_map(sdk['table'])
    equal(len(sdk['paths']), len(query), 'SDK path inventory')
    frontiers = {}
    for pool in POOLS:
        leaves = [e['commitment'] for e in events[pool]]
        root, layers = padded(leaves, table)
        equal(sdk['roots'][pool], [padded(leaves[:n], table)[0] for n in range(len(leaves))] + [root],
              pool + ' SDK/source prefix root')

        def node_at(start, width):
            return read_node(wire(layers[width.bit_length()-1][0][start//width]))

        frontiers[pool] = encode_frontier(len(leaves), node_at, DEPTH).hex()
    expected = []
    for q, sdk_path in zip(query, sdk['paths'], strict=True):
        prefix, leaf, absence = model(events[q['pool']], q, height)
        path = None
        if leaf is not None:
            root, layers = padded([e['commitment'] for e in prefix], table)
            i = q['position']
            neighbors = [(i >> level) ^ 1 for level in range(32)]
            siblings = [row[j] if j < len(row) else empty for j, (row, empty) in zip(neighbors, layers, strict=True)]
            path = dict(position=i, root=root, siblings=siblings)
            equal(sdk_path, path, 'independent SDK inclusion path')
            path |= {k: v for k, v in leaf.items() if k != 'nullifier'}
        else:
            equal(sdk_path, None, 'SDK did not accept a padded position')
        expected.append(dict(path=path, absence=absence))
    return expected, table, frontiers


def check_witness_source(source, scope, roots, events, label):
    equal(source, dict(scope, status='ok', pools={pool: dict(root=roots[pool][-1], events=events[pool])
                                                  for pool in POOLS}), label + ' exact live source')


def expected_state(scope, activations, events, balances, roots, frontiers):
    """Selected branch only. Register block-end roots, never intermediate Action roots."""
    pools, maps = {}, {}
    for pool, upgrade in (('orchard', 'nu5'), ('ironwood', 'nu6_3')):
        start = activations[upgrade]
        require(type(start) is int, f'{pool}: unsupported activation schedule')
        stream = events[pool]
        equal(displayed(roots[pool][0]), EMPTY_ROOT, pool + ' prescribed initial root')
        anchors = {EMPTY_ROOT}
        nullifiers = []
        for n, event in enumerate(stream, 1):
            h = event['height']
            require(start <= h <= scope['height'], f'{pool}: Action outside active cuts')
            if n == len(stream) or stream[n]['height'] != h:
                anchors.add(displayed(roots[pool][n]))
            nullifiers.append(displayed(event['nullifier']))
        require(len(set(nullifiers)) == len(stream), pool + ' repeated source nullifier')
        maps[pool+'Anchors'] = {a: a for a in anchors}
        maps[pool+'Nullifiers'] = {n: n for n in nullifiers}
        pools[pool] = dict(active=scope['height'] >= start, root=displayed(roots[pool][-1]),
                           frontier=frontiers[pool], leafCount=len(stream), valueBalance=balances[pool])
    return dict(scope=scope, pools=pools, maps=maps)


def check_summary(summary, expected, label):
    """Compatibility snapshots omit dormant inventories and their scalars."""
    fields = dict(expected['scope'], inactiveComponents=[])
    for pool, info in expected['pools'].items():
        if not info['active']:
            fields['inactiveComponents'].append(pool)
        for key in ('root', 'frontier', 'leafCount', 'valueBalance'):
            name = pool+key[0].upper()+key[1:]
            if info['active']:
                fields[name] = info[key]
            else:
                require(name not in summary, f'{label}: dormant field {name}')
    equal({k: summary[k] for k in fields if k in summary}, fields, label)


def check_published(state, expected, label):
    """Compare only installed coordinates, not generation, progress or pending ownership."""
    owner = label + ' published state'
    require(isinstance(state, dict) and isinstance(state.get('modern'), dict)
            and isinstance(state.get('maps'), dict), owner + ' unavailable')
    modern = state['modern']
    scope = dict(expected['scope'], schemaVersion=2)
    equal({k: modern[k] for k in scope if k in modern}, scope, owner)
    equal(modern.get('pools'), expected['pools'], owner + '.pools')
    maps = expected['maps']
    for name, entries in maps.items():
        rows = _pairs(state['maps'].get(name), owner + '.' + name)
        equal(dict(rows), entries, owner + '.' + name)
    counts = {name: len(entries) for name, entries in maps.items()}
    equal(modern.get('counts'), counts, owner + '.counts')
    require(array(modern.get('pages')), owner + ' pages unavailable')
    pages = _snapshot_pages(counts, modern['pages'], owner, page_size=256)
    summary, compat = _snapshot(state.get('snapshot'), owner, pool_effects=True)
    check_summary(summary, expected, owner + '.snapshot')
    for name, entries in maps.items():
        equal(read_hash_map(pages[name], name), entries, owner + '.pages.' + name)
        if name in compat:
            equal(read_hash_map(compat[name], name), entries, owner + '.snapshot.' + name)


_WITNESS_ENVELOPE = dict(progress=0, publication=None, attempts=[],
                         diagnostics=dict(retained=0, dropped=0, retainedBytes=0, spoolBytes=0))


def _branch_reply(report, query, label, mutation=None):
    row = report.body if mutation is None else mutation(fixture_copy(report.body))
    op = query.get('op') if query is not None else None
    if op not in ('witnessSource', 'witness'):
        return row

    # These commands return a witness of the installed state, not a publication
    # or a checker attempt. All non-envelope fields reach the exact comparator.
    outcome = report.outcome
    equal(outcome.get('operation'), op, label + ' read-only outcome.operation')
    equal(outcome['committed'], False, label + ' read-only outcome.committed')
    equal(row.get('generation'), outcome['owner'][0], label + ' read-only generation')
    return _strict_projection(row, _WITNESS_ENVELOPE, label + ' read-only envelope')


class Live:
    def __init__(self, path, commands):
        self.path, self.commands, self.results = path, commands, {}
        self.stack = ExitStack()
        self.processes = {}
        self.logs = {}
        self.branch = HistoricalReader()

    def __enter__(self):
        self.stack.__enter__()
        for name in ('branch', 'native', 'sdk'):
            prefix = '' if name == 'branch' else name + '.'
            self.logs[name] = [self.stack.enter_context((self.path/f'{prefix}{part}.jsonl').open('xb'))
                               for part in ('input', 'output')]
            error = self.stack.enter_context((self.path/f'{prefix}stderr.log').open('xb'))
            self.logs[name].append(error)
            if name != 'sdk':
                process = subprocess.Popen(self.commands[name], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                           stderr=error, cwd=ROOT/'lean')
                self.processes[name] = process
        self.steps = self.stack.enter_context((self.path/'steps.jsonl').open('xb'))
        return self

    def exchange(self, name, label, query):
        sent, got, err = self.logs[name]
        if query is not None:
            raw = encode(query)
            sent.write(raw)
            sent.flush()
        self.steps.write(encode(dict(actor=name, label=label)))
        self.steps.flush()
        if name == 'sdk':
            run = subprocess.run(self.commands[name], input=raw, stdout=subprocess.PIPE, stderr=err, timeout=30, check=True)
            data = run.stdout.rstrip(b'\n') + b'\n'
        else:
            process = self.processes[name]
            if query is not None:
                process.stdin.write(raw)
                process.stdin.flush()
            if name == 'branch':
                return _branch_reply(self.branch.read(process.stdout, query, capture=got), query, label)
            data = process.stdout.readline()
        require(data, f'{name} closed before {label}; see capture stderr')
        got.write(data)
        got.flush()
        row, = records(data)
        return row

    def __exit__(self, typ, value, tb):
        try:
            for name, process in self.processes.items():
                process.stdin.close()
                if typ is not None:
                    process.terminate()
                self.results[name] = process.wait(timeout=30)
                if typ is None:
                    if name == 'branch':
                        self.branch.finish(process.stdout, capture=self.logs[name][1])
                        self.branch.exited(self.results[name])
                    else:
                        require(self.results[name] == 0 and not process.stdout.read(1), f'{name}: abnormal exit')
                process.stdout.close()
        finally:
            self.stack.__exit__(typ, value, tb)


class Replay:
    def __init__(self, path, overrides=()):
        self.steps = iter_rows(path/'steps.jsonl')
        self.logs = {}
        for name in ('branch', 'native', 'sdk'):
            prefix = '' if name == 'branch' else name + '.'
            sent, received = (path/f'{prefix}{part}.jsonl' for part in ('input', 'output'))
            self.logs[name] = [iter_rows(sent), iter_reports(received, iter_rows(sent))
                               if name == 'branch' else iter_rows(received)]
        self.overrides = dict(overrides)

    def exchange(self, name, label, query):
        equal(next(self.steps, None), dict(actor=name, label=label), 'recorded step order')
        sent, got = self.logs[name]
        if query is not None:
            equal(next(sent, None), query, label + ' request')
        row = next(got, None)
        require(row is not None, label + ' missing reply')
        mutation = self.overrides.get((name, label))
        if name == 'branch':
            return _branch_reply(row, query, label, mutation)
        return row if mutation is None else mutation(deepcopy(row))

    def finish(self):
        require(next(self.steps, None) is None and all(next(stream, None) is None
                for streams in self.logs.values() for stream in streams), 'unconsumed campaign rows')


class Campaign:
    def __init__(self, source, io):
        self.source, self.io = source, io
        self.generation, self.path, self.handles = 0, [source.originals[0]], []
        self.table = {}
        self.counts = dict(witnesses=0, paths=0, intervals=dict(absent=0, invalid=0, present=0))
        self.verified = None
        self.observation = self.io.exchange('branch', 'genesis', None)
        equal([self.observation[k] for k in ('status', 'height', 'tip', 'generation', 'head')],
              ['initialized', 0, self.path[0].block_hash, 0, None], 'checked branch genesis')
        native = dict(schemaVersion=2, command='hello')
        check_hello(native, self.io.exchange('native', 'hello', native), source.digest)

    @property
    def height(self):
        return len(self.path)-1

    def native(self, label, block, jobs):
        p = dict(schemaVersion=2, command='project', rawBlock=block.raw.hex())
        e = dict(schemaVersion=2, command='execute', jobs=jobs)
        projection = self.io.exchange('native', label + '-project', p)
        result = self.io.exchange('native', label + '-execute', e)
        check_native_pair(p, e, projection, result)
        return result['receipts']

    def write(self, label, op, blocks=(), add=(), *, undo=None, completion=None, refusal=None, private=0, observe=True):
        require(self.observation is None, label + ' previous publication unchecked')
        old = self.generation
        cmd = dict(op=op, generation=old, blocks=list(blocks), observe=observe)
        if undo is not None:
            cmd['undo'] = self.handles[-undo:][::-1]
        if completion is not None:
            cmd['completion'] = dict(owner=old, response=completion)
        row = self.io.exchange('branch', label, cmd)
        if refusal:
            self.generation += private + 1
        elif op != 'prepare':
            if undo is not None:
                del self.path[-undo:]
                del self.handles[-undo:]
            self.path.extend(add)
            self.handles.extend(range(old+1, old+1+len(add)))
            self.generation += max(1, len(add))
        expected = ['refused' if refusal else 'ok', refusal or 'ok', self.generation, self.height,
                    self.path[-1].block_hash, self.handles[-1] if self.handles else None,
                    private if refusal else len(add), old if op == 'prepare' else None]
        equal([row[k] for k in ('status', 'code', 'generation', 'height', 'tip', 'head', 'progress', 'pending')],
              expected, label)
        if observe:
            if self.height:
                equal(row['occurrence']['sourceHex'], self.path[-1].raw.hex(), label + ' installed original')
            if refusal:
                require(self.verified is not None, label + ' no verified parent')
                equal(self.verified['scope'], self.scope(), label + ' verified parent')
                check_published(row.get('state'), self.verified, label)
            else:
                # Not a baseline until witness() reconstructs this selected cut.
                self.observation = row
        else:
            equal(row['state'], None, label + ' unobserved state')
        return row

    def advance(self, h, *, observe=False):
        block, frame = self.source.originals[h], self.source.canonical[h]
        frame = self.refresh(frame, block)
        self.write(f'advance-{h}', 'advance', [frame], [block], observe=observe)

    def prepare(self, h, frame):
        row = self.write('prepare-' + frame['request']['id'], 'prepare', [frame], observe=False)
        jobs = row['jobs']
        require(jobs and jobs[0]['height'] == h and jobs[0]['kind'] == 0, 'genuine prepared header job')
        return jobs

    def load_fork(self, h):
        block = self.source.forks[h]
        canonical = self.source.canonical[h]
        frame = dict(request=request(f'fork-{h}', h, block.raw), receivedAt=canonical['receivedAt'],
                     finalize=dict(schemaVersion=2, command='finalize', receipts=[]))
        jobs = self.prepare(h, frame)
        return self.authorize(frame, h, block, jobs)

    def refresh(self, frame, block, fresh=()):
        """Replay the same original jobs for trace fields added since the capture."""
        def needed(receipt):
            j = receipt['job']
            if block.transactions[j['txIndex']].format in ('v5', 'v6'):
                field = {6: 'saplingAuthorization', 10: 'saplingRecovery', 17: 'ironwoodRecovery'}.get(j['kind'])
                if field and field not in receipt:
                    return field
            return None

        def slot(job):
            return job['txIndex'], job['kind']

        prior = frame['finalize']['receipts']
        additions = {slot(r['job']): r for r in fresh}
        missing = [r['job'] for r in prior if needed(r) and slot(r['job']) not in additions]
        if missing:
            additions.update((slot(r['job']), r)
                             for r in self.native(frame['request']['id'] + '-traces', block, missing))
        updated = []
        for receipt in prior:
            field = needed(receipt)
            if field:
                new = additions[slot(receipt['job'])]
                require(new.get(field), f'missing fresh {field} observation')
                equal({k: v for k, v in new.items() if k != field}, receipt, 'fresh and retained trace summary')
                receipt = new
            updated.append(receipt)
        return dict(frame, finalize=dict(frame['finalize'], receipts=updated))

    def authorize(self, frame, h, block, jobs, *, retained=False):
        if retained:
            expected = [r for r in frame['finalize']['receipts'] if r['job']['kind'] in (0, 11, 14, 15, 17)]
            selected = [j for j in jobs if j['kind'] in (0, 11, 14, 15, 17)]
            equal(selected, [r['job'] for r in expected], 'fresh and retained authorization jobs')
            fresh = self.native(frame['request']['id'], block, selected)
            equal([(r['job'], r['ok'], r['code']) for r in fresh],
                  [(r['job'], r['ok'], r['code']) for r in expected], 'fresh independent authorization')
            frame = self.refresh(frame, block, fresh)
        else:
            fresh = self.native(frame['request']['id'], block, jobs)
            frame = dict(frame, finalize=dict(frame['finalize'], receipts=fresh))
        receipt_identity(frame['finalize'], block, h, self.source.digest)
        return frame

    def scope(self):
        return dict(height=self.height, tip=self.path[-1].block_hash, profileSha256=self.source.digest)

    def effects(self):
        pools = {p: [] for p in POOLS}
        balances = dict.fromkeys(POOLS, 0)
        for block in self.path[1:]:
            for pool, stream in self.source.events[block.block_hash].items():
                pools[pool].extend(stream)
                balances[pool] += self.source.deltas[block.block_hash][pool]
        return pools, balances

    def witness(self, label, *, common=None, stale=None, controls=False):
        height, generation, tip = self.height, self.generation, self.path[-1].block_hash
        scope = dict(generation=generation, cut=height, tip=tip)
        source = self.io.exchange('branch', label + '-source', dict(op='witnessSource'))
        events, balances = self.effects()
        original = self.source.originals
        query = []

        def interval(pool, cut, pos, a, b, nullifier=ZERO):
            query.append(dict(pool=pool, cut=cut, position=pos, start=a, end=b, nullifier=nullifier))

        for pool in POOLS:
            leaf_count = len(events[pool])
            for i in sorted({0, leaf_count//2, max(0, leaf_count-1), leaf_count}):
                interval(pool, height, i, 0, height)
            interval(pool, height, 0, height, height)
            if height:
                interval(pool, height, 0, height, height-1)
                interval(pool, height, 0, 0, height+1)
            if leaf_count:
                hit = events[pool][-1]
                h, nf = hit['height'], hit['nullifier']
                for cut, pos, a, b in ((height, leaf_count-1, h-1, h), (height, leaf_count-1, 0, h-1),
                                       (height, leaf_count-1, h, height), (h-1, leaf_count-1, 0, h-1)):
                    interval(pool, cut, pos, a, b, nf)
                other = 'ironwood' if pool == 'orchard' else 'orchard'
                interval(other, height, 0, 0, height, nf)
            if common is not None:
                interval(pool, common, 0, 0, common)
                if common == 423:
                    for ev in self.source.events[original[424].block_hash][pool]:
                        interval(pool, height, leaf_count, 423, height, ev['nullifier'])

        checkpoints = [dict(pool=q['pool'], position=q['position'],
                            count=sum(e['height'] <= q['cut'] for e in events[q['pool']])) for q in query]
        sdk = self.io.exchange('sdk', label, dict(pools={p: [e['commitment'] for e in events[p]] for p in POOLS},
                                                  checkpoints=checkpoints))
        expected, actual_table, frontiers = compare_sdk(query, events, sdk, height)
        for key, result in actual_table.items():
            equal(self.table.setdefault(key, result), result, 'inconsistent cross-branch CRH result')
        check_witness_source(source, scope, sdk['roots'], events, label)
        selected = expected_state(self.scope(), self.source.activations, events, balances, sdk['roots'], frontiers)
        if self.observation is None:
            equal(selected, self.verified, label + ' retained parent')
        else:
            check_published(self.observation.get('state'), selected, label)
        if tip == original[height].block_hash:
            check_summary(self.source.references[height]['state'], selected, label + ' retained reference')
        table = [[*key, result] for key, result in sorted(self.table.items())]
        ask = dict(op='witness', generation=generation, table=table, queries=query)
        if stale is not None:
            equal(self.io.exchange('branch', label + '-stale', dict(ask, generation=stale)),
                  dict(scope, status='refused', code='stale'), label + ' retired live owner')
        if controls:
            empty = '02' + '00' * 31
            bad = [row if row[:3] != [0, empty, empty] else [0, empty, empty, empty] for row in table]
            require(bad != table, 'missing separating malformed-hash control')
            negatives = [('missing-table', {k: v for k, v in ask.items() if k != 'table'}),
                         ('empty-table', dict(ask, table=[])),
                         ('bad-level', dict(ask, table=[[32, *table[0][1:]]] + table)),
                         ('bad-hash', dict(ask, table=bad)),
                         ('future-cut', dict(ask, queries=[dict(query[0], cut=height+1)]))]
            for kind, changed in negatives:
                equal(self.io.exchange('branch', label + '-' + kind, changed),
                      dict(scope, status='refused', code='unavailable'), label + ' unavailable ' + kind)
        answer = self.io.exchange('branch', label, ask)
        equal(answer, dict(scope, status='ok', results=expected), label + ' exact witness/absence')
        self.verified, self.observation = selected, None
        self.counts['witnesses'] += 1
        for result in expected:
            self.counts['paths'] += int(result['path'] is not None)
            self.counts['intervals'][result['absence']['status']] += 1


def schedule(inputs, io):
    c = Campaign(inputs, io)
    c.witness('genesis-empty')
    for h in range(1, 108):
        c.advance(h, observe=h == 107)
    c.witness('before-orchard-activation')
    # The current granular provider starts at NU5. Fork from its genuine
    # pre-activation parent rather than relabelling pre-NU5 receipts.
    fork108 = c.load_fork(108)
    c.write('install-at-nu5', 'resume', add=[inputs.forks[108]], completion=fork108)
    c.witness('orchard-activation-fork', common=107)
    first = c.refresh(inputs.canonical[108], inputs.originals[108])
    c.write('restore-at-nu5', 'switch', [first], [inputs.originals[108]], undo=1)
    c.witness('original-cut-108')
    for h in range(109, 419):
        c.advance(h, observe=h == 418)
    c.witness('original-cut-418')
    fork419 = c.load_fork(419)
    c.write('install-pre-activation-fork', 'resume', add=[inputs.forks[419]], completion=fork419)
    c.witness('pre-activation-fork')
    c.write('switch-original-419', 'switch', [inputs.canonical[419]], [inputs.originals[419]], undo=1)
    c.witness('before-ironwood-activation')
    activation = inputs.canonical[420]
    activation_jobs = c.prepare(420, activation)
    activation = c.authorize(activation, 420, inputs.originals[420], activation_jobs, retained=True)
    c.write('finalize-activation', 'resume', add=[inputs.originals[420]], completion=activation)
    c.witness('activated-ironwood')
    active_owner = c.generation
    c.write('back-across-activation', 'switch', [fork419], [inputs.forks[419]], undo=2)
    c.witness('activation-rewound', common=418)
    c.write('republish-across-activation', 'switch', [inputs.canonical[419], activation],
            [inputs.originals[419], inputs.originals[420]], undo=1)
    c.witness('activation-restored', common=418, stale=active_owner)
    for h in (421, 422, 423):
        c.advance(h, observe=True)
        c.witness(f'original-cut-{h}')
    scope = c.generation
    old = [r for r in inputs.rejected['finalize']['receipts'] if r['job']['kind'] in (11, 15)]
    fresh = c.native('proof-refusal', inputs.bad, [r['job'] for r in old])
    equal([[r[k] for k in ('job', 'ok', 'code')] for r in fresh],
          [[r[k] for k in ('job', 'ok', 'code')] for r in old], 'fresh Ironwood proof rejection')
    c.write('reject-genuine-ironwood-proof', 'advance', [inputs.rejected], refusal='finish')
    c.witness('refused-proof-parent-retained', stale=scope)
    dual = inputs.canonical[424]
    jobs = c.prepare(424, dual)
    dual = c.authorize(dual, 424, inputs.originals[424], jobs, retained=True)
    c.write('finalize-dual-pool', 'resume', add=[inputs.originals[424]], completion=dual)
    c.witness('dual-pool', common=423, controls=True)
    require(all(c.verified['pools'][p]['valueBalance'] > 0 for p in POOLS), 'zero live pool balance')
    dual_owner = c.generation
    c.write('detach-dual-pool', 'detach', undo=1)
    c.witness('detached-dual-pool', common=423)
    alternative = c.load_fork(424)
    c.write('install-post-activation-fork', 'resume', add=[inputs.forks[424]], completion=alternative)
    c.witness('post-activation-fork', common=423)
    c.write('switch-original-424', 'switch', [dual], [inputs.originals[424]], undo=1)
    c.witness('repeat-424-original', common=423, stale=dual_owner)
    c.advance(425, observe=True)
    c.witness('healthy-before-atomic-failure')
    before = c.generation
    c.write('reject-after-private-switch-step', 'switch', [alternative, inputs.canonical[425]], undo=2,
            refusal='prepare', private=1)
    c.witness('failed-switch-retains-original', common=423, stale=before)
    for h in (426, 427, 428):
        c.advance(h, observe=True)
        c.witness(f'healthy-cut-{h}')
    equal(sorted({e['transactionIndex'] for e in c.effects()[0]['ironwood'] if e['height'] == 428}), [1, 2],
          'multiple genuine Ironwood transactions at H428')
    close = dict(schemaVersion=2, command='close')
    equal(c.io.exchange('native', 'close', close), dict(schemaVersion=2, outcome='closed'), 'native close')
    return c.counts


def run(args):
    inputs = Inputs(args.inputs)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    executables = {name: getattr(args, name).resolve(strict=True)
                   for name in ('branch', 'sha', 'blake', 'native', 'sdk')}
    commands = {
        'branch': [executables['branch'], executables['sha'], executables['blake'], executables['native'],
                   (args.inputs/'initialize.jsonl').resolve(), 'native'],
        'native': [executables['native'], '--primitives', '--profile', (args.inputs/'profile.json').resolve(),
                   '--prefix-index', (args.inputs/'prefix.index.jsonl').resolve()],
        'sdk': [executables['sdk']],
    }
    with Live(out, commands) as io:
        counts = schedule(inputs, io)
    put(out/'launch.json', dict(architecture=platform.machine(),
                               commands={a: [arg.name if isinstance(arg, Path) else arg for arg in v]
                                         for a, v in commands.items()},
                               executables={name: binary_identity(path) for name, path in executables.items()},
                               exits=io.results, counts=counts))
    print(counts)


def verify(args):
    inputs = Inputs(args.inputs)
    replay = Replay(args.output)
    counts = schedule(inputs, replay)
    replay.finish()
    launch = load(args.output/'launch.json')
    equal(launch['exits'], dict(branch=0, native=0), 'completed actors')
    equal(launch['counts'], counts, 'comparison inventory')
    print(counts)


def challenge(args):
    """Rebind individual observations: none of these rely on archive hash failures."""
    inputs = Inputs(args.inputs)
    sdk_steps = (step for step in read_rows(args.output/'steps.jsonl') if step['actor'] == 'sdk')
    dual, = (row for step, row in zip(sdk_steps, read_rows(args.output/'sdk.output.jsonl'), strict=True)
             if step['label'] == 'dual-pool')
    orchard = [e['commitment'] for b in inputs.originals[1:425] for e in inputs.events[b.block_hash]['orchard']]
    table = table_map(dual['table'])
    root, layers = padded(orchard, table)
    i = len(orchard)
    siblings = []
    value = '02' + '00' * 31
    for level, (row, empty) in enumerate(layers):
        j = (i >> level) ^ 1
        neighbor = row[j] if j < len(row) else empty
        left, right = (neighbor, value) if (i >> level) & 1 else (value, neighbor)
        value = table[level, left, right]
        siblings.append(neighbor)
    equal(value, root, 'padded control still satisfies the root equation')

    def wrong_sibling(row):
        path = next(p for p in row['paths'] if p is not None)
        path['siblings'].reverse()
        return row

    def padding_witness(row):
        results = row['results']
        original = next(r['path'] for r in results if r['path'] is not None)
        padded = next(r for r in results if r['path'] is None)
        padded['path'] = dict(original, position=i, commitment='02' + '00' * 31, root=root, siblings=siblings)
        return row

    def wrong_origin(row):
        witness = next(r['path'] for r in row['results'] if r['path'] is not None)
        witness['actionIndex'] += 1
        return row

    def hide_nullifier(row):
        hit = next(r for r in row['results'] if r['absence']['status'] == 'present')
        hit['absence'] = dict(status='absent')
        return row

    def stale_success(row):
        return {k: v for k, v in row.items() if k != 'code'} | dict(status='ok', results=[])

    def swap_sources(row):
        p = row['pools']
        p['orchard'], p['ironwood'] = p['ironwood'], p['orchard']
        return row

    branch_steps = (step['label'] for step in iter_rows(args.output/'steps.jsonl') if step['actor'] == 'branch')
    branch_reports = iter_reports(args.output/'output.jsonl', iter_rows(args.output/'input.jsonl'))
    prior, = (report.body for label, report in zip(branch_steps, branch_reports, strict=True) if label == 'dual-pool')
    activation = inputs.originals[420]
    flags = parse_v6(activation.raw, *activation.transactions[0].interval)['ironwood']['flags']['value']
    require(not flags & 1, 'disabled-spend fixture changed')

    def disabled(row):
        # Drop the same spend-disabled Action from the recorded inclusion
        # and occurrence answers. Both are still prescribed by the bytes.
        removed_path = removed_hit = False
        for item in row['results']:
            if item['path'] is not None and item['path']['height'] == 420:
                item['path'] = None
                removed_path = True
            if item['absence'].get('occurrence', {}).get('height') == 420:
                item['absence'] = dict(status='absent')
                removed_hit = True
        require(removed_path and removed_hit, 'disabled-spend control did not reach both producers')
        return row

    def wrong_root(row):
        row['results'][0]['path']['root'] = ZERO
        return row

    def corrupt_frontier(row):
        row['state']['modern']['pools']['orchard']['frontier'] = '000000'
        return row

    def erase_old_anchors(row):
        state = row['state']
        current = state['modern']['pools']['ironwood']['root']
        anchors = state['maps']['ironwoodAnchors']
        require(len(anchors) > 1 and [current, current] in anchors, 'missing historical anchor control')
        state['maps']['ironwoodAnchors'] = [[current, current]]
        return row

    def deactivate(row):
        row['state']['modern']['pools']['ironwood']['active'] = False
        return row

    def abandoned_anchor(row):
        anchor = inputs.references[424]['state']['orchardRoot']
        anchors = row['state']['maps']['orchardAnchors']
        require([anchor, anchor] not in anchors, 'sibling did not separate the anchor sets')
        anchors.append([anchor, anchor])
        return row

    def stale_cache(row):
        # Keep the new tip/generation and whole result inventory. Substitute
        # only the old path for the same pool and position at the same height.
        row['results'][0]['path'] = prior['results'][0]['path']
        return row

    failure = 'reject-after-private-switch-step'
    variants = [
        ('failed-switch-frontier', 'branch', failure, corrupt_frontier, 'published state.pools.orchard.frontier'),
        ('failed-switch-old-anchors', 'branch', failure, erase_old_anchors, 'published state.ironwoodAnchors'),
        ('failed-switch-activation', 'branch', failure, deactivate, 'published state.pools.ironwood.active'),
        ('failed-proof-frontier', 'branch', 'reject-genuine-ironwood-proof', corrupt_frontier,
         'published state.pools.orchard.frontier'),
        ('abandoned-anchor', 'branch', 'install-post-activation-fork', abandoned_anchor, 'published state.orchardAnchors'),
        ('wrong-path-root', 'branch', 'dual-pool', wrong_root, 'exact witness/absence.results[0].path.root'),
        ('sdk-sibling-order', 'sdk', 'dual-pool', wrong_sibling, 'independent SDK inclusion path'),
        ('padding-membership', 'branch', 'dual-pool', padding_witness, 'exact witness/absence'),
        ('wrong-original-action', 'branch', 'repeat-424-original', wrong_origin, 'exact witness/absence'),
        ('suppress-nullifier-hit', 'branch', 'failed-switch-retains-original', hide_nullifier, 'exact witness/absence'),
        ('stale-at-repeat-tip', 'branch', 'repeat-424-original-stale', stale_success, 'retired live owner'),
        ('pool-source-swapped', 'branch', 'post-activation-fork-source', swap_sources, 'exact live source.pools'),
        ('disabled-action-omitted', 'branch', 'activated-ironwood', disabled, 'exact witness/absence'),
        ('same-height-wrong-cache', 'branch', 'post-activation-fork', stale_cache, 'exact witness/absence'),
    ]
    failures = {}
    for control, actor, label, mutate, reason in variants:
        bound = {}

        def rebind(row):
            original = canonical_sha(row)
            changed = mutate(row)
            bound['originalSha256'] = original
            bound['changedSha256'] = canonical_sha(changed)
            require(bound['originalSha256'] != bound['changedSha256'], 'nonseparating control')
            return changed

        replay = Replay(args.output, [((actor, label), rebind)])
        try:
            schedule(inputs, replay)
        except QualificationError as error:
            require(reason in str(error) and bound, f'{control}: unrelated failure: {error}')
            failures[control] = dict(actor=actor, step=label, refusal=str(error), **bound)
        else:
            raise ValueError(f'{control}: reader admitted changed observation')

    # Change just one declaration on the actual retained actor. The positive
    # row has already passed this same comparison in Inputs.
    profile = load(args.inputs/'profile.json')
    provenance = load(args.inputs/'provenance.json')
    original = inputs.references[424]
    for control, field, reason in (
            ('reference-component', 'component', 'canopy-reference.componentSha256.ironwoodAnchors'),
            ('reference-count', 'identity', 'canopy-reference.identity.ironwoodLeafCount'),
            ('reference-actor', 'source', "unregistered 'invented-reference'")):
        changed = deepcopy(original)
        actor, = (r for r in changed['snapshots'] if r['source'] == 'canopy-reference')
        if field == 'component':
            component, = (r for r in actor['snapshot']['componentSha256'] if r['component'] == 'ironwoodAnchors')
            component['sha256'] = ZERO
        elif field == 'identity':
            actor['snapshot']['identity']['ironwoodLeafCount'] = 999
        else:
            actor['source'] = 'invented-reference'
        require(changed != original, f'{control}: nonseparating control')
        try:
            check_reference(changed, profile, provenance, 424, inputs.originals[424].block_hash, inputs.digest)
        except ValueError as error:
            require(reason in str(error), f'{control}: unrelated failure: {error}')
            failures[control] = dict(actor='canopy-reference', step='H424', refusal=str(error),
                                     originalSha256=sha256(encode(original)).hexdigest(),
                                     changedSha256=sha256(encode(changed)).hexdigest())
        else:
            raise ValueError(f'{control}: reader admitted changed reference')
    put(args.report, failures)
    print(f'{len(failures)} evidence mutations refused')


def main():
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    prepare = commands.add_parser('stage', help='stage and mine a portable original/alternate input slice')
    for key in ('corpus', 'runtime', 'profile', 'miner', 'output'):
        prepare.add_argument('--'+key, type=Path, required=True)
    prepare.set_defaults(action=stage)
    execute = commands.add_parser('run', help='run an actual branch actor and the locked SDK comparison')
    execute.add_argument('inputs', type=Path)
    execute.add_argument('output', type=Path)
    for key in ('branch', 'sha', 'blake', 'native', 'sdk'):
        execute.add_argument('--'+key, type=Path, required=True)
    execute.set_defaults(action=run)
    review = commands.add_parser('verify', help='reconsume a relocated original-byte campaign')
    review.add_argument('inputs', type=Path)
    review.add_argument('output', type=Path)
    review.set_defaults(action=verify)
    controls = commands.add_parser('challenge', help='challenge a positive replay with rebound semantic mutations')
    controls.add_argument('inputs', type=Path)
    controls.add_argument('output', type=Path)
    controls.add_argument('report', type=Path)
    controls.set_defaults(action=challenge)
    args = parser.parse_args()
    args.action(args)


if __name__ == '__main__':
    main()
