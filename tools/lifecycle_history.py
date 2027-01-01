#!/usr/bin/env python3
"""Observe and detachably read the configured-regtest shielded lifecycle route.

Cuts count accepted positive-height blocks (cut k is immediately after Hk).
Native receipts and observer/SDK answers are execution observations; chronological
and candidate comparisons are independent original-byte models. Link coordinates
select controlled qualification cases, not a way to extract note openings.
"""
from argparse import ArgumentParser
from copy import deepcopy
from dataclasses import dataclass
from pathlib import Path
import os
import platform
import shlex
import subprocess
import sys

import orchard_action_reference as authorization
from branch_sessions import BranchRows, encode, iter_rows, read_rows
from historical_capture import require
from historical_note_tree_reference import DOMAIN, compression_message, read_node
from historical_v5_bytes import QualificationError, _strict_equal as equal
from lifecycle_actors import check_actors
from offline_config import strict_json
from review_transport import load
from report_transport import canonical_sha
from shielded_witness_history import (
    LAST, PIN, POOLS, ZERO, Campaign, Inputs, Live, Replay, binary_identity,
    check_published, check_summary, compare_sdk, displayed, expected_state, put, table_map,
)
from utxo_provenance_reference import replay_component

ROOT = Path(__file__).resolve().parents[1]
CASE = 'zpoon.configured-shielded-lifecycle-route.v1'


@dataclass(frozen=True)
class Link:
    pool: str
    creation: tuple[int, int, int]
    position: int
    anchor: int
    spend: tuple[int, int, int]


LINKS = {
    'orchard-older': Link('orchard', (407, 1, 0), 6, 407, (413, 1, 0)),
    'orchard-coinbase': Link('orchard', (412, 0, 0), 7, 412, (413, 2, 0)),
    'orchard-post-fix': Link('orchard', (413, 2, 0), 9, 419, (422, 1, 1)),
    'orchard-funded-fork': Link('orchard', (422, 1, 0), 12, 422, (424, 1, 0)),
    'ironwood-coinbase': Link('ironwood', (420, 0, 0), 0, 420, (421, 1, 0)),
    'ironwood-older': Link('ironwood', (421, 1, 0), 1, 421, (428, 1, 0)),
    'ironwood-funded-fork': Link('ironwood', (424, 1, 0), 2, 424, (426, 1, 0)),
    'ironwood-multiple-actions': Link('ironwood', (426, 1, 0), 3, 426, (428, 2, 0)),
}


def coordinate(event):
    return tuple(event[k] for k in ('height', 'transactionIndex', 'actionIndex'))


def query(pool, cut, position, start=0, end=None, nullifier=ZERO):
    return dict(pool=pool, cut=cut, position=position, start=start,
                end=cut if end is None else end, nullifier=nullifier)


def selected_path(path, event, position, role):
    require(path is not None, role + ' missing path')
    equal({k: path[k] for k in path if k not in ('root', 'siblings')},
          {'position': position, **{k: v for k, v in event.items() if k != 'nullifier'}},
          role + ' original occurrence')
    return path


class Capture(Live):
    def exchange(self, name, label, query):
        (self.path/'actor-step').write_text(label)
        return super().exchange(name, label, query)


class Journal:
    def __init__(self, path, capture=False, override=None):
        self.out = path.open('xb') if capture else None
        self.rows = None if capture else iter(read_rows(path))
        self.override = override

    def compare(self, label, expected):
        row = dict(step=label, evidence=expected)
        if self.out is not None:
            self.out.write(encode(row))
            return
        actual = next(self.rows, None)
        if self.override is not None and label == self.override[0]:
            actual = self.override[1](deepcopy(actual))
        equal(actual, row, label + ' lifecycle join')

    def finish(self):
        if self.out is None:
            require(next(self.rows, None) is None, 'unconsumed lifecycle observations')

    def __enter__(self):
        return self

    def __exit__(self, *_):
        if self.out is not None:
            self.out.close()


class Lifecycle(Campaign):
    def __init__(self, source, io, journal):
        super().__init__(source, io)
        self.journal = journal
        self.links = {}
        self.bound = {}
        self.auth = {}
        self.retained = {}
        self.scope_labels = set()
        self.counts = dict(observations=0, paths=0, intervals=dict(absent=0, present=0),
                           nativeAuthorizations=0, controlledLinks=0, candidateActions=0)
        consensus = load(source.path/'profile.json')['consensus']
        notes = load(source.path/'controlled-notes.json')
        equal(notes['scope'], 'controlled-fixture-prover-hints-not-consensus-facts', 'controlled source scope')
        self.utxos = replay_component(source.originals, genesis=source.originals[0],
                                      maturity=consensus['subsidy']['coinbaseMaturity'],
                                      max_money=consensus['subsidy']['maxMoney'])
        for name, link in LINKS.items():
            c = source.events[source.originals[link.creation[0]].block_hash][link.pool]
            s = source.events[source.originals[link.spend[0]].block_hash][link.pool]
            creation, = (e for e in c if coordinate(e) == link.creation)
            spend, = (e for e in s if coordinate(e) == link.spend)
            hint, = (r for r in notes['notes'] if
                     (r['pool'], r['spendHeight'], r['spendTx'], r['spendAction']) == (link.pool, *link.spend))
            equal([hint['createHeight'], hint['createTx'], hint['createAction'], hint['position'], hint['anchorCut']],
                  [*link.creation, link.position, link.anchor], name + ' controlled coordinates')
            equal([hint['cmx'], hint['rho'], hint['nullifier']],
                  [creation['commitment'], creation['nullifier'], spend['nullifier']], name + ' controlled public fields')
            require(type(hint['value']) is int and hint['value'] > 0, name + ' missing controlled nonzero value')
            self.bound[name] = creation, spend, hint

    def original(self, event):
        height, tx, _ = coordinate(event)
        block = self.source.originals[height]
        return dict(event, **block.record(height), transactionId=block.transactions[tx].txid,
                    transactionInterval=list(block.transactions[tx].interval))

    def inspect(self, label, asks, *, stale=None):
        events, balances = self.effects()
        scope = dict(generation=self.generation, cut=self.height, tip=self.path[-1].block_hash)
        source = self.io.exchange('branch', label + '-source', dict(op='witnessSource'))
        checkpoints = [dict(pool=q['pool'], position=q['position'],
                            count=sum(e['height'] <= q['cut'] for e in events[q['pool']])) for q in asks]
        sdk = self.io.exchange('sdk', label, dict(pools={p: [e['commitment'] for e in events[p]] for p in POOLS},
                                                 checkpoints=checkpoints))
        expected, table, frontiers = compare_sdk(asks, events, sdk, self.height)
        for key, result in table.items():
            equal(self.table.setdefault(key, result), result, 'cross-branch compression consistency')
        equal(source, dict(scope, status='ok', pools={p: dict(root=sdk['roots'][p][-1], events=events[p])
                                                      for p in POOLS}), label + ' exact live source')
        selected = expected_state(self.scope(), self.source.activations, events, balances, sdk['roots'], frontiers)
        if self.observation is None:
            equal(selected, self.verified, label + ' retained publication')
        else:
            check_published(self.observation.get('state'), selected, label)
        ref = self.source.references.get(self.height)
        if ref is not None and self.path[-1].block_hash == self.source.originals[self.height].block_hash:
            check_summary(ref['state'], selected, label + ' independent retained reference')
        request = dict(op='witness', generation=self.generation, queries=asks,
                       table=[[*k, result] for k, result in sorted(self.table.items())])
        if stale is not None:
            require(stale != self.generation, label + ' stale control did not retire')
            equal(self.io.exchange('branch', label + '-stale', dict(request, generation=stale)),
                  dict(scope, status='refused', code='stale'), label + '-stale retired live owner')
        answer = self.io.exchange('branch', label, request)
        equal(answer, dict(scope, status='ok', results=expected), label + ' exact witness/absence')
        self.verified, self.observation = selected, None
        self.scope_labels.add(label)
        self.counts['observations'] += 1
        for result in answer['results']:
            self.counts['paths'] += int(result['path'] is not None)
            self.counts['intervals'][result['absence']['status']] += 1
        return answer['results'], sdk['roots'], selected

    def fresh(self, height):
        block = self.source.originals[height]
        frame = self.source.canonical[height]
        jobs = self.prepare(height, frame)
        equal(jobs, [r['job'] for r in frame['finalize']['receipts']], 'fresh original validation plan')
        frame = self.authorize(frame, height, block, jobs)
        previous = {i: [dict(value=coin.output[0], scriptPubKey=coin.output[1].hex())
                        for coin in self.utxos.contexts[height, i]] for i in range(len(block.transactions))}
        want = authorization.read_block(block.raw, profile_bytes=(self.source.path/'profile.json').read_bytes(),
                                        height=height, previous_outputs=previous)
        authorization.match_receipts(want, frame['finalize']['receipts'])
        self.auth[height] = {(b.observation['pool'], b.job['txIndex']): b for b in want}
        self.counts['nativeAuthorizations'] += len(want)
        self.write(f'install-{height}', 'resume', add=[block], completion=frame)
        return frame

    def record_creation(self, name, label):
        link = LINKS[name]
        creator, spender, hint = self.bound[name]
        answers, _, info = self.inspect(label, [query(link.pool, self.height, link.position,
                                                       nullifier=spender['nullifier'])])
        path = selected_path(answers[0]['path'], creator, link.position, label)
        equal(answers[0]['absence'], dict(status='absent'), label + ' creation-prefix interval')
        bundle = self.auth[self.height][link.pool, link.creation[1]]
        created = dict(scope=dict(info['scope'], generation=self.generation),
                       creator=self.original(creator), path=path, controlledValue=hint['value'],
                       creatorRevision=bundle.observation['revision'],
                       creatorBundleFlags=bundle.observation['flags'])
        self.links[name] = dict(created=created)
        self.journal.compare(label, created)

    def before(self, height, names):
        events = self.source.events[self.source.originals[height].block_hash]
        parent, _ = self.effects()
        asks = []
        for name in names:
            link = LINKS[name]
            _, spend, _ = self.bound[name]
            asks.extend([query(link.pool, link.anchor, link.position, nullifier=spend['nullifier']),
                         query(link.pool, self.height, link.position, nullifier=spend['nullifier'])])
        action_queries = [(p, e) for p in POOLS for e in events[p]]
        for pool, event in action_queries:
            asks.append(query(pool, self.height, len(parent[pool]), nullifier=event['nullifier']))
        label = f'parent-{height}'
        answers, roots, info = self.inspect(label, asks)
        for i, name in enumerate(names):
            link = LINKS[name]
            creation, _, hint = self.bound[name]
            at_anchor, at_parent = answers[2*i:2*i+2]
            old = selected_path(at_anchor['path'], creation, link.position, label + ' anchor')
            new = selected_path(at_parent['path'], creation, link.position, label + ' updated old note')
            equal([at_anchor['absence'], at_parent['absence']], [dict(status='absent')]*2, label + ' parent absence')
            equal([old['root'], new['root']], [hint['anchor'], hint['parentAnchor']],
                  label + ' start and updated roots in controlled qualification')
            before_anchor = [self.original(e) for e in parent[link.pool] if creation['height'] < e['height'] <= link.anchor]
            intervening = [self.original(e) for e in parent[link.pool] if link.anchor < e['height']]
            at_creation = self.links[name]['created']['path']
            for prior, later, appends in [(at_creation, old, before_anchor), (old, new, intervening)]:
                require(not appends or (prior['root'] != later['root'] and prior['siblings'] != later['siblings']),
                        label + ' unrelated appends did not update old path')
            self.links[name].update(parent=dict(info['scope'], generation=self.generation), anchorCut=link.anchor,
                                    anchorOwner=self.path[link.anchor].record(link.anchor),
                                    anchorPath=old, updatedOldPath=new,
                                    beforeAnchorAppends=before_anchor, intervening=intervening)
        for (pool, _), answer in zip(action_queries, answers[2*len(names):], strict=True):
            equal(answer, dict(path=None, absence=dict(status='absent')), label + ' full-parent candidate nullifier')
        self.retained[height] = info, roots

    def after(self, height, names):
        parent_info, parent_roots = self.retained[height]
        events, balances = self.effects()
        label = f'candidate-{height}'
        original = self.source.events[self.source.originals[height].block_hash]
        asks, actions = [], []
        for pool in POOLS:
            candidate = original[pool]
            parent_count = parent_info['pools'][pool]['leafCount']
            for i, event in enumerate(candidate):
                position = parent_count+i
                nf = event['nullifier']
                asks.extend([query(pool, height, position, 0, height-1, nf),
                             query(pool, height, position, height-1, height, nf)])
                prefix = candidate[:i]
                require(all(e['nullifier'] != nf for e in prefix), label + ' preceding candidate nullifier')
                actions.append((pool, position, event, prefix))
        answers, _, state = self.inspect(label, asks)
        self.counts['candidateActions'] += len(actions)
        rows = []
        for i, (pool, position, event, prefix) in enumerate(actions):
            _, tx, action = coordinate(event)
            before, inserted = answers[2*i:2*i+2]
            path = selected_path(inserted['path'], event, position, label + ' created output')
            equal([before, inserted['absence']], [dict(path=path, absence=dict(status='absent')),
                  dict(status='present', occurrence=event)], label + ' insertion intervals')
            bundle = self.auth[height][pool, tx]
            observation = bundle.observation
            anchor = observation['anchor']
            cuts = [h for h in range(height) if parent_roots[pool][sum(e['height'] <= h for e in events[pool])] == anchor]
            require(cuts and displayed(anchor) in parent_info['maps'][pool+'Anchors'], label + ' eligible parent anchor')
            row = dict(pool=pool, source=self.original(event), position=position,
                       sourceSpans=bundle.source_spans['actions'][action], revision=observation['revision'],
                       anchor=anchor, matchingParentCuts=cuts, flags=observation['flags'],
                       bundleBalance=observation['balance'],
                       spendAuth=dict(message=observation['sighash'], **{k: observation['actions'][action][k]
                                                                       for k in ('rk', 'signature')}),
                       fullParent=dict(start=0, end=height-1, result=before['absence']),
                       precedingCandidate=dict(start=parent_info['pools'][pool]['leafCount'], end=position,
                                               events=[self.original(e) for e in prefix], result=dict(status='absent')),
                       insertion=dict(start=height-1, end=height, result=inserted['absence']), newPath=path)
            rows.append(row)
            for name in names:
                link = LINKS[name]
                if (pool, coordinate(event)) == (link.pool, link.spend):
                    lifecycle = self.links[name]
                    equal(anchor, lifecycle['anchorPath']['root'], label + ' selected old path root')
                    equal(cuts, self.bound[name][2]['equivalentAnchorCuts'], label + ' repeated controlled anchor cuts')
                    require(link.anchor in cuts and lifecycle['anchorPath']['commitment'] != path['commitment'],
                            label + ' old-path/new-path separation')
                    self.journal.compare(name, dict(lifecycle, selected=row,
                                                    after=dict(state['scope'], generation=self.generation)))
                    self.counts['controlledLinks'] += 1
        monetary = {}
        for pool in POOLS:
            installed = state['pools'][pool]['valueBalance']
            parent = parent_info['pools'][pool]['valueBalance']
            contribution = -sum(b.observation['balance'] for (p, _), b in self.auth[height].items() if p == pool)
            equal(installed, parent + contribution, label + ' installed pool balance')
            equal(installed, balances[pool], label + ' original-byte pool total')
            monetary[pool] = dict(parent=parent, contribution=contribution, installed=installed)
        self.journal.compare(label, dict(scope=state['scope'], actions=rows, monetary=monetary))

    def fork_view(self, label, *, stale=None):
        common = 423
        h = self.height
        asks = []
        retained = []
        for p in POOLS:
            events = self.source.events[self.source.originals[424].block_hash][p]
            parent = [e for b in self.source.originals[1:424] for e in self.source.events[b.block_hash][p]]
            for i, e in enumerate(events):
                asks.extend([query(p, common, len(parent)-1),
                             query(p, h, len(parent)-1, common, h, e['nullifier']),
                             query(p, h, len(parent)+i, common, h, e['nullifier'])])
                retained.append((p, e))
        answers, _, state = self.inspect(label, asks, stale=stale)
        require(all(p['valueBalance'] > 0 for p in state['pools'].values()), label + ' unfunded pool')
        canonical = self.path[-1].block_hash == self.source.originals[h].block_hash and h >= 424
        if h == common:
            equal(self.path[-1].block_hash, self.source.originals[common].block_hash, label + ' exact common parent')
        routes = []
        for i, (pool, event) in enumerate(retained):
            shared, updated, created = answers[3*i:3*i+3]
            common_path = shared['path']
            require(common_path is not None and updated['path'] is not None, label + ' missing common-prefix path')
            status = dict(status='present', occurrence=event) if canonical else dict(status='absent')
            equal([updated['absence'], created['absence']], [status, status], label + ' fork-local nullifier')
            if canonical:
                require(updated['path'] != common_path and created['path'] is not None, label + ' missing funded suffix append')
            else:
                equal([updated['path'], created['path']], [common_path, None], label + ' abandoned suffix path')
            routes.append(dict(pool=pool, event=self.original(event), commonPath=common_path,
                               selectedPath=updated['path'], suffixPath=created['path'], interval=status))
        self.journal.compare(label, dict(scope=state['scope'], owner=self.generation, commonCut=common,
                                         pools=state['pools'], routes=routes))


def schedule(source, io, journal):
    c = Lifecycle(source, io, journal)
    c.inspect('genesis-empty', [query(p, 0, 0) for p in POOLS])
    parent_cuts = {link.spend[0] - 1 for link in LINKS.values()} | {423}
    for h in range(1, LAST+1):
        created = [n for n, link in LINKS.items() if link.creation[0] == h]
        spent = [n for n, link in LINKS.items() if link.spend[0] == h]
        if spent or h == 424:
            c.before(h, spent)
        if created or spent or h == 424:
            frame = c.fresh(h)
            if spent or h == 424:
                c.after(h, spent)
            for name in created:
                c.record_creation(name, f'creation-{name}')
        else:
            c.advance(h, observe=h in parent_cuts or h == 425)
        if h == 424:
            c.fork_view('funded-canonical')
            old = c.generation
            c.write('rollback-funding', 'detach', undo=1)
            c.fork_view('funded-rollback', stale=old)
            alternative = c.load_fork(h)
            c.write('install-funded-alternate', 'resume', add=[source.forks[h]], completion=alternative)
            c.fork_view('funded-alternate', stale=old)
            c.write('restore-canonical-funding', 'switch', [frame], [source.originals[h]], undo=1)
            c.fork_view('funded-restored', stale=old)
        if h == 425:
            # A fresh publication after the switch, not replayed state of H424.
            c.fork_view('healthy-continuation')
    close = dict(schemaVersion=2, command='close')
    equal(io.exchange('native', 'close', close), dict(schemaVersion=2, outcome='closed'), 'native close')
    return c.counts, c.scope_labels


def tap(binary, output):
    """Transparent tap for the branch actor's native note-tree child only."""
    with subprocess.Popen([binary, '--note-tree-lines'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
        fd = os.open(output/'note-tree.jsonl', os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
        try:
            for request in sys.stdin.buffer:
                child.stdin.write(request)
                child.stdin.flush()
                reply = child.stdout.readline()
                if not reply:
                    break
                step = (output/'actor-step').read_text()
                row = encode(dict(step=step, session=os.getpid(), request=request.decode(), reply=reply.decode()))
                if os.write(fd, row) != len(row):
                    raise OSError('incomplete native transport record')
                sys.stdout.buffer.write(reply)
                sys.stdout.buffer.flush()
        finally:
            os.close(fd)
            child.stdin.close()
        return child.wait(timeout=30)


class CompressionError(ValueError):
    def __init__(self, stage, label, key):
        self.stage, self.label, self.key = stage, label, key
        super().__init__(f'{label}: native/SDK compression {stage}: {key}')


def check_note_tree(output, inputs, scope_labels, *, coverage=None):
    """Check every raw result against one finite SDK interpretation across both forks."""
    steps = read_rows(output/'steps.jsonl')
    branch = {r['label'] for r in steps if r['actor'] == 'branch'}
    sdk_labels = (r['label'] for r in steps if r['actor'] == 'sdk')
    # Replay already bound these SDK inputs to original commitments and checkpoints.
    # Per-observer coverage is a separate obligation from comparing every call.
    expected, pending = {}, {}
    for label, row in zip(sdk_labels, read_rows(output/'sdk.output.jsonl'), strict=True):
        require(label not in pending, 'repeated SDK step')
        table = pending[label] = table_map(row['table'])
        for key, result in table.items():
            if expected.setdefault(key, result) != result:
                raise CompressionError('conflict', label, key)
    equal(set(pending), scope_labels, 'SDK step coverage of actual observer')
    blocks = {b.block_hash: b for b in [*inputs.originals, *inputs.forks.values()]}
    count = observer = totalized = 0
    with (output/'note-tree.jsonl').open('rb') as stream:
        for line in stream:
            row = strict_json(line, 'tapped native frame')
            label = row['step']
            require(label in branch, 'unbound native compression step')
            asked = strict_json(row['request'], 'tapped native request')
            received = strict_json(row['reply'], 'tapped native reply')
            require(isinstance(asked, list) and asked and isinstance(received, list), 'native compression frame')
            for q, reply in zip(asked, received, strict=True):
                equal(reply['request'], q, 'native compression occurrence echo')
                block = blocks[q['candidate']]
                equal([q['parent'], q['rawSha256']], [block.parent_hash, block.raw_sha256], 'native compression source')
                level = q['level']
                require(type(level) is int and 0 <= level < 32, 'native compression level')
                equal([q['domain'], q['message']], [DOMAIN, compression_message(31-level,
                      read_node(bytes.fromhex(q['left'])), read_node(bytes.fromhex(q['right']))).hex()],
                      'native compression statement')
                key = level, q['left'], q['right']
                if key not in expected:
                    raise CompressionError('uncompared', label, key)
                # Native null denotes a mathematical exception. The tree and SDK
                # totalize it to zero; an absent field is not that exception.
                if 'result' not in reply:
                    raise CompressionError('missing result', label, key)
                result = reply['result']
                if result is None:
                    result = ZERO
                    totalized += 1
                if result != expected[key]:
                    raise CompressionError('result', label, key)
                if label in pending:
                    require(q['phase'] in ('append', 'empty'), label + ' non-observer compression')
                    pending[label].pop(key, None)
                    observer += 1
                count += 1
    for label, missing in pending.items():
        if missing:
            raise CompressionError('coverage', label, next(iter(missing)))
    if coverage is not None:
        coverage.update(compared=count, observer=observer, other=count-observer,
                        sdkKeys=len(expected), totalizedNulls=totalized)
    return count


def run(args):
    source = Inputs(args.inputs)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    actors = {name: getattr(args, name).resolve(strict=True) for name in ('branch', 'sha', 'blake', 'native', 'sdk')}
    wrapper = args.wrapper.resolve()
    wrapper.parent.mkdir(parents=True, exist_ok=True)
    target = shlex.quote(str(actors['native']))
    command = shlex.join([sys.executable, '-B', str(Path(__file__).resolve()), '_native-tap', str(actors['native']), str(out)])
    wrapper.write_text(f'#!/bin/sh\nif [ "$#" = 1 ] && [ "$1" = --note-tree-lines ]; then\n  exec {command}\nfi\nexec {target} "$@"\n')
    wrapper.chmod(0o755)
    commands = {
        'branch': [actors['branch'], actors['sha'], actors['blake'], wrapper,
                   (args.inputs/'initialize.jsonl').resolve(), 'native'],
        'native': [actors['native'], '--primitives', '--profile', (args.inputs/'profile.json').resolve(),
                   '--prefix-index', (args.inputs/'prefix.index.jsonl').resolve()],
        'sdk': [actors['sdk']],
    }
    with Capture(out, commands) as io, Journal(out/'lifecycle.jsonl', capture=True) as journal:
        counts, labels = schedule(source, io, journal)
    (out/'actor-step').unlink()
    counts['nativeCompressionCalls'] = check_note_tree(out, source, labels)
    put(out/'launch.json', dict(schema=CASE, architecture=platform.machine(), sourcePin=PIN, profile=source.digest,
                               commands={a: list(map(str, v)) for a, v in commands.items()}, tapCommand=command,
                               executables={name: binary_identity(path) for name, path in actors.items()},
                               exits=io.results, counts=counts))
    print(counts)


def detached(inputs, output, *, actor_override=(), journal_override=None):
    replay = Replay(output, actor_override)
    with Journal(output/'lifecycle.jsonl', override=journal_override) as journal:
        counts, labels = schedule(inputs, replay, journal)
        journal.finish()
    replay.finish()
    coverage = {}
    counts['nativeCompressionCalls'] = check_note_tree(output, inputs, labels, coverage=coverage)
    launch = load(output/'launch.json')
    equal([launch['schema'], launch['profile'], launch['sourcePin']], [CASE, inputs.digest, PIN], 'route launch binding')
    equal(launch['exits'], dict(branch=0, native=0), 'completed actors')
    equal(launch['counts'], counts, 'route comparison inventory')
    # A standalone observed/ directory has the command slots but no build
    # or checksum log. Full review always requires the enclosing route records.
    run = output.parent
    check_actors(launch, run if (run/'identities.log').is_file() else None)
    return dict(counts, compressionCoverage=coverage)


def verify(args):
    print(detached(Inputs(args.inputs), args.output))


def challenge(args):
    inputs, output = Inputs(args.inputs), args.output
    comparison = detached(inputs, output)
    branch_labels = [r['label'] for r in iter_rows(output/'steps.jsonl') if r['actor'] == 'branch']
    rows = BranchRows(output/'output.jsonl', iter_rows(output/'input.jsonl'))
    branch = dict(zip(branch_labels, range(len(rows)), strict=True))

    def old_from_new(row):
        row['evidence']['anchorPath'] = row['evidence']['selected']['newPath']
        return row

    def since_anchor(row):
        row['evidence']['selected']['fullParent']['start'] = row['evidence']['anchorCut']
        return row

    def preceding_same_tx(row):
        target = next(x for x in row['evidence']['actions'] if x['source']['actionIndex'] == 1)
        prefix = target['precedingCandidate']['events']
        require(prefix and prefix[-1]['transactionIndex'] == target['source']['transactionIndex'],
                'same-transaction adversarial control not reached')
        prefix.pop()
        return row

    def omit_action(row):
        row['evidence']['actions'].pop()
        return row

    def wrong_fork(row):
        row['results'] = rows[branch['funded-canonical']]['results']
        return row

    def wrong_fork_map(row):
        row['state']['maps']['ironwoodNullifiers'] = rows[branch['install-424']]['state']['maps']['ironwoodNullifiers']
        return row

    def native_signing_message(row):
        bundles = [r['actionAuthorization'] for r in row['receipts'] if 'actionAuthorization' in r]
        first, second = bundles
        first['sighash'] = second['sighash']
        return row

    def omit_fork_hit(row):
        row['results'][2]['absence'] = dict(status='absent')
        return row

    def old_live_owner(row):
        current = rows[branch['funded-restored']]
        equal([row['tip'], row['cut'], row['generation']], [current['tip'], current['cut'], current['generation']],
              'stale control did not keep reselected source coordinates')
        return current

    def substitute_auth(row):
        actions = row['evidence']['actions']
        actions[0]['spendAuth'] = deepcopy(actions[-1]['spendAuth'])
        return row

    controls = [
        ('new-path-as-old', 'journal', 'orchard-older', old_from_new, 'anchorPath'),
        ('absence-only-since-anchor', 'journal', 'ironwood-older', since_anchor, 'selected.fullParent.start'),
        ('drop-preceding-same-transaction-action', 'journal', 'candidate-422', preceding_same_tx,
         'actions[1].precedingCandidate.events'),
        ('omit-candidate-action', 'journal', 'candidate-428', omit_action, 'actions'),
        ('substitute-accepted-sibling-action-auth', 'journal', 'candidate-428', substitute_auth, 'actions[0].spendAuth'),
        ('cross-fork-nullifier-and-path-substitution', 'branch', 'funded-alternate', wrong_fork,
         'funded-alternate exact witness/absence'),
        ('cross-fork-published-map-substitution', 'branch', 'install-funded-alternate', wrong_fork_map,
         'funded-alternate published state.ironwoodNullifiers'),
        ('substitute-native-signing-message', 'native', 'original-428-execute', native_signing_message,
         'observation:content:actionReceipts[0].actionAuthorization.sighash'),
        ('omit-native-witness-interval-hit', 'branch', 'funded-canonical', omit_fork_hit,
         'funded-canonical exact witness/absence.results[2].absence'),
        ('restore-stale-owner-at-same-tip', 'branch', 'funded-restored-stale', old_live_owner,
         'funded-restored-stale retired live owner'),
    ]
    results = {}
    for name, actor, step, mutate, reason in controls:
        bound = {}

        def rebind(row):
            original = canonical_sha(row)
            changed = mutate(row)
            replacement = canonical_sha(changed)
            require(original != replacement, name + ' nonseparating control')
            bound.update(originalSha256=original, replacementSha256=replacement)
            return changed

        try:
            detached(inputs, output,
                     actor_override=[((actor, step), rebind)] if actor != 'journal' else (),
                     journal_override=(step, rebind) if actor == 'journal' else None)
        except (QualificationError, authorization.ReferenceError) as error:
            require(bound and reason in str(error) and (actor != 'journal' or step in str(error)),
                    f'{name}: unrelated failure: {error}')
            results[name] = dict(actor=actor, step=step, refuse=str(error), **bound)
        else:
            raise ValueError(f'{name}: route reader accepted changed observation')
    if args.report:
        put(args.report, results)
    print(f'{len(results)} targeted behavioral changes refused')
    return comparison


def main():
    if sys.argv[1:2] == ['_native-tap']:
        sys.exit(tap(sys.argv[2], Path(sys.argv[3])))
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    for name, action in [('run', run), ('verify', verify), ('challenge', challenge)]:
        command = commands.add_parser(name)
        command.add_argument('--inputs', type=Path, required=True)
        command.add_argument('--output', type=Path, required=True)
        if action is run:
            for actor in ('branch', 'sha', 'blake', 'native', 'sdk', 'wrapper'):
                command.add_argument('--'+actor, type=Path, required=True)
        if action is challenge:
            command.add_argument('--report', type=Path)
        command.set_defaults(action=action)
    args = parser.parse_args()
    args.action(args)


if __name__ == '__main__':
    main()
