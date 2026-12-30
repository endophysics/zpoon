#!/usr/bin/env python3
"""Small paired default/compare historical-worker extension to local-action.

Replay the pinned H1–419 from genesis (this CLI does not import snapshots).
At H420 and H421 obtain fresh native full receipts on both hosts. Re-mine
only the one-bit H421 proof control so neither the original-byte header nor
its authorization commitment can mask the local check. The comparison-only
boundary double rebinds exactly one positive H421 Action receipt; it is not
a native verdict or a claim that the altered block is valid.
"""

import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
from hashlib import sha256
from itertools import islice
import os
from pathlib import Path
import platform
import shlex
import subprocess
import sys
from threading import Timer
from time import monotonic_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
from delivery_historical import architecture, linked
from delivery_local import BINARIES, MAIN_WORKERS, launch_path, sha
from delivery_read import decode, identity as stamp, load
from ironwood_local_controls import (ATTEMPTS, EMPTY_ACTION_ROOT, FILES, GATE, INDEX_SHA, PROFILE,
                                    block_commitments, body, digest, equal, frame_with, header,
                                    local_sites, mutation, only, raw, read_original, records,
                                    require, rows, source as action_bundles, wire)

HOSTS = {'darwin-arm64': ('Darwin', 'arm64'), 'linux-x86_64': ('Linux', 'x86_64')}
ROLES = ('history', 'sha', 'blake', 'native')
REVIEWED = 'e5548551e93b5764dea9c317fb167548fb3957d2'
ACTOR_BASE = '0d6f0a1ebcdb8e326a9c89f928bd1a34a545525c'
SOURCE_LEAVES = (
    'lean/Zcash/Runtime/Historical/RedJubjub/Cli.lean',
    'lean/Zcash/Runtime/Historical/RedJubjub/Gate.lean',
    'lean/Zcash/Runtime/Historical/MixedBlockProbe.lean',
    'lean/Zcash/Validation/Historical/Ironwood/LocalAuthorization.lean',
    'lean/Zcash/Validation/Historical/Ironwood/LocalFinish.lean',
    PROFILE,
)
MINER_SHA = '0484b23906671cc26ac8720179ad30d4820bef0a3162d9ad6c5544faf789d726'
LABEL = 'h421-proof-boundary-double'
SNAPSHOT = {'command': 'snapshot'}
MODES = {'default': [], 'compare': ['--compare-ironwood']}
FLAGS = ['--local-pedersen', '--concrete-blake-history']
PURE_OK = dict(status='ok', completionEqual=True, stateEqual=True, headerEqual=True)
STATES = ('installed', 'modern')
BLOCK = ('authorizationRoot', 'block', 'branch', 'combined', 'countSpan', 'duplicateTxids',
         'headerRule', 'headerSpan', 'historyReset', 'legacyTailMutated', 'occurrences', 'span', 'transactionRoot')
OPERATIONS = {'--note-tree-lines', '--sapling-tree-lines', '--script-primitive-lines'}


def select(row, fields):
    return {k: row[k] for k in fields}


def hash_json(value):
    return sha256(wire(value).encode()).hexdigest()


def producer_args(path, actors, output):
    # The producer's command includes its absolute checkout and input paths.
    # Bind it to the sealed launches, not to one installation's command digest.
    raw = path.read_bytes()
    command = shlex.split(raw.decode())
    equal(command[:5], ['python3', '-I', '-S', '-B', 'tools/ironwood_local_controls.py'], 'original worker driver')
    options = dict(zip(command[5::2], command[6::2], strict=True))
    require(len(options) == len(command[5::2]), 'duplicate worker option')
    timeout = options.pop('--timeout', '600')
    require(timeout.isdecimal() and int(timeout) > 0, 'worker timeout')
    required = {'--inputs', '--prefix-index', '--fork', '--signature-controls', '--output'}
    require(options.keys() == required | {'--' + role for role in (*ROLES, 'branch')}, 'worker options')
    for value in options.values():
        launch_path(value)
    for role in (*ROLES, 'branch'):
        equal(options['--' + role], actors[role]['path'], 'original worker actor: ' + role)
    equal(options['--output'], str(output), 'original worker output')
    return sha256(raw).hexdigest()


def evidence(prior, run, source, host):
    ledger_path = prior / 'providers.json'
    ledger = load(ledger_path)
    history_build = prior / 'actors/redjubjub_history/build.json'
    build = load(history_build)
    pin_path = run / 'identities.json'
    pins = load(pin_path)
    actors = select(pins['actors'], ROLES)
    equal([build['target'], build['revision'], build['sha256'], build['build']['host']],
          ['redjubjub_history', ACTOR_BASE, actors['history']['sha256'], ledger['host']['identity']],
          'same selected historical actor')
    for role, provider in (('native', 'native'), ('sha', 'hash'), ('blake', 'hash')):
        equal(select(ledger['builds'][provider]['outputs'][role], ('path', 'sha256')), actors[role],
              'same selected provider: ' + role)
    equal([ledger['host']['system'], ledger['host']['arch']], list(HOSTS[host]), 'selected host platform')
    leaves = {name: stamp(source / name) for name in SOURCE_LEAVES}
    for name in SOURCE_LEAVES[:-1]:
        equal(leaves[name], build['inputs'][name], 'unchanged selected dispatch source: ' + name)
    equal([leaves[PROFILE]['sha256'], pins['prefixIndex'], pins['sources'][ATTEMPTS]],
          [pins['profile'], INDEX_SHA, FILES[ATTEMPTS]], 'original input provenance')
    for name in ('history/argv.json', 'native/argv.json', 'identities.json'):
        equal(stamp(run / name), ledger['launches'][name], 'prior launch seal: ' + name)
    output = Path(load(run / 'native/argv.json')[5]).parent
    worker = producer_args(run.parent / 'worker.argv', pins['actors'], output)
    return dict(actors=actors, sourceLeaves=leaves, actorBuildRevision=ACTOR_BASE, reviewedRevision=REVIEWED,
                workerArgvSha256=worker, ledger=stamp(ledger_path), actorBuild=stamp(history_build),
                priorIdentities=stamp(pin_path), host=ledger['host'])


def original(run):
    paths = dict(initialize=run / 'initialize.jsonl', prefixIndex=run / 'prefix.index.jsonl',
                 attempts=run / 'inputs' / ATTEMPTS, gate=run / 'residual-native')
    for role, want in (('initialize', FILES['02-route/packet/fixtures/initialize.jsonl']),
                       ('prefixIndex', INDEX_SHA), ('attempts', FILES[ATTEMPTS])):
        equal(digest(paths[role]), want, 'pinned ' + role)
    equal(paths['gate'].read_text(), GATE, 'selected residual child-operation gate')
    return paths


def provider_argv(run, actors):
    command = load(run / 'native/argv.json')
    exe, mode, profile_option, profile, index_option, index, *flags = command
    equal([exe, mode, profile_option, index_option, flags],
          [actors['native']['path'], '--primitives', '--profile', '--prefix-index',
           ['--without-sapling-batch', '--fail-covered-action-proof']], 'prior guarded native launch')
    require(Path(profile).is_absolute() and Path(profile).parts[-2:] == tuple(Path(PROFILE).parts) and
            Path(index).is_absolute() and Path(index).name == 'prefix.index.jsonl', 'prior provider inputs')
    return command[:-2]


def history_argv(run, actors, mode):
    command = load(run / 'history/argv.json')
    exe, sha, blake, *flags, init, tree, gate = command
    equal([exe, sha, blake, flags, tree],
          [*(actors[k]['path'] for k in ('history', 'sha', 'blake')), '--local-sapling --local-ironwood'.split() + FLAGS,
           '--note-tree'], 'prior combined worker launch')
    require(Path(init).is_absolute() and Path(init).name == 'initialize.jsonl' and
            Path(gate) == Path(init).with_name('residual-native'), 'prior worker inputs')
    return [exe, sha, blake, *MODES[mode], *FLAGS, init, tree, gate]


def _commands(run, actors, locations):
    native = provider_argv(run, actors)
    commands = {'native': native, **{mode: history_argv(run, actors, mode) for mode in MODES}}
    if locations is None:
        return actors, commands
    require(locations.keys() == {'bins', 'source', 'run', 'output'}, 'comparison launch roots')
    bins, source, inputs, output = (launch_path(locations[k]) for k in ('bins', 'source', 'run', 'output'))
    names = MAIN_WORKERS | BINARIES
    bound = {role: actor | {'path': str(bins / names[role])} for role, actor in actors.items()}
    native[0] = bound['native']['path']
    native[3] = str(source / PROFILE)
    native[5] = str(inputs / 'prefix.index.jsonl')
    for mode in MODES:
        argv = commands[mode]
        argv[:3] = [bound[role]['path'] for role in ('history', 'sha', 'blake')]
        argv[-3] = str(inputs / 'initialize.jsonl')
        argv[-1] = str(output / 'residual-native')
    return bound, commands


def _check_executables(actors):
    for role, actor in actors.items():
        equal(digest(Path(actor['path'])), actor['sha256'], 'actual host actor: ' + role)


def causal_context(label, frame):
    block = read_original(raw(frame))
    native_job = only(rows(frame), 15)['job']
    equal([native_job['height'], native_job['parentHash'], native_job['blockHash'], native_job['rawSha256']],
          [int(label[1:]), block.parent_hash, block.block_hash, block.raw_sha256], 'original covered occurrence')
    return block


def negative_template(healthy):
    return mutation({'h421': healthy}, 421, 1, 'ironwood', 'proof', LABEL)


def bind_mutation(healthy, template, data):
    old = raw(healthy)
    require(body(data) == body(raw(template)) and data[:68] == old[:68] and header(data) == header(old),
            're-mined negative must preserve effects, parent, time and difficulty; only proof changed in body')
    old_block, new = map(read_original, (old, data))
    require(new.block_hash != old_block.block_hash, 'mutant must have its own block identity')
    parent_history = only(rows(healthy), 13)['job']['history']['root']
    negative = template | {'request': template['request'] | dict(sourceHex=data.hex(), limit=len(data))}
    good, bad = [block_commitments(f['request'] | dict(parentHistoryRoot=parent_history)) for f in (healthy, negative)]
    equal([bad['transactionRoot'], bad['block']['merkleRoot'], bad['combinedCommitment']],
          [good['transactionRoot'], good['transactionRoot'], bad['block']['commitment']], 'auth-committed mutant header')
    equal([r['authorizationLeaf'] == s['authorizationLeaf']
           for r, s in zip(good['occurrences'], bad['occurrences'], strict=True)], [True, False],
          'the exact original authorization occurrence changed')
    return negative, new, bad['combinedCommitment']


def action_receipt(receipt, frame, *, ok):
    job = receipt['job']
    bundle = action_bundles(frame)[job['txIndex'], 'ironwood']
    detail = receipt['actionAuthorization']
    equal([job['kind'], receipt['ok'], receipt['code'], receipt['proofs'], receipt['bindingSignatures'],
           receipt['spendSignatures'], detail['source'], detail['pool'], detail['revision'], detail['format'],
           detail['proof'], detail['anchor'], detail['flags'], detail['bindingSignature']],
          [15, ok, 'ok' if ok else 'ironwood', int(ok), int(ok), len(bundle['actions']) if ok else 0,
           'zebra-halo2-item-input', 'ironwood', 'postNu63', 6, bundle['proof']['wireHex'],
           bundle['anchor']['wireHex'], bundle['flags']['value'], bundle['bindingSig']['wireHex']], 'exact native Action reply')
    for row, original in zip(detail['actions'], bundle['actions'], strict=True):
        equal(select(row, ('cv', 'nullifier', 'rk', 'cmx')), {k: original[k]['wireHex'] for k in ('cv', 'nullifier', 'rk', 'cmx')},
              'native reply owns this source row')


def supply(channel, inputs, init, good, next_, make_negative):
    def ask(command, **fields):
        reply = channel.ask(dict(schemaVersion=2, command=command, **fields))
        equal(reply['schemaVersion'], 2, 'selected native transport schema')
        require('coveredProofCalls' not in reply, 'native proof prover was guarded')
        return reply

    def project(frame, block):
        reply = ask('project', rawBlock=raw(frame).hex())
        equal([reply['outcome'], *select(reply['block'], ('hash', 'parentHash', 'rawSha256')).values()],
              ['ok', block.block_hash, block.parent_hash, block.raw_sha256], 'native projected exact original bytes')

    def execute(jobs, wanted, *, all_ok=True):
        reply = ask('execute', jobs=jobs)
        equal(reply['outcome'], 'ok', 'native receipt production')
        receipts = reply['receipts']
        equal([r['job'] for r in receipts], wanted, 'native exact ordered returned jobs')
        equal([r['ok'] for r in receipts], [True] * (len(wanted) - 1) + [all_ok], 'native terminal disposition')
        return receipts

    hello = ask('hello')
    equal(select(hello, ('outcome', 'profileId', 'profileSha256', 'sourcePin', 'emptyOrchardRoot')),
          dict(outcome='ok', profileId=init['profileId'], profileSha256=init['profileSha256'],
               sourcePin='534549fe6b4c851b4785515fd03380cbea9e1a23', emptyOrchardRoot=EMPTY_ACTION_ROOT), 'native provider identity')
    positives = []
    for label, frame in [('h420', good), ('h421', next_)]:
        project(frame, causal_context(label, frame))
        jobs = [r['job'] for r in rows(frame)]
        receipts = execute(jobs, jobs)
        actual = frame_with(frame, receipts)
        action_receipt(only(receipts, 15), actual, ok=True)
        positives.append(actual)
    first, healthy = positives
    # The only favorable Action reply was obtained on pristine source first.
    positive = only(rows(healthy), 15)
    template = negative_template(healthy)
    data = make_negative(inputs, healthy, template)
    negative, block, commitment = bind_mutation(healthy, template, data)
    project(negative, block)
    jobs = [r['job'] | dict(blockHash=block.block_hash, rawSha256=block.raw_sha256) for r in rows(healthy)]
    index, = (i for i, job in enumerate(jobs) if job['kind'] == 15)
    failed = execute(jobs, jobs[:index + 1], all_ok=False)
    action_receipt(failed[-1], negative, ok=False)
    equal({k: v for k, v in failed[-1]['actionAuthorization'].items() if k != 'proof'},
          {k: v for k, v in positive['actionAuthorization'].items() if k != 'proof'}, 'same Action instances, sighash and signatures')
    residual_jobs = [j for i, j in enumerate(jobs) if i != index]
    residual = execute(residual_jobs, residual_jobs)
    equal(residual[:index], failed[:index], 'identical non-Action prefix from native provider')
    equal(only(residual, 13)['blockCommitment'], commitment, 'native auth commitment on the changed bytes')
    signatures_job = jobs[index] | {'kind': 19}
    signatures, = execute([signatures_job], [signatures_job])
    equal(select(signatures, ('proofs', 'spendSignatures', 'bindingSignatures')),
          dict(proofs=0, spendSignatures=1, bindingSignatures=1), 'genuine signatures on changed original')
    equal(ask('close'), dict(schemaVersion=2, outcome='closed'), 'native provider closed')
    # Controlled substitute: retain the authentic observation of the ORIGINAL
    # proof; only the transport owner is changed, not the native attachment.
    doubled = positive | {'job': jobs[index]}
    controlled = frame_with(negative, [*residual[:index], doubled, *residual[index:]])
    return first, healthy, frame_with(negative, failed), controlled


def prefix_row(reply):
    return dict(status=reply['status'], installed=hash_json(reply['installed']), modern=hash_json(reply['modern']),
                preparedJobs=hash_json(reply['preparedJobs']))


def installed(reply, frame):
    job = rows(frame)[0]['job']
    equal(select(reply['installed'], ('height', 'tip', 'profileSha256')),
          dict(height=job['height'], tip=job['blockHash'], profileSha256=job['profileSha256']), 'installed source')
    equal([reply['modern']['height'], reply['modern']['tip']], [job['height'], job['blockHash']], 'installed modern state')


def route(reply, mode):
    if mode == 'compare':
        equal(reply['ironwoodProofMode'], 'compare-ironwood', 'actual comparison dispatch')
    else:
        require(not {'ironwoodProofMode', 'localAction', 'receiptJobs'} & reply.keys(), 'default used local Action authorization')
    require(not {'saplingProofMode', 'localSapling', 'saplingSignatureMode'} & reply.keys(), 'unselected local Sapling authorization')
    equal(select(reply, ('blakeMode', 'saplingTreeMode', 'saplingRecoveryMode')),
          dict(blakeMode='local', saplingTreeMode='local-pedersen', saplingRecoveryMode='local-pedersen'),
          'fixed non-authorization profile')


def consume_prefix(channel, folder, originals, run, init, mode, live):
    prior = records(run / 'history/stdout.jsonl')
    start = channel.ask()
    route(start, mode)
    equal(select(start, (*STATES, 'initialization')), select(next(prior), (*STATES, 'initialization')), 'checked original genesis')
    equal([start['initialization']['outcome'], start['installed']['height'], start['installed']['tip']],
          ['initialized', 0, init['block']['hash']], 'genesis identity')
    before = start['installed']
    path = folder / 'prefix.jsonl'
    with path.open('w' if live else 'r', encoding='utf-8') as out:
        for height, frame in enumerate(islice(records(originals['attempts']), 419), 1):
            equal(frame['request']['job'], height, 'pinned prefix sequencing')
            expected = next(prior)
            if live:
                reply = channel.ask(frame, retain=False)
                route(reply, mode)
                equal([reply['request'], reply['receivedAt'], reply['before']],
                      [frame['request'], frame['receivedAt'], before], 'original prefix reply ownership')
                installed(reply, frame)
                if mode == 'compare':
                    equal(reply['localAction'], [], 'no local proof on preceding revisions')
                row = prefix_row(reply)
                out.write(wire(row))
                before = reply['installed']
            else:
                row = decode(out.readline())
            equal(row, prefix_row(expected), 'original prefix acceptance and installed projection at H' + str(height))
        if not live:
            equal(out.read(1), '', 'extra prefix projection')
    return expected, next(prior), next(prior)


def worker(channel, folder, originals, run, init, mode, frames, live):
    before, prior_first, prior_next = consume_prefix(channel, folder, originals, run, init, mode, live)
    parent = channel.ask(SNAPSHOT)
    equal(parent['modern'], before['modern'], 'snapshot at the checked H419 cut')
    first, healthy, refused_native, controlled = frames

    def candidate(frame, previous, status):
        reply = channel.ask(frame)
        route(reply, mode)
        equal([reply['provider'], reply['request'], reply['receivedAt'], reply['status'], reply['before']],
              ['lean-staged', frame['request'], frame['receivedAt'], status, previous['installed']], 'causal reply to original worker request')
        if mode == 'compare':
            equal(reply['receiptJobs'], reply['preparedJobs'], 'comparison retained the full native schedule')
        schedule = frame if status == 'ok' else controlled
        equal(reply['preparedJobs'], [r['job'] for r in rows(schedule)], 'exact full native jobs in worker preparation')
        if status == 'ok':
            installed(reply, frame)
            equal(reply['pureFinish'], PURE_OK, 'successful staged and pure completion')
            if mode == 'compare':
                observed = reply['localAction']
                site, = observed
                equal(site['nativeComparison'], 'matched-postnu63-action-proof', 'comparison actually ran local proof')
                residual = frame_with(frame, [r | {'job': r['job'] | {'kind': 19}} if r['job']['kind'] == 15 else r for r in rows(frame)])
                local_sites(residual, [{k: v for k, v in site.items() if k != 'nativeComparison'}], frame)
        return reply

    installed_first = candidate(first, before, 'ok')
    cut = channel.ask(SNAPSHOT)
    equal(cut['modern'], installed_first['modern'], 'published H420 snapshot')

    def retained(reply):
        equal([reply['retained'], select(reply, STATES), channel.ask(SNAPSHOT)],
              [True, select(installed_first, STATES), cut], 'all declared installed state retained after refusal')

    def renumber(frame, job):
        return frame | {'request': frame['request'] | {'job': job}}

    native_refusal = candidate(refused_native, installed_first, 'refused')
    equal(select(native_refusal, ('kind', 'code', 'pureFinish')),
          dict(kind='complete', code='historical-receipts', pureFinish=dict(status='staged-refused')),
          'real native-negative must refuse before local comparison')
    retained(native_refusal)
    refused = native_refusal
    next_job = 422
    if mode == 'compare':
        equal(native_refusal['localAction'], [], 'no local proof inventory on native refusal')
        refused = candidate(renumber(controlled, next_job), installed_first, 'refused')
        equal(select(refused, ('kind', 'code', 'detail', 'localAction', 'pureFinish')),
              dict(kind='disagreement', code='compare-ironwood-disagreement', detail=dict(txIndex=1, pool='ironwood'),
                   localAction=[], pureFinish=dict(status='staged-refused')), 'native-positive/local-negative disagreement was not bypassed')
        retained(refused)
        next_job += 1
    continued = candidate(renumber(healthy, next_job), installed_first, 'ok')
    after = channel.ask(SNAPSHOT)
    equal(after['modern'], continued['modern'], 'published healthy continuation')
    require(after != cut and cut != parent, 'nontrivial state transitions')
    for reply, original in ((installed_first, prior_first), (continued, prior_next)):
        equal(select(reply, (*STATES, *BLOCK, 'preparedJobs')), select(original, (*STATES, *BLOCK, 'preparedJobs')),
              'genuine full authorization yields original accepted installed state')
    refusal_fields = ('kind', 'code', 'retained')
    return dict(cuts=[parent, cut, after], chain=[select(r, (*STATES, *BLOCK, 'preparedJobs')) for r in (installed_first, continued)],
                refusal=select(refused, refusal_fields), nativeRefusal=select(native_refusal, refusal_fields),
                localAction=[r['localAction'] for r in (installed_first, continued)] if mode == 'compare' else [])


class Wire:
    """One exact request/reply exchange for live execution and detached readback."""

    def __init__(self, path, command=None, *, env=None, timeout=None):
        self.path, self.command, self.env, self.timeout = path, command, env, timeout

    @contextmanager
    def open(self):
        send, receive = (self.path / f'{label}.jsonl' for label in ('stdin', 'stdout'))
        if self.command is None:
            with send.open(encoding='utf-8') as self.inp, receive.open(encoding='utf-8') as self.out:
                self.child = None
                yield self
                require(not self.inp.read(1) and not self.out.read(1), self.path.name + ': extra transcript')
            return
        self.path.mkdir()
        (self.path / 'argv.json').write_text(wire(self.command))
        with send.open('w', encoding='utf-8') as self.inp, receive.open('w', encoding='utf-8') as self.out, \
             (self.path / 'stderr').open('wb') as err, subprocess.Popen(
                 self.command, env=self.env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                 stderr=err, encoding='utf-8') as self.child:
            timer = Timer(self.timeout, self.child.kill)
            timer.start()
            try:
                yield self
                self.child.stdin.close()
                require(not self.child.stdout.read(1) and self.child.wait() == 0, self.path.name + ': unclean completion')
            finally:
                timer.cancel()
                if self.child.poll() is None:
                    self.child.kill()

    def ask(self, row=None, *, retain=True):
        if self.child is None:
            if row is not None:
                require(self.inp.readline() == wire(row), self.path.name + ': different transmitted request')
            line = self.out.readline()
        else:
            if row is not None:
                request = wire(row)
                self.child.stdin.write(request)
                self.child.stdin.flush()
                if retain:
                    self.inp.write(request)
            line = self.child.stdout.readline()
            if retain:
                self.out.write(line)
        require(line.endswith('\n'), self.path.name + ': incomplete response')
        return decode(line)


def timed(callback):
    start = datetime.now(timezone.utc).isoformat()
    begin = monotonic_ns()
    value = callback()
    return value, dict(startedUtc=start, wallNanos=monotonic_ns() - begin, exit=0)


def validate_timing(timing, label):
    require(timing.keys() == {'startedUtc', 'wallNanos', 'exit'}, label + ': timing fields')
    require(datetime.fromisoformat(timing['startedUtc']).utcoffset() == timezone.utc.utcoffset(None)
            and type(timing['wallNanos']) is int and timing['wallNanos'] > 0, label + ': positive UTC process timing')
    equal(timing['exit'], 0, label + ': successful process exit')


def mine_negative(inputs, healthy, template, miner, timeout, miner_sha):
    launch_path(str(miner), 'historical-nu5-fixture')
    equal(digest(miner), miner_sha, 'selected fixture miner')
    inputs.mkdir()
    mutated = inputs / 'h421-unmined.raw'
    mutated.write_bytes(raw(template))
    mined = inputs / 'h421-negative.raw'
    job = only(rows(healthy), 13)['job']
    hdr = header(raw(healthy))
    argv = [str(miner), '--retarget-block', str(mutated), job['parentHash'], job['history']['root'],
            str(hdr.time), f'{hdr.bits:08x}', str(mined)]
    with (inputs / 'mine.stderr').open('wb') as err, (inputs / 'mine.stdout').open('wb') as out:
        _, timing = timed(lambda: subprocess.run(argv, check=True, timeout=timeout, stdout=out, stderr=err))
    (inputs / 'mine.json').write_text(wire(dict(argv=argv, timing=timing, minerSha256=miner_sha)))
    mutated.unlink()
    return mined.read_bytes()


def retained_negative(inputs, healthy, template, miner_sha):
    del template
    record = load(inputs / 'mine.json')
    validate_timing(record['timing'], 'fixture remine')
    miner, flag, unmined, parent, history, time, bits, mined = record['argv']
    job = only(rows(healthy), 13)['job']
    hdr = header(raw(healthy))
    equal([record['minerSha256'], flag, parent, history, time, bits],
          [miner_sha, '--retarget-block', job['parentHash'], job['history']['root'], str(hdr.time), f'{hdr.bits:08x}'], 'exact fixture remine')
    require(Path(miner).is_absolute() and Path(miner).name == 'historical-nu5-fixture' and Path(unmined).is_absolute() and
            Path(unmined).name == 'h421-unmined.raw' and Path(mined) == Path(unmined).with_name('h421-negative.raw'), 'fixture remine paths')
    return (inputs / 'h421-negative.raw').read_bytes()


def run_host(packet, prior, provenance, source, host, *, live=False, timeout=None, miner=None, bins=None,
             miner_sha=MINER_SHA):
    run = prior / 'run'
    folder = packet / host
    pinned = evidence(provenance, run, source, host)
    originals = original(run)
    init, = records(originals['initialize'])
    with originals['attempts'].open() as stream:
        first, next_ = map(decode, islice(stream, 419, 421))
    metadata_path = folder / 'launch.json'
    recorded = {} if live else load(metadata_path)
    locations = recorded.get('locations')
    if live and bins is not None:
        locations = dict(bins=str(bins), source=str(source), run=str(run), output=str(folder))
    actors, argv = _commands(run, pinned['actors'], locations)
    if locations is not None:
        pinned.update(actors=actors, locations=locations)
    if live:
        _check_executables(actors)
        equal(argv['native'][5], str(originals['prefixIndex']), 'native exact prefix index')
        equal(digest(Path(argv['native'][3])), init['profileSha256'], 'native profile bytes')
        equal(argv['default'][-3], str(originals['initialize']), 'worker exact initialization')
        equal([platform.system(), platform.machine()], list(HOSTS[host]), 'actual native execution platform')
        folder.mkdir(parents=True)
        if locations is not None:
            # Detached packets carry data, not executable permissions.
            gate = folder / 'residual-native'
            gate.write_text(GATE)
            gate.chmod(0o755)
        else:
            equal(argv['default'][-1], str(originals['gate']), 'worker exact residual gate')
        runtime = dict(system=platform.system(), machine=platform.machine(), identity=platform.platform(),
                       kernel=platform.release(), python=platform.python_version())
        timing = {}
    else:
        if locations is not None:
            equal((folder / 'residual-native').read_text(), GATE, 'relocated residual gate')
        runtime, timing = recorded['runtime'], recorded['timing']
        for lane in argv:
            validate_timing(timing[lane], lane)
            equal(load(folder / lane / 'argv.json'), argv[lane], lane + ': exact actor invocation')
    equal([runtime['system'], runtime['machine']], list(HOSTS[host]), 'native runtime platform')
    if locations is None:
        equal(runtime['identity'], pinned['host']['identity'], 'native runtime and prior build host')
    else:
        prefix = ('macOS-', 'Darwin-') if runtime['system'] == 'Darwin' else ('Linux-',)
        require(runtime['identity'].startswith(prefix) and architecture(runtime['identity']) == runtime['machine'],
                'relocated runtime platform identity')
    require(runtime['kernel'] and tuple(map(int, runtime['python'].split('.')[:2])) >= (3, 11), 'kernel and Python identity')

    def exercise(lane, callback, env=None):
        channel = Wire(folder / lane, argv[lane] if live else None, env=env, timeout=timeout)
        def exchange():
            with channel.open():
                return callback(channel)
        if not live:
            return exchange()
        value, timing[lane] = timed(exchange)
        return value

    def negative(inputs, healthy, template):
        if miner is not None:
            return mine_negative(inputs, healthy, template, miner, timeout, miner_sha)
        return retained_negative(inputs, healthy, template, miner_sha)

    frames = exercise('native', lambda channel: supply(channel, packet / 'inputs', init, first, next_, negative))
    lanes = {}
    operation_counts = {}
    for mode in MODES:
        operations = folder / mode / 'native-operations.txt'
        provider_env = dict(ZPOON_ACTION_GATE_LOG=str(operations), ZPOON_ACTION_NATIVE=actors['native']['path'], LEAN_NUM_THREADS='1')
        env = os.environ | provider_env if live else None
        if live:
            env.pop('ZPOON_SAPLING_PURE_REPLAY', None)
        lanes[mode] = exercise(mode, lambda actor: worker(actor, folder / mode, originals, run, init, mode, frames, live), env)
        calls = operations.read_text().splitlines()
        require({'--note-tree-lines', '--script-primitive-lines'} <= set(calls) <= OPERATIONS,
                'only expected residual child operations: ' + mode)
        operation_counts[mode] = {key: calls.count(key) for key in sorted(OPERATIONS)}
    for field in ('cuts', 'chain'):
        equal(lanes['default'][field], lanes['compare'][field], 'equal installed state and positive source across proof modes')
    launch = dict(**pinned, runtime=runtime, timing=timing,
                  driverFlags=['-I', '-S', '-B'], residualEnv=dict(threads='1', native=actors['native']['path']))
    if live:
        (folder / 'worker.argv').write_bytes((prior / 'worker.argv').read_bytes())
        metadata_path.write_text(wire(launch))
    else:
        equal(recorded, launch, 'exact producer provenance')
    equal(digest(folder / 'worker.argv'), pinned['workerArgvSha256'], 'prior worker command changed')
    for lane in argv:
        require(not (folder / lane / 'stderr').stat().st_size, lane + ': unexpected actor diagnostic')
    semantic = dict(lanes=lanes, mutatedJob=only(rows(frames[3]), 15)['job'],
                    originalAction=only(rows(frames[1]), 15)['job'], nativeOperations=operation_counts)
    return launch, semantic


def check(root, packet, source, *, miner_sha=MINER_SHA):
    """Reconsume exact provider and historical exchanges on both native hosts."""
    root, packet, source = map(Path, (root, packet, source))
    require(all(p.is_absolute() for p in (root, packet, source)), 'readback requires absolute paths')
    require({p.name for p in packet.iterdir()} == HOSTS.keys() | {'inputs'}, 'paired packet host inventory')
    for entry in (packet / 'inputs').iterdir():
        require(entry.is_file() and not entry.is_symlink(), 'extra input entry: ' + entry.name)
    require({p.name for p in (packet / 'inputs').iterdir()} ==
            {'h421-negative.raw', 'mine.json', 'mine.stdout', 'mine.stderr'}, 'portable control input inventory')
    require(all((packet / 'inputs' / name).stat().st_size == 0 for name in ('mine.stdout', 'mine.stderr')),
            'unexpected fixture miner diagnostic')
    prior = root / 'evidence/local-action'
    reports = {}
    view = None
    for host in HOSTS:
        folder = packet / host
        files = MODES.keys() | {'native', 'worker.argv', 'launch.json'}
        if 'locations' in load(folder / 'launch.json'):
            files.add('residual-native')
        require(not folder.is_symlink() and {p.name for p in folder.iterdir()} == files, 'paired host capture inventory')
        for lane in (*MODES, 'native'):
            directory = folder / lane
            files = {'argv.json', 'stdin.jsonl', 'stdout.jsonl', 'stderr'}
            if lane in MODES:
                files |= {'prefix.jsonl', 'native-operations.txt'}
            require(not directory.is_symlink() and {p.name for p in directory.iterdir()} == files,
                    'exact causal files: ' + lane)
        require(all(not p.is_symlink() and (p.is_dir() or p.is_file()) for p in folder.rglob('*')),
                'nonportable host capture entry')
        launch, observed = run_host(packet, prior / host, prior / host, source, host, miner_sha=miner_sha)
        if view is not None:
            equal(observed, view, 'full deterministic mode observations across hosts')
        view = observed
        historical = linked(prior / host / 'actors/redjubjub_history', source,
                            {'actor': launch['actors']['history']}, stamp, lanes=(), target='redjubjub_history')
        reports[host] = dict(runtime=launch['runtime'], timing=launch['timing'], actors=launch['actors'],
                             historyBuild=historical, providerLedger=launch['ledger'])
    for role in ROLES:
        require(len({record['actors'][role]['sha256'] for record in reports.values()}) == len(HOSTS), 'different native platform executable: ' + role)
    default, compare = (view['lanes'][name] for name in MODES)
    return dict(status='checked', hosts=reports, reviewedRevision=REVIEWED, sourceLeaves=launch['sourceLeaves'],
                semantic=dict(prefixHeight=419, genuineHeights=[420, 421],
                              installedCuts=[dict(**select(state['modern'], ('height', 'tip')), sha256=hash_json(state),
                                                  work=state['snapshot'][0]['state']['chainWork'],
                                                  ironwood=select(state['modern']['pools']['ironwood'],
                                                                  ('active', 'leafCount', 'root', 'valueBalance')))
                                             for state in compare['cuts']],
                              defaultRefusal=default['refusal'], comparisonNativeRefusal=compare['nativeRefusal'],
                              comparisonRefusal=compare['refusal'],
                              localAction=compare['localAction'],
                              mutatedJob=view['mutatedJob'], originalAction=view['originalAction'],
                              control='positive original native Action receipt rebound solely in the comparison boundary double',
                              reMinedInput=stamp(packet / 'inputs/h421-negative.raw'),
                              nativeOperations=view['nativeOperations']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', type=Path, required=True)
    parser.add_argument('--miner-sha256', default=MINER_SHA,
                        help='expected fixture miner digest (defaults to the original paired capture)')
    parser.add_argument('--source', type=Path, default=Path(__file__).resolve().parents[1])
    sub = parser.add_subparsers(dest='operation', required=True)
    live = sub.add_parser('run')
    live.add_argument('--host', choices=HOSTS, required=True)
    live.add_argument('--prior', type=Path, required=True)
    live.add_argument('--provenance', type=Path)
    live.add_argument('--bins', type=lambda s: Path(s).resolve(strict=True),
                      help='use byte-identical actors from this directory and the relocated prior inputs')
    live.add_argument('--miner', type=Path)
    live.add_argument('--timeout', type=int, default=600)
    detached = sub.add_parser('check')
    detached.add_argument('--root', type=Path, required=True)
    args = parser.parse_args()
    if not sha(args.miner_sha256):
        parser.error('--miner-sha256 must be a lowercase SHA-256 digest')
    if args.operation == 'check':
        print(wire(check(args.root, args.packet, args.source, miner_sha=args.miner_sha256)), end='')
        return
    require(all(p.is_absolute() for p in (args.packet, args.source, args.prior, args.provenance or args.prior)), 'run requires absolute paths')
    print(wire(run_host(args.packet, args.prior, args.provenance or args.prior, args.source, args.host,
                        live=True, timeout=args.timeout, miner=args.miner, bins=args.bins,
                        miner_sha=args.miner_sha256)[0]), end='')


if __name__ == '__main__':
    main()
