#!/usr/bin/env python3
"""Exercise and read back standalone JoinSplit retained replay at H281.

Reuse the original block bytes and native observations from the selected
04-action-guard branch input. No new native consensus verdicts are claimed.
The pre-NU6.3 blocks do not exercise the local Action proof equation.
"""

import argparse
from hashlib import sha256
from itertools import islice
import json
import os
from pathlib import Path
import platform
import sys

if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from branch_reference import normalized
from branch_sessions import HistoricalTranscript
from historical_reports import checked_attempts
from report_transport import canonical_sha
from delivery_local import BINARIES, MAIN_WORKERS, launch_path
from ironwood_local_controls import PROFILE, digest, equal, frame_with, raw, records, require, rows, wire
from work_reference import work

HOSTS = {('Darwin', 'arm64'): 'darwin-arm64', ('Linux', 'x86_64'): 'linux-x86_64'}
ROLES = ('branch', 'sha', 'blake', 'native')
FLAGS = ['local', '--local-sapling', '--local-ironwood', '--local-joinsplit-signature', 'modern']
RUNTIME = ('lean/Zcash/Runtime/Historical/BranchProbe.lean',
           'lean/Zcash/Runtime/Historical/BranchReplay.lean',
           'lean/Zcash/Runtime/Historical/SelectionProbe.lean', PROFILE)
PREFIX = 280
INPUT_SHA = '802e168a7d41779a07aaa3b9a072fd415673412aa4fc3b983e968804b49f9d57'
INIT_SHA = '4b4dde17b7cbfa9ecebd0419f57f897851b9c6fafccd331453ab51e27f20814f'
SIGNATURE = 2


def load(path):
    return json.loads(path.read_text())


def strip_signature(frame):
    return frame_with(frame, [r for r in rows(frame) if r['job']['kind'] != SIGNATURE])


def source_digests(source):
    return {name: digest(source / name) for name in RUNTIME}


def build_identity(path, info):
    build = load(path)
    equal([build['target'], build['sha256']], ['pedersen_branch', info['actors']['branch']['sha256']],
          'paired actor build must identify the launched executable')
    equal([build['inputs'][name]['sha256'] for name in RUNTIME[:-1]],
          [info['sources'][name] for name in RUNTIME[:-1]], 'paired actor build must bind replay runtime inputs')
    equal(build['build']['architecture'].startswith('Mach-O ' if info['machine'][0] == 'Darwin' else 'ELF '),
          True, 'native architecture of linked actor')
    return dict(revision=build['revision'], sha256=digest(path))


def state_digest(state):
    return canonical_sha(normalized(state))


def exercise(folder, cli=None, *, env=None, timeout=None):
    original = folder / 'original.jsonl'
    initialization = folder / 'initialize.jsonl'
    equal([digest(original), digest(initialization)], [INPUT_SHA, INIT_SHA], 'pinned selected H0–281 inputs')
    init = load(initialization)
    frames = iter(records(original))
    with HistoricalTranscript(folder / 'branch', cli, env=env, timeout=timeout).open() as actor:
        start = actor.ask()
        equal([start[k] for k in ('status', 'height', 'tip', 'joinSplitSignatureMode', 'ironwoodProofMode',
                                  'saplingProofMode')],
              ['initialized', 0, init['block']['hash'], 'local', 'local-ironwood', 'local-sapling'],
              'configured genesis')
        parent = start['tip']
        for height in range(1, PREFIX + 1):
            cmd = next(frames)
            frame, = cmd['blocks']
            job = rows(frame)[0]['job']
            equal([cmd['op'], cmd['generation'], job['height'], job['parentHash']],
                  ['advance', height - 1, height, parent], 'ordered original prefix')
            parent = job['blockHash']
            observed = actor.ask(cmd | {'blocks': [strip_signature(frame)]})
            equal([observed[k] for k in ('status', 'generation', 'height', 'tip', 'progress')],
                  ['ok', height, height, parent, 1], f'replayed original H{height}')

        original_check, = next(frames)['blocks']
        equal(list(frames), [], 'exact original input length')
        residual = strip_signature(original_check)
        wanted_jobs = [r['job'] for r in rows(original_check)]
        signature, = [j for j in wanted_jobs if j['kind'] == SIGNATURE]
        following = wanted_jobs[wanted_jobs.index(signature) + 1]
        equal([signature['txIndex'], following['txIndex'], following['kind']], [3, 3, 5],
              'distinguishing adjacent JoinSplit signature/proof jobs')
        child = signature['blockHash']
        equal([signature[k] for k in ('height', 'parentHash', 'rawSha256', 'profileSha256')],
              [PREFIX + 1, parent, sha256(raw(original_check)).hexdigest(), init['profileSha256']],
              'original child identity')

        generation, revision = PREFIX, 0
        def request(op, status, expected_rank, *, observe=False, installed=False, **fields):
            reply = actor.ask(dict(op=op, generation=generation, revision=revision, observe=observe, **fields))
            equal([reply[k] for k in ('status', 'rank', 'height', 'tip', 'progress')],
                  [status, expected_rank, PREFIX + int(installed), child if installed else parent, int(installed)], op)
            return reply

        opened = request('workOpen', 'checked', 0, observe=True, profile=init['profileId'],
                         digest=init['profileSha256'], genesis=init['block']['hash'],
                         policy=dict(anchor='research', retainedFrom=0, maxUndo=None))
        noticed = request('workReceive', 'pending', 1, parent=0, receivedAt=original_check['receivedAt'],
                          sourceHex=original_check['request']['sourceHex'])
        equal([noticed['generation'], noticed['revision']], [PREFIX, 1], 'received child ownership')
        revision = 1

        refused = request('workCheck', 'blocked', 1, observe=True, budget=1, rank=1, block=original_check)
        equal(refused['failure'], dict(stage='finish', reason='validation'), 'surplus rejected by the finisher')
        equal([refused['generation'], refused['revision'], refused['state'], refused['checked']],
              [PREFIX + 1, 2, opened['state'], opened['checked']], 'surplus must not create a retained child')
        generation, revision = PREFIX + 1, 2

        checked = request('workCheck', 'checked', 1, observe=True, budget=1, rank=1, block=residual)
        equal([checked['generation'], checked['revision'], checked['state']],
              [PREFIX + 2, 3, opened['state']], 'checked child not installed')
        generation, revision = PREFIX + 2, 3
        chosen = next(t for t in checked['checked'] if t['rank'] == 1)
        child_work = int(opened['work']) + work(int.from_bytes(raw(original_check)[104:108], 'little'))
        equal(chosen, dict(rank=1, tip=child, height=PREFIX + 1, cut=PREFIX, status='checked', work=str(child_work)),
              'retained child, exact cut and independently calculated work increment')
        planned = request('workPlan', 'checked', 1, observe=True)
        equal([planned['generation'], planned['revision'], planned['state'], planned['checked']],
              [generation, revision, opened['state'], checked['checked']], 'planned owner without installation')
        published = request('workPublish', 'published', 1, observe=True, installed=True,
                            budget=1, owner=[generation, revision])
        equal([published['generation'], published['revision'], published['work']],
              [generation + 1, revision, str(child_work)], 'fresh single-edge publication')
        state = published['state']
        equal(dict(state['maps']['prefix'])[PREFIX + 1],
              dict(height=PREFIX + 1, blockHash=child, rawSha256=signature['rawSha256']), 'installed source')
        require(state['maps']['sproutNullifiers'] != opened['state']['maps']['sproutNullifiers'],
                'installed child must change Sprout nullifiers')

    wire_jobs = [r['job'] for r in rows(residual)]
    for reply, issued in ((checked, generation), (published, generation + 1)):
        attempt, = checked_attempts(reply)
        equal([attempt['generation'] + 1, attempt['height'], attempt['mode']['action'], attempt['sourceHex']],
              [issued, PREFIX + 1, 'local-ironwood', original_check['request']['sourceHex']],
              'exact original bound to each fresh check')
        equal([r['job'] for r in attempt['normalized']], wanted_jobs, 'normalized source-order receipt inventory')
        equal([r['job'] for r in attempt['supplied'] if r['job']['kind'] != SIGNATURE], wire_jobs,
              'only residual jobs on both checks, in source order')
    return dict(prefixHeight=PREFIX, height=PREFIX + 1, tip=child, work=str(child_work),
                activeBefore=state_digest(opened['state']), published=state_digest(state),
                externalSurplus=refused['failure'], issued=[generation, generation + 1],
                signatureJob=signature, receiptKinds=[j['kind'] for j in wire_jobs])


def _selected_actors(actual, selected):
    require(actual.keys() == set(ROLES), 'selected local-action actor roster')
    names = MAIN_WORKERS | BINARIES
    for role in ROLES:
        # The replay may be on a different installation. The digest and
        # executable role must agree; its exact launch path is checked in argv.
        path = launch_path(actual[role]['path'], names[role])
        equal(actual[role], selected[role] | {'path': str(path)}, 'selected local-action actor: ' + role)


def read_packet(packet, source, selected=None):
    leaves = source_digests(source)
    folders = sorted(packet.iterdir())
    actual, expected = {f.name for f in folders}, set(HOSTS.values())
    require(actual == expected if selected is not None else bool(actual) and actual <= expected,
            'selected host inventory')
    hosts, view = {}, None
    for folder in folders:
        info = load(folder / 'identities.json')
        if selected is not None:
            action = selected / folder.name
            actors = load(action / 'run/identities.json')['actors']
            _selected_actors(info['actors'], actors)
            equal(info['build']['sha256'], digest(action / 'actors/pedersen_branch/build.json'),
                  'selected local-action actor build')
        equal(HOSTS[tuple(info['machine'])], folder.name, 'native host identity')
        equal(info['sources'], leaves, 'selected replay source leaves')
        equal(info['build'], build_identity(folder / 'build.json', info), 'recorded actor build identity')
        argv = load(folder / 'branch/argv.json')
        equal(argv, [*(info['actors'][k]['path'] for k in ROLES), info['initialization'], *FLAGS],
              'actual branch invocation')
        equal(Path(info['initialization']).name, 'initialize.jsonl', 'initialization path')
        observed = exercise(folder)
        equal(observed, load(folder / 'observed.json'), 'recorded replay result')
        if view is not None:
            equal(observed, view, 'full deterministic observations across platforms')
        view = observed
        hosts[folder.name] = info
    return dict(status='checked', hosts=hosts, semantic=view)


def check(root, packet, source):
    """Reconsume the paired captures bound to the selected local-action role."""
    return read_packet(Path(packet), Path(source), Path(root) / 'evidence/local-action')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', type=Path, required=True)
    parser.add_argument('--root', type=Path, help='delivery root for selected role readback, defaults to source')
    parser.add_argument('--source', type=Path, help='checkout used to build the linked actor, if not this checkout')
    parser.add_argument('--build', type=Path, help='linked pedersen_branch build.json')
    parser.add_argument('--prior-run', type=Path, help='04-action-guard run directory providing init and branch/stdin.jsonl')
    for key in ROLES:
        parser.add_argument('--' + key, type=Path)
    readback = parser.add_mutually_exclusive_group()
    readback.add_argument('--readback', action='store_true')
    readback.add_argument('--diagnostic-readback', action='store_true', help='check a local capture without role binding')
    parser.add_argument('--timeout', type=int, default=180)
    args = parser.parse_args()
    source = args.source.resolve() if args.source else Path(__file__).resolve().parents[1]
    packet = args.packet.resolve()
    if args.readback or args.diagnostic_readback:
        if args.build or args.prior_run or any(getattr(args, key) is not None for key in ROLES):
            parser.error('readback takes no execution inputs')
        result = check(args.root or source, packet, source) if args.readback else read_packet(packet, source)
        print(wire(result), end='')
        return
    if args.build is None or args.prior_run is None or any(getattr(args, key) is None for key in ROLES):
        parser.error('execution requires --build, --prior-run and all four actor/provider paths')
    machine = (platform.system(), platform.machine())
    folder = packet / HOSTS[machine]
    argv = [getattr(args, key).resolve() for key in ROLES]
    info = dict(machine=machine, sources=source_digests(source),
                actors={key: dict(path=str(path), sha256=digest(path)) for key, path in zip(ROLES, argv)})
    _selected_actors(info['actors'], load(args.prior_run / 'identities.json')['actors'])
    info['build'] = build_identity(args.build, info)
    folder.mkdir(parents=True)
    (folder / 'build.json').write_bytes(args.build.read_bytes())
    initialization = folder / 'initialize.jsonl'
    initialization.write_bytes((args.prior_run / 'initialize.jsonl').read_bytes())
    with (args.prior_run / 'branch/stdin.jsonl').open('rb') as prior, (folder / 'original.jsonl').open('wb') as copied:
        copied.writelines(islice(prior, PREFIX + 1))
    info['initialization'] = str(initialization)
    env = os.environ | {'LEAN_NUM_THREADS': '3'}
    env.pop('ZPOON_SAPLING_PURE_REPLAY', None)
    observed = exercise(folder, [*argv, initialization, *FLAGS], env=env, timeout=args.timeout)
    (folder / 'identities.json').write_text(wire(info))
    (folder / 'observed.json').write_text(wire(observed))
    print(wire(observed), end='')


if __name__ == '__main__':
    main()
