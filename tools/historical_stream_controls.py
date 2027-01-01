#!/usr/bin/env python3
"""Exercise the compiled historical worker's staging and long-session framing."""
import argparse
import json
from pathlib import Path

from branch_sessions import HistoricalTranscript, executables, local_validator_candidate
from report_transport import identical, require


def staged_switch(actor, command, *, abort=False):
    owner = [command['generation'], actor.reader.invocation]
    common = {k: command[k] for k in ('generation', 'observe')}
    blocks, undo = command['blocks'], command['undo']
    control = dict(common, blockCount=len(blocks), undoCount=len(undo))
    if 'budget' in command:
        control['budget'] = command['budget']
    stage = dict(owner=owner, next=0, blockCount=len(blocks), undoCount=len(undo))

    def receipt(request):
        report = actor.report(request)
        require(report.commitment is False and identical(report.body['stage'], stage), 'wrong staged prefix or owner')
        require(identical(report.outcome['owner'], owner), 'wrong staged response owner')
        return report.body

    entered = receipt(dict(control, op='switchBegin'))
    for key, entries in (('undo', undo), ('block', blocks)):
        for entry in entries:
            request = dict(common, op='switchAppend', owner=owner, ordinal=stage['next'], **{key: entry})
            stage['next'] += 1
            row = receipt(request)
            require(all(identical(row[k], entered[k]) for k in ('generation', 'height', 'tip')), 'staged prefix published')
    return actor.report(dict(common, op='switchAbort' if abort else 'switchCommit', owner=owner))


def local_retry(actor, switch, installed):
    """Replace a real first successor through the owner-bound staging path."""
    block, = switch['blocks']
    header = block['request']
    raw = bytearray.fromhex(header['sourceHex'])
    # The solution starts after the 140-byte header and CompactSize length.
    # Change its last byte, not the transaction sequence or Merkle root.
    offset = 141 if raw[140] < 253 else 143
    size = int.from_bytes(raw[141:143], 'little') if offset == 143 else raw[140]
    require(size in (36, 1344) and offset + size < len(raw), 'expected a supported Equihash solution')
    raw[offset + size - 1] ^= 1
    bad = block | {'request': header | {'sourceHex': raw.hex()}}
    stable = ('height', 'tip', 'head')
    current = installed.body
    command = switch | {'undo': [current['head']], 'generation': current['generation']}
    refused = staged_switch(actor, command | {'blocks': [bad]})
    require(not refused.commitment and refused.body['status'] == 'refused' and refused.body['code'] == 'finish'
            and all(current[k] == refused.body[k] for k in stable), 'invalid solution replaced the incumbent')
    status = actor.ask(dict(op='reportStatus'))
    require(identical(status['latestPublication'], current['publication']) and not status['outcome']['committed'],
            'refusal displaced the previous publication')
    retry = staged_switch(actor, command | {'generation': refused.body['generation']})
    require(retry.commitment and retry.body['tip'] == current['tip'] and retry.body['head'] != current['head'],
            'fresh staged owner did not reapply the original')
    attempt = retry.body['attempts'][0]
    require(not attempt['supplied'] and attempt['mode']['verdicts'] == 'local'
            and attempt['normalized'][0]['job']['kind'] == 0 and attempt['normalized'][1]['job']['kind'] == 1,
            'covered successor depended on an external verdict')
    status = actor.ask(dict(op='reportStatus'))
    require(status['outcome']['complete'] and status['outcome']['committed']
            and identical(status['latestPublication'], retry.body['publication']), 'wrong installed retry')
    return retry


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('initialize', type=Path, help='existing checked genesis request')
    cli.add_argument('output', type=Path, help='new capture directory')
    cli.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    cli.add_argument('--commands', type=int, default=4100)
    cli.add_argument('--switch', type=Path, help='optional genuine genesis replacement command to stage and install')
    cli.add_argument('--mode', choices=('local', 'native'), default='native')
    cli.add_argument('--local-validator', type=Path, help='original genesis; use a profile-only INIT and one H1 switch')
    cli.add_argument('--frame-bytes', type=int, help='explicit positive input-frame byte quota')
    cli.add_argument('--truncate', action='store_true', help='also close a second input after staging an uncommitted prefix')
    args = cli.parse_args()
    if args.commands < 0:
        cli.error('--commands must be nonnegative')
    root = args.root.resolve()
    binary, sha, blake, native = executables(root)
    command = [binary, sha, blake, native, args.initialize.resolve(), args.mode]
    if args.local_validator is not None:
        if args.switch is None or args.mode != 'local':
            cli.error('--local-validator needs --mode local and a one-block --switch')
        command = [binary, '--local-validator', args.local_validator.resolve(), args.initialize.resolve(),
                   '--signature-deployment', 'modern']
    if args.frame_bytes is not None:
        command += ['--frame-bytes', str(args.frame_bytes)]
    with HistoricalTranscript(args.output, command, cwd=root / 'lean', timeout=120).open() as actor:
        genesis = actor.report()
        original = {k: genesis.body[k] for k in ('generation', 'height', 'tip')}
        cheap = dict(op='reportStatus')
        for i in range(args.commands):
            report = actor.report(cheap)
            require(report.outcome['invocation'] == i + 1 and not report.commitment
                    and all(report.body[k] == v for k, v in original.items()), 'observation changed installed state')
        # Exercise the exact segment binding without needing a cheap synthetic
        # successful block. The invalid undo must remain private on abort.
        abort = staged_switch(actor, dict(op='switch', generation=0, blocks=[], undo=[1], observe=False), abort=True)
        require(not abort.commitment and abort.body['stage'] is None
                and all(abort.body[k] == v for k, v in original.items()), 'abort published a staged prefix')
        stale = actor.report(dict(op='switchCommit', generation=0, observe=False,
                                  owner=abort.outcome['owner']))
        require(not stale.commitment and stale.body['stage'] is None, 'aborted owner could be replayed')
        refused = staged_switch(actor, dict(op='switch', generation=0, blocks=[], undo=[1], observe=False))
        require(not refused.commitment and refused.body['stage'] is None
                and refused.body['height'] == original['height'] and refused.body['tip'] == original['tip'],
                'failed commit published a staged prefix')
        c = dict(generation=refused.body['generation'], observe=False)
        owner = [c['generation'], actor.reader.invocation]
        opened = actor.report(dict(c, op='switchBegin', blockCount=0, undoCount=1))
        require(opened.body['stage']['owner'] == owner, 'wrong fresh stage owner')
        bad_ordinal = actor.report(dict(c, op='switchAppend', owner=owner, ordinal=1, undo=1))
        require(not bad_ordinal.commitment and bad_ordinal.body['stage'] is None
                and bad_ordinal.body['tip'] == original['tip'], 'unordered segment did not retire the stage')
        final = actor.report(cheap)
        if args.switch is not None:
            switch = json.loads(args.switch.read_bytes())
            switch.update(generation=final.body['generation'], observe=False)
            if args.local_validator is not None:
                switch['blocks'] = [local_validator_candidate(candidate, standalone_signatures=True, standalone_phgr=True)
                                    for candidate in switch['blocks']]
            final = staged_switch(actor, switch)
            require(final.commitment and final.body['stage'] is None, 'genuine staged replacement did not publish')
            if args.local_validator is not None:
                final = local_retry(actor, switch, final)
        summary = dict(invocations=actor.reader.invocation, finalGeneration=final.body['generation'],
                       finalHeight=final.body['height'], finalTip=final.body['tip'],
                       outputFrameBytes=final.high_water['outputFrameBytes'])
    if args.truncate:
        with HistoricalTranscript(args.output / 'truncated', command, cwd=root / 'lean', timeout=120).open() as actor:
            actor.report()
            common = dict(generation=0, observe=False)
            owner = [0, actor.reader.invocation]
            actor.report(dict(common, op='switchBegin', blockCount=0, undoCount=1))
            staged = actor.report(dict(common, op='switchAppend', owner=owner, ordinal=0, undo=1))
            require(not staged.commitment and staged.body['stage']['next'] == 1
                    and all(staged.body[k] == v for k, v in original.items()), 'truncated prefix published')
        summary['truncatedInvocations'] = actor.reader.invocation
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
