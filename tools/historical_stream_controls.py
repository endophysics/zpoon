#!/usr/bin/env python3
"""Exercise the compiled historical worker's staging and long-session framing."""
import argparse
import json
from pathlib import Path

from branch_sessions import HistoricalTranscript, executables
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


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('initialize', type=Path, help='existing checked genesis request')
    cli.add_argument('output', type=Path, help='new capture directory')
    cli.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    cli.add_argument('--commands', type=int, default=4100)
    cli.add_argument('--switch', type=Path, help='optional genuine genesis replacement command to stage and install')
    cli.add_argument('--mode', choices=('local', 'native'), default='native')
    cli.add_argument('--frame-bytes', type=int, help='explicit positive input-frame byte quota')
    cli.add_argument('--truncate', action='store_true', help='also close a second input after staging an uncommitted prefix')
    args = cli.parse_args()
    if args.commands < 0:
        cli.error('--commands must be nonnegative')
    root = args.root.resolve()
    binary, sha, blake, native = executables(root)
    command = [binary, sha, blake, native, args.initialize.resolve(), args.mode]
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
            final = staged_switch(actor, switch)
            require(final.commitment and final.body['stage'] is None, 'genuine staged replacement did not publish')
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
