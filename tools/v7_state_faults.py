#!/usr/bin/env python3
"""Replay a separately checked compression schedule, perturbing its last reply."""
import json
from pathlib import Path
import sys
import time


FAULTS = ('width', 'echo', 'role', 'timeout', 'false-root')


def change(fault, reply):
    if fault == 'timeout':
        return None
    if fault == 'echo':
        return dict(reply, request=dict(reply['request'], job=reply['request']['job'] + 1))
    if fault == 'role':
        return dict(reply, request=dict(reply['request'], pool='orchard'))
    if fault == 'width':
        return dict(reply, result=reply['result'][:-2])
    if fault == 'false-root':
        return dict(reply, result=('00' if reply['result'] != '00' * 32 else '01') + '00' * 31)
    raise ValueError(fault)


def main(mode):
    directory = Path(__file__).parent
    channel = {'--note-tree-lines': 'actionTrace', '--sapling-tree-lines': 'saplingTrace'}[mode]
    plan = json.loads((directory / 'plan.json').read_bytes())
    first = True
    for line in sys.stdin.buffer:
        request, = json.loads(line)
        job, index = request['job'], request['round']
        trace = plan[channel]
        row = trace[index]
        if job not in (1, 2, 3) or request != dict(row['request'], job=job):
            raise ValueError('request diverged from selected schedule')
        if index == 0:
            with (directory / (channel + '.jsonl')).open('a') as stream:
                print(json.dumps({'job': job, 'fresh': first}), file=stream)
        first = False
        reply = dict(row['replies'][0], request=request)
        if channel == 'actionTrace' and job == 2 and index + 1 == len(trace):
            reply = change(plan['fault'], reply)
            with (directory / 'injected.json').open('x') as stream:
                json.dump({'request': request, 'reply': reply}, stream)
            if reply is None:
                # A healthy continuation must retire this stalled session first.
                time.sleep(30)
                return
        print(json.dumps([reply], separators=(',', ':')), flush=True)


if __name__ == '__main__':
    main(sys.argv[1])
