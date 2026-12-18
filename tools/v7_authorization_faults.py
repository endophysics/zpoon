#!/usr/bin/env python3
"""Qualification-only relay. Always run the real worker before altering its replies."""
import json
import os
from pathlib import Path
import subprocess
import sys


FAULTS = ('missing-job', 'extra-job', 'duplicate-job', 'reordered-pools', 'foreign-scope',
          'foreign-revision', 'duplicate-receipt', 'missing-receipt', 'extra-receipt',
          'reordered-receipts', 'wrong-ordinal', 'wrong-message', 'wrong-key',
          'wrong-proof', 'truncated-row', 'swapped-instances', 'foreign-field',
          'false-verdict', 'malformed', 'cancelled', 'unavailable-parameters')


def corrupt(fault, replies):
    if fault == 'missing-job': replies.pop()
    elif fault == 'extra-job': replies.append(replies[0])
    elif fault == 'duplicate-job': replies[-1] = replies[0]
    elif fault == 'reordered-pools': replies.reverse()
    elif fault == 'foreign-scope': replies[0]['request']['scope']['ordinal'] = '999'
    elif fault == 'foreign-revision': replies[-1]['request']['revision'] = 'InsecurePreNu6_2'
    elif fault == 'swapped-instances':
        a, b = [r['calls'][0]['args'] for r in replies if r['request']['pool'] != 'sapling']
        a['instances'], b['instances'] = b['instances'], a['instances']
    else:
        calls = replies[-1]['calls']
        if fault == 'duplicate-receipt': calls[2] = calls[1]
        elif fault == 'missing-receipt': calls.pop()
        elif fault == 'extra-receipt': calls.append(calls[-1])
        elif fault == 'reordered-receipts': calls[1], calls[2] = calls[2], calls[1]
        elif fault == 'wrong-ordinal': calls[1]['index'] = 1
        elif fault == 'wrong-message': calls[-1]['args']['message'] = calls[1]['args']['message']
        elif fault == 'wrong-key': calls[-1]['args']['key'] = calls[1]['args']['key']
        elif fault == 'wrong-proof': calls[0]['args']['proof'] = '00' * (len(calls[0]['args']['proof']) // 2)
        elif fault == 'truncated-row': calls[0]['args']['instances'][0].pop()
        elif fault == 'foreign-field': calls[0]['args']['instances'][0][3] = calls[0]['args']['instances'][1][3]
        elif fault == 'false-verdict': calls[-1]['accepted'] = False
        elif fault == 'unavailable-parameters': replies[-1] = {'error': 'operational: unavailable parameters'}
        else: raise ValueError(fault)


def main():
    payload = sys.stdin.buffer.read()
    trace = os.getenv('ZPOON_V7_TRACE')
    if trace:
        with Path(trace).open('ab') as out:
            out.write(payload)
    result = subprocess.run([os.environ['ZPOON_V7_NATIVE']], input=payload,
                            capture_output=True, timeout=40, check=True)
    if result.stderr:
        raise ValueError('worker stderr')
    if trace:
        sys.stdout.buffer.write(result.stdout)
        return
    fault = os.environ['ZPOON_V7_FAULT']
    if fault == 'malformed':
        print('{')
        return
    if fault == 'cancelled':
        sys.exit(1)
    replies = [json.loads(line) for line in result.stdout.splitlines()]
    corrupt(fault, replies)
    for reply in replies:
        print(json.dumps(reply, sort_keys=True, separators=(',', ':')))


if __name__ == '__main__':
    main()
