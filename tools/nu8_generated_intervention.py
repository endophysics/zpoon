#!/usr/bin/env python3
"""Test-only associated provider: preserve native replies except one verdict."""
import json
import os
import subprocess
import sys


def intervene(reply, job):
    q = reply.get('request', {})
    if q.get('pool') != 'orchard' or str(q['scope']['job']) != str(job):
        return False
    if q['scope']['ordinal'] != '1' or any(c['accepted'] is not True for c in reply['calls']):
        raise ValueError('fault requires verified Orchard occurrence 1')
    binding, = [c for c in reply['calls'] if c['role'] == 'binding' and c['index'] is None]
    binding['accepted'] = False
    return True


def main():
    # The bounded transport sends the entire request vector, then closes stdin.
    raw = sys.stdin.buffer.read()
    native = subprocess.run([os.environ['NU8_VERIFIER']], input=raw, stdout=subprocess.PIPE, check=True)
    for line in native.stdout.splitlines():
        reply = json.loads(line)
        if intervene(reply, os.environ['NU8_VERDICT_JOB']):
            with open(os.environ['NU8_VERDICT_RECEIPT'], 'xb') as receipt:
                receipt.write(line + b'\n')
            line = json.dumps(reply, separators=(',', ':'), sort_keys=True).encode()
        sys.stdout.buffer.write(line + b'\n')


if __name__ == '__main__':
    main()
