"""Qualification interposer. Record actual covered requests, not process counts.

The gate installs this file with the selected interpreter's shebang. In the
local lane there is no general BLAKE executable to fall back to. The shared
Script worker may still receive non-BLAKE events, including ECDSA.
"""
import os
import sys


def main():
    args = sys.argv[1:]
    native = os.environ['ZPOON_MONITOR_NATIVE']
    if args in (['--note-tree-lines'], ['--sapling-tree-lines']):
        os.execv(native, [native, *args])
    channel = {(): 'batch', ('--history-lines',): 'history',
               ('--script-primitive-lines',): 'script'}[tuple(args)]
    with open(os.environ['ZPOON_MONITOR_WIRE'], 'ab', buffering=0) as wire:
        if channel == 'batch':
            # Keep the original stdin attached to the one-shot provider.
            wire.write(b'{"channel":"batch"}\n')
            if 'ZPOON_MONITOR_BLAKE' not in os.environ:
                return 78
            blake = os.environ['ZPOON_MONITOR_BLAKE']
            os.execv(blake, [blake])
        import json
        import subprocess
        provider = native if channel == 'script' else os.environ.get('ZPOON_MONITOR_BLAKE')
        child = None
        try:
            for line in sys.stdin.buffer:
                requests = json.loads(line)
                covered = channel == 'history' or any(r['kind'] == 'blake' for r in requests)
                entry = dict(channel=channel, requests=requests)
                if covered and 'ZPOON_MONITOR_BLAKE' not in os.environ:
                    wire.write(json.dumps(entry, separators=(',', ':')).encode() + b'\n')
                    return 78
                if child is None:
                    child = subprocess.Popen([provider, *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
                child.stdin.write(line)
                child.stdin.flush()
                answer = child.stdout.readline()
                entry['replies'] = json.loads(answer)
                wire.write(json.dumps(entry, separators=(',', ':')).encode() + b'\n')
                sys.stdout.buffer.write(answer)
                sys.stdout.buffer.flush()
        finally:
            if child is not None:
                child.stdin.close()
                child.wait()
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
