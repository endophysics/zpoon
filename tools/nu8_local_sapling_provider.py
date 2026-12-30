#!/usr/bin/env python3
"""Qualification-only relay. Refuse covered authorization, not Sapling trees or recovery."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys


def append(path, row):
    # Each record is one append write, including concurrent shielded processes.
    data = (json.dumps(row, sort_keys=True, separators=(',', ':')) + '\n').encode()
    fd = os.open(path, os.O_APPEND | os.O_WRONLY | os.O_CREAT, 0o600)
    try:
        if os.write(fd, data) != len(data):
            raise OSError('incomplete provider observation')
    finally:
        os.close(fd)


def historical(a, command):
    mode = a.native_args[0] if a.native_args else 'default'
    append(a.log, dict(provider='historical', mode=mode))
    if mode not in ('--primitives', '--sigops-prefix'):
        os.execv(command[0], command)
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
        try:
            for raw in sys.stdin.buffer:
                request = json.loads(raw)
                kinds = [j['kind'] for j in request['jobs']] if request.get('command') == 'execute' else []
                blocked = a.refuse and 6 in kinds
                append(a.log, dict(provider='historical', command=request['command'], kinds=kinds, blocked=blocked))
                if blocked:
                    return 86
                child.stdin.write(raw)
                child.stdin.flush()
                reply = child.stdout.readline()
                if not reply:
                    raise RuntimeError('historical provider closed before a reply')
                sys.stdout.buffer.write(reply)
                sys.stdout.buffer.flush()
            child.stdin.close()
            return child.wait()
        finally:
            if child.poll() is None:
                child.kill()


def shielded(a, command):
    data = sys.stdin.buffer.read()
    requests = [json.loads(line) for line in data.splitlines()]
    pools = [q.get('pool') for q in requests]
    blocked = a.refuse and 'sapling' in pools
    if blocked:
        append(a.log, dict(provider='shielded', request=requests, blocked=True))
        return 86
    call = subprocess.run(command, input=data, stdout=subprocess.PIPE)
    response = [json.loads(line) for line in call.stdout.splitlines()]
    append(a.log, dict(provider='shielded', request=requests, response=response, exit=call.returncode, blocked=False))
    sys.stdout.buffer.write(call.stdout)
    return call.returncode


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('provider', choices=('historical', 'shielded'))
    p.add_argument('executable', type=Path)
    p.add_argument('log', type=Path)
    p.add_argument('--refuse', action='store_true')
    a, native_args = p.parse_known_args()
    a.native_args = native_args
    command = [str(a.executable), *a.native_args]
    return {'historical': historical, 'shielded': shielded}[a.provider](a, command)


if __name__ == '__main__':
    sys.exit(main())
