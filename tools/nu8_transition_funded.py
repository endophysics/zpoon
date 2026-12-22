#!/usr/bin/env python3
"""Generate fresh funded controls from the independently reconstructed H599.

This records factory/miner traffic and candidate projections; it does not
assert block acceptance or replace the frozen fixture pins.
"""
import argparse
import json
import os
import shlex
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def proxy(kind, args):
    out = Path(os.environ['FUNDED_RECEIPTS'])
    executable = os.environ['FUNDED_' + kind.upper()]
    if kind == 'miner':
        result = subprocess.run([executable, *args], capture_output=True, check=True)
        with (out / 'miner.jsonl').open('a') as f:
            f.write(json.dumps({'argv': args, 'stdout': result.stdout.decode(),
                                'stderr': result.stderr.decode()}) + '\n')
        sys.stdout.buffer.write(result.stdout)
        return
    process = subprocess.Popen([executable, *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                               text=True, bufsize=1)
    with (out / 'bonsai.jsonl').open('a') as f:
        for line in sys.stdin:
            process.stdin.write(line)
            process.stdin.flush()
            response = process.stdout.readline()
            if not response:
                raise RuntimeError('Bonsai factory terminated before response')
            f.write(json.dumps({'request': json.loads(line), 'response': json.loads(response)}) + '\n')
            f.flush()
            sys.stdout.write(response)
            sys.stdout.flush()
    process.stdin.close()
    if process.wait():
        raise RuntimeError('Bonsai factory failed')


def run():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--parent', type=Path, required=True, help='funded LivePrefix/h599.json')
    p.add_argument('--originals', type=Path, required=True)
    p.add_argument('--miner', type=Path, required=True)
    p.add_argument('--native', type=Path, required=True)
    p.add_argument('--workers', type=int, default=3)
    a = p.parse_args()
    base = a.originals.resolve()
    a.parent, a.miner, a.native = (p.resolve(strict=True) for p in (a.parent, a.miner, a.native))
    build = base / 'LiveBuild'
    receipts = base / 'LiveFixtures'
    receipts.mkdir(parents=True, exist_ok=True)
    bon = build / 'bonsai/release/bonsai-native'
    shielded = build / 'shielded/release/shielded-native'
    env = dict(os.environ, FUNDED_RECEIPTS=str(receipts), FUNDED_BONSAI=str(bon), FUNDED_MINER=str(a.miner))
    # Separate wrapper names supply the protocol selection without modifying the existing generators.
    for kind in ('bonsai', 'miner'):
        wrapper = build / (kind + '-record')
        command = shlex.join([sys.executable, str(Path(__file__).resolve()), '--proxy', kind])
        wrapper.write_text('#!/bin/sh\nexec ' + command + ' "$@"\n')
        wrapper.chmod(0o755)
    def command(name, argv):
        with (receipts / (name + '.command.json')).open('x') as f:
            json.dump({'cwd': str(ROOT), 'argv': list(map(str, argv)), 'environment': {
                k: env[k] for k in ('FUNDED_RECEIPTS', 'FUNDED_BONSAI', 'FUNDED_MINER')}}, f, indent=2)
            f.write('\n')
        with (receipts / (name + '.log')).open('x') as f:
            subprocess.run(list(map(str, argv)), cwd=ROOT, env=env, stdout=f, stderr=subprocess.STDOUT, check=True)
    v6 = receipts / 'v6'
    if not (v6 / 'receipts.json').exists():
        command('v6', [sys.executable, '-B', ROOT / 'tools/nu8_v6_coinbase.py', '--height', '602',
                       '--payout', '83333355', '--factory', shielded, '--output', v6])
    suffix = receipts / 'suffix'
    command('suffix', [sys.executable, '-B', ROOT / 'tools/nu8_live_suffix.py', '--parent', a.parent,
                       '--miner', build / 'miner-record', '--bonsai', build / 'bonsai-record',
                       '--native', a.native, '--v6', v6, '--output', suffix, '--workers', str(a.workers)])
    mixed, trees = base / 'MixedFixtures', base / 'ShieldedFixtures'
    mixed.mkdir(parents=True, exist_ok=True)
    trees.mkdir(parents=True, exist_ok=True)
    for path in suffix.glob('live-*.raw'):
        dest = mixed / path.name
        with dest.open('xb') as f:
            f.write(path.read_bytes())
    with (trees / 'live-h602-ironwood.json').open('xb') as f:
        f.write((suffix / 'live-h602-ironwood.json').read_bytes())


if __name__ == '__main__':
    if len(sys.argv) >= 3 and sys.argv[1] == '--proxy':
        proxy(sys.argv[2], sys.argv[3:])
    else:
        run()
