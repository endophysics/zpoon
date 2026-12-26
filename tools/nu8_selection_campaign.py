#!/usr/bin/env python3
"""Run the opt-in mixed-history worker; retain the exact duplex streams.

Each named session starts a new process and replays its own prefix from genesis.
No imported result or observation is an input to selection.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import platform
import select
import subprocess
import sys

from mutation_module_closure import Closure
from nu8_acceptance_identity import COMMANDS, FEATURES, PROGRAMS, info
import nu8_selection_scenarios as cases
import nu8_selection_boundary as boundary
from nu8_selection_scenarios import data, genesis, originals, require, scenario, wire

ROOT = Path(__file__).resolve().parents[1]
MODULES = {'worker': 'Zcash.Runtime.NU8SelectionMain', 'controls': 'Tests.NU8SelectionControls'}
EXE = {'worker': 'lean/.lake/build/bin/nu8_selection', 'controls': 'lean/.lake/build/bin/nu8_selection_controls'}
PROVIDERS = ('sha', 'blake', 'native', 'pq', 'shielded')
LOCK = 'crates/bonsai-native/Cargo.lock'
LEGACY_PINS = {'initialize.jsonl': '1f5cbda8e0e0e43d425578c078ba265feb8056af09dfa33e4c578c3300b1ec76',
               'advance.jsonl': 'f976bcaccde6d97deffa52a78332d7df5e831378db104052fa174f833f9de268',
               'h599.json': 'e982fadeba7629b7b13a4d9025eef8d95adec9b29b27ea683e573b5ecd82fe7c'}


def put(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        require(path.read_bytes() == content, 'changed original: ' + path.name)
    else:
        path.write_bytes(content)


def prepare(source, root, inputs, name, modern, fork):
    legacy = name in cases.LEGACY_SESSIONS
    folder = cases.LEGACY if legacy else cases.FUNDED
    directory = root / folder
    fixtures = source / 'fixtures/nu8-acceptance'
    profile = (source / 'profiles/configured-regtest-nu7.json' if legacy else
               fixtures / 'configured-regtest-nu8-history.json').read_bytes()
    put(directory / 'profile.json', profile)
    for key in ('initialize.jsonl', 'advance.jsonl', 'h599.json'):
        put(directory / key, (inputs / folder / key).read_bytes())
    if legacy:
        for key in data(fixtures / 'suffix.json')['cases']:
            if key['id'] in cases.LEGACY_RAW:
                put(root / 'MixedFixtures' / (key['id'] + '.raw'), bytes.fromhex(key['rawHex']))
    else:
        require(modern is not None, 'required funded originals directory')
        put(directory / 'suffix.json', (modern / 'LiveFixtures/suffix/suffix.json').read_bytes())
        for case in cases.LIVE_RAW:
            filename = 'MixedFixtures/' + case + '.raw'
            put(root / filename, (modern / filename).read_bytes())
        tree = 'ShieldedFixtures/live-h602-ironwood.json'
        put(root / tree, (modern / tree).read_bytes())
        if name in cases.FORK_SESSIONS:
            require(fork is not None, 'required alternative historical suffix')
            lines = (directory / 'advance.jsonl').read_bytes().splitlines(keepends=True)
            put(directory / 'through505.jsonl', b''.join(lines[:505]))
            put(directory / 'h505.json', (inputs / 'FundedThrough505/h505.json').read_bytes())
            for f in ('advance.jsonl', 'h600.raw', 'mining.json', 'h599.json', 'h505-common.json'):
                put(root / cases.FORK / f, (fork / f).read_bytes())
    check_inputs(source, root, name)


def check_inputs(source, root, name):
    legacy = name in cases.LEGACY_SESSIONS
    folder = root / (cases.LEGACY if legacy else cases.FUNDED)
    fixtures = source / 'fixtures/nu8-acceptance'
    original = source / 'profiles/configured-regtest-nu7.json' if legacy else fixtures / 'configured-regtest-nu8-history.json'
    require((folder / 'profile.json').read_bytes() == original.read_bytes(), 'profile pin')
    pins = LEGACY_PINS
    if not legacy:
        live = data(folder / 'suffix.json')
        scheduled = data(fixtures / 'live-suffix.json')
        # Mining is nondeterministic. Bind the new bytes rather than attributing
        # them to the earlier miner, retaining the pinned deployment and donor.
        pins = live['prefix']
        require(set(pins) == set(LEGACY_PINS) and pins['initialize.jsonl'] == scheduled['prefix']['initialize.jsonl'],
                'funded genesis')
        for field in ('profile', 'origin', 'donor'):
            require(live[field] == scheduled[field], 'funded identity: ' + field)
        for key in cases.LIVE_RAW:
            for field in ('height', 'stage', 'plan'):
                require(live['cases'][key][field] == scheduled['cases'][key][field], key + ' ' + field)
    for key, pin in pins.items():
        require(info(folder / key)['sha256'] == pin, 'historical input: ' + key)
    if name == 'stop':
        boundary.verify(folder)
    if not legacy:
        require(info(original)['sha256'] == live['profile'], 'funded deployment')
        require(info(root / 'ShieldedFixtures/live-h602-ironwood.json')['sha256'] == live['ironwood'], 'tree witness')
    if name in cases.FORK_SESSIONS:
        lines = (folder / 'advance.jsonl').read_bytes().splitlines(keepends=True)
        require((folder / 'through505.jsonl').read_bytes() == b''.join(lines[:505]), 'common prefix')


def sources(source):
    modules = Closure(source, list(MODULES.values()), None, package_audit=True).sources
    return {'lean': modules, 'scripts': {k: info(source / k) for k in (
        'tools/nu8_selection_scenarios.py', 'tools/nu8_selection_campaign.py', 'tools/nu8_selection_boundary.py',
        'tools/nu8_header_provider.py', 'tools/nu8_transport_exchange.py',
        'tools/nu8_selection_tree.py', 'tools/nu8_selection_tree_fault.py',
        'lean/lean-toolchain', 'lean/lakefile.toml', LOCK)}}


def programs(source, providers):
    return {**{k: source / v for k, v in EXE.items()}, **{k: providers / PROGRAMS[k] for k in PROVIDERS}}


def identities(source, paths):
    def describe(k, p):
        return {**info(p), 'file': p.name, 'features': FEATURES[k],
                'target': 'aarch64-apple-darwin', 'format': subprocess.check_output(['file', '-b', p], text=True).strip()}
    require((platform.system(), platform.machine()) == ('Darwin', 'arm64'), 'this producer is Darwin arm64 only')
    inventory = {k: describe(k, p) for k, p in paths.items()}
    require(all('arm64' in x['format'] and 'Mach-O' in x['format'] for x in inventory.values()), 'native program target')
    return {'sources': sources(source), 'programs': inventory,
            'python': {'version': sys.version, **info(Path(sys.executable).resolve())},
            'build': [['lake', 'build', 'nu8_selection', 'nu8_selection_controls'], *COMMANDS[1:]],
            'deployment': '740c0985ab6a39595d4a6c329f9274daeaf03d72',
            'mainSelector': '5cd63adfac7609ea7643d0cd50ac42a74d0ba1d7',
            'scope': 'fresh genesis replay and combined selection; excluded programs identified, not embedded'}


def command(root, name, programs, lock):
    args = ['@controls' if name in ('foreign', 'faults', 'idle') else '@worker']
    if name in ('faults', 'idle'):
        args.append('--tree-' + name)
    if name == 'frames':
        args.extend(['--frame-bytes', str(cases.FRAME_BYTES)])
    if name in cases.LEGACY_SESSIONS and name != 'stop':
        args.append('--legacy-h600')
    args.extend('originals/' + str(p.relative_to(root)) for p in genesis(root, name))
    args.extend(['@sha', '@blake', '@native', '@pq', programs['pq']['sha256'], lock, '@shielded', str(cases.ROOTS[name])])
    return args


def request(step, owner, saved, tickets):
    req = dict(step.request, owner=owner)
    if step.label == 'fragmented-utf8':
        return (json.dumps(req, sort_keys=True, separators=(',', ':'), ensure_ascii=False) + '\n').encode()
    if req['op'] == 'frame':
        sample = dict(req, op='announce', advertised=1)
        if step.label in ('over-limit', 'at-limit'):
            width = cases.FRAME_BYTES - len(wire(sample)) + 1 + (step.label == 'over-limit')
            return wire(dict(sample, advertised=int('1' * width)))
        return {'invalid-utf8': b'"\xc3("\n', 'bad-json': b'[\n',
                'noncanonical': b' ' + wire(sample), 'truncated': wire(sample)[:-1]}[step.label]
    if req['op'] == 'publish':
        req['ticket'] = saved if req['ticket'] == 'saved' else tickets[req['ticket']]
    return wire(req)


def classification(name):
    return {'foreign': 'fresh controlled header exchange',
            'idle': 'fresh controlled idle exit after native validation',
            'faults': 'fresh controlled tree exchanges'}.get(name, 'fresh combined worker')


def fragments(step, line):
    if step.label == 'fragmented-utf8':
        # Deliver the leading byte of é separately from its continuation.
        split = line.index(b'\xc3') + 1
        return [line[:split], line[split:]]
    if step.label in ('at-limit', 'over-limit'):
        return [line[:1], line[1:-2], line[-2:-1], line[-1:]]
    return [line]


def run(evidence, name, paths, identity):
    root = evidence / 'originals'
    script = scenario(originals(ROOT, root, name), name)
    output = evidence / 'sessions' / name
    output.mkdir(parents=True, exist_ok=False)
    args = command(root, name, identity['programs'], info(ROOT / LOCK)['sha256'])
    actual = [str(paths[arg[1:]]) if arg.startswith('@') else
              str(evidence / arg) if arg.startswith('originals/') else arg for arg in args]
    receipts = []
    writes = {}
    with (output / 'requests.jsonl').open('xb') as sent, (output / 'replies.jsonl').open('xb') as received, \
            (output / 'stderr.log').open('xb') as err:
        worker = subprocess.Popen(actual, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err)
        def read(label, status, line=b''):
            raw = worker.stdout.readline()
            require(raw.endswith(b'\n'), name + '/' + label + ': worker ended early')
            received.write(raw)
            received.flush()
            reply = json.loads(raw)
            require(reply['status'] == status, f"{name}/{label}: expected {status}, got {reply['status']}")
            receipts.append([label, sha256(line).hexdigest(), sha256(raw).hexdigest()])
            return reply
        try:
            reply = read('genesis-replay', 'checked')
            tickets = {}
            for step in script.steps:
                saved = (reply['ticket'] or {}).get('owner')
                line = request(step, reply['owner'], saved, tickets)
                sent.write(line)
                sent.flush()
                pieces = fragments(step, line)
                early = step.label == 'over-limit'
                if name == 'frames':
                    writes[step.label] = {'sizes': list(map(len, pieces)), 'beforeLF': early}
                for piece in (pieces[:-1] if early else pieces):
                    worker.stdin.write(piece)
                    worker.stdin.flush()
                if step.label == 'truncated':
                    worker.stdin.close()
                if early:
                    # Refusal must arrive while the overlong input is still open.
                    require(select.select([worker.stdout], [], [], 10)[0], 'waiting for LF past frame limit')
                reply = read(step.label, step.status, line)
                if early:
                    worker.stdin.write(pieces[-1])
                    worker.stdin.flush()
                if step.request['op'] == 'plan' and reply['ticket']:
                    tickets[step.label] = reply['ticket']['owner']
            worker.stdin.close()
            require(not worker.stdout.read() and worker.wait() == 0, 'extra output or nonzero worker')
        finally:
            if worker.poll() is None:
                worker.kill()
                worker.wait()
            worker.stdout.close()
            worker.stdin.close()
    put(output / 'receipt.json', wire({'session': name, 'command': args, 'exit': 0,
        'classification': classification(name), 'writes': writes,
        'producer': sha256(wire(identity)).hexdigest(), 'rows': receipts}))
    print(name, len(script.steps), 'commands; exit 0', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('evidence', 'inputs', 'providers', 'modern', 'fork'):
        parser.add_argument('--' + arg, required=arg not in ('modern', 'fork'), type=Path)
    parser.add_argument('sessions', choices=list(cases.ROOTS), nargs='+')
    args = parser.parse_args()
    evidence = args.evidence.resolve()
    paths = programs(ROOT, args.providers.resolve())
    identity = identities(ROOT, paths)
    for name in args.sessions:
        prepare(ROOT, evidence / 'originals', args.inputs, name, args.modern, args.fork)
        put(evidence / 'producer.json', wire(identity))
        run(evidence, name, paths, identity)
    require(identity == identities(ROOT, paths), 'producer changed during campaign')


if __name__ == '__main__':
    main()
