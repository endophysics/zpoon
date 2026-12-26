#!/usr/bin/env python3
"""Challenge the real deployed header cut and isolate the eligible-reject mutant.

The second process is deliberately a different build, not a provider injection.
Each boot replays the same bound historical prefix. These are check times, not
selector reception ranks. No selector state is claimed by this experiment.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from mutation_module_closure import Closure
from nu8_acceptance_exact import exact
import nu8_acceptance_projection as projection
from nu8_deployment_driver import ROOT, encoded, sha, state
import nu8_deployment_mutations as mutations
from nu8_deployment_projection import Projection
from nu8_funded_prefix_mine import compact, decode
from nu8_live_suffix import digest


def cases(root, initial):
    good = (root / 'a642-original/candidate.raw').read_bytes()
    difficulty = (root / 'a642-difficulty/candidate.raw').read_bytes()
    median = (root / 'a642-permanent/candidate.raw').read_bytes()
    profile = json.loads((root / 'a642-compatible.json').read_bytes())
    co = profile['consensus']
    limit = int(co['pow']['powLimit'], 16)
    headers = projection._page_contents(initial['observed']['historical']['snapshot'])['headers']
    mtp = sorted(row['time'] for row in headers[-11:])[5]
    local = co['exceptions']['localFutureSeconds']
    bits = int.from_bytes(good[104:108], 'little')
    target = decode(bits)
    if int.from_bytes(median[100:104], 'little') > mtp or difficulty[104:108] == good[104:108]:
        raise ValueError('missing frozen permanent faults')
    if not 0 < target <= limit or int.from_bytes(digest(good), 'little') > target:
        raise ValueError('invalid positive target or hash')
    noncanonical, outside = 0x21001234, 0x207fffff
    if (compact(decode(noncanonical)) == noncanonical or compact(decode(outside)) != outside
            or decode(outside) <= limit):
        raise ValueError('invalid compact controls')
    def replace(word):
        return good[:104] + word.to_bytes(4, 'little') + good[108:]
    above = next(raw for i in range(256)
                 if int.from_bytes(digest(raw := good[:108] + bytes([i]) + good[109:]), 'little') > target)
    # The out-of-bound target also differs from the computed expected bits;
    # the shared contextual check rejects it *before* the final target guard.
    for tag, raw, reason in [('noncanonical', replace(noncanonical), 'header context'),
                             ('wrong-difficulty', difficulty, 'header context'),
                             ('outside-limit', replace(outside), 'header context'),
                             ('insufficient-work', above, 'proof of work'),
                             ('median', median, 'header context'),
                             ('deferred', good, 'local-future'), ('eligible', good, '')]:
        when = int.from_bytes(raw[100:104], 'little') - local - int(tag != 'eligible')
        yield tag, raw, when, reason


def check(root, transcript, mutant):
    before = transcript['initial']
    profile = (root / 'a642-compatible.json').read_bytes()
    control = json.loads((root / 'a642/transcript.json').read_bytes())
    exact(before['observed'], control['initial']['observed'], 'different replay predecessor')
    exact([before['status'], before['generation'], before['height'], before['issued']],
          ['initialized', 0, 641, []], 'wrong activation cut')
    projector = Projection(json.loads(profile), sha(profile), before['observed'])
    for generation, ((name, raw, when, reason), row) in enumerate(zip(
            cases(root, before), transcript['records'], strict=True)):
        exact(row['case'], name, 'case order')
        request = dict(op='switch', session=before['session'], generation=generation, detach=[],
                       blocks=[dict(sourceHex=raw.hex(), receivedAt=when)])
        exact(row['request'], request, name + ': changed original or check scope')
        after = row['response']
        attempt, = after['attempts']
        if name == 'eligible' and mutant:
            reason = 'eligible mutation'
        status = 'timeDeferred' if name == 'deferred' else ('rejected' if reason else 'ok')
        exact([after['session'], after['generation'], after['status'], after['reason'], after['progress'],
               attempt['generation'], attempt['treeJob'], attempt['height'], attempt['profile'],
               attempt['parent'], attempt['receivedAt'], attempt['status']],
              [before['session'], generation+1, status, reason, int(not reason), generation,
               generation+1, 642, sha(profile), state(before)['tip'], when, status], name + ': wrong cut')
        if reason:
            for k in ('height', 'observed', 'phase', 'issued', 'basis', 'announced'):
                exact(after[k], before[k], name + ': publication changed ' + k)
            exact([attempt['stages'], attempt['earlySource'], attempt['reason'], attempt['action'], attempt['sapling']],
                  [['admitted', 'prepared'], sha(raw), reason, [], []], name + ': late work or wrong scope')
            forbidden = {'shielded', 'recovery', 'resolution', 'transparent', 'old', 'charges', 'history'}
            if forbidden.intersection(attempt) or ('equihash' in attempt) != (name == 'eligible'):
                raise ValueError(name + ': wrong primitive dispatch')
        else:
            exact([after['height'], after['phase'], after['issued']], [642, 'modern', [generation]],
                  'eligible publication')
            projector.accept(before['observed'], after['observed'], raw, attempt=attempt,
                             session=before['session'], generation=generation)
            exact(after['observed'], control['records'][3]['response']['observed'], 'retry child differs')
        if name == 'eligible':
            exact(attempt['equihash'], dict(request=dict(job=generation, k=9, n=200, raw=raw[:1487].hex()),
                                             valid=True), 'missing fresh eligible Equihash')
        before = after


def execute(root, paths, output):
    profile = root / 'a642-compatible.json'
    prefix = root / 'a642-complete'
    lock = ROOT / 'crates/bonsai-native/Cargo.lock'
    hashes = {k: sha(p.read_bytes()) for k, p in paths.items()}
    command = [paths['worker'], profile, prefix / 'initialize.jsonl', prefix / 'advance.jsonl',
               paths['sha'], paths['blake'], paths['native'], paths['pq'], hashes['pq'],
               sha(lock.read_bytes()), paths['shielded']]
    with output.with_suffix('.stderr').open('xb') as err, subprocess.Popen(
            command, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err) as child:
        def receive():
            line = child.stdout.readline()
            if not line.endswith(b'\n'):
                raise ValueError('worker stopped or returned an incomplete record')
            return json.loads(line)
        initial = receive()
        rows = []
        for g, (tag, raw, when, _) in enumerate(cases(root, initial)):
            req = dict(op='switch', session=initial['session'], generation=g, detach=[],
                       blocks=[dict(sourceHex=raw.hex(), receivedAt=when)])
            child.stdin.write(encoded(req))
            child.stdin.flush()
            rows.append(dict(case=tag, request=req, response=receive()))
        child.stdin.close()
        if child.stdout.read() or child.wait():
            raise ValueError('unexpected worker exit')
    output.write_bytes(encoded(dict(programs=hashes, initial=initial, records=rows)))


def mutation():
    case, = [c for c in mutations.CASES if c[0] == 'reject-eligible-staged']
    _, module, _, old, new, _, _ = case
    rel = mutations.relative(module)
    src = ROOT / 'lean'
    source = (src / rel).read_text()
    if source.count(old) != 1:
        raise ValueError('mutation anchor drift')
    cone = Closure(ROOT, ['Zcash.Runtime.NU8AcceptanceProbe'], None, package_audit=True)
    altered = source.replace(old, new)
    return rel, altered, dict(module=module, before=sha(source.encode()), after=sha(altered.encode()),
        original=old, replacement=new, embedded=cone.inputs, sources=cone.sources,
        command=['lake', 'build', 'nu8_acceptance'])


def build_mutant(out, dest):
    rel, altered, record = mutation()
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT')}
    env['LEAN_NUM_THREADS'] = '3'
    shutil.copytree(ROOT / 'lean', dest, ignore=shutil.ignore_patterns('.lake', '*.olean*', '*.ilean', '*.ir'))
    for path, checksum in record['embedded'].items():
        target = dest.parent / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / path, target)
        exact(sha(target.read_bytes()), checksum, 'changed build input')
    (dest / rel).write_text(altered)
    (out / 'mutation.json').write_bytes(encoded(record))
    with (out / 'build.log').open('xb') as log:
        subprocess.run(record['command'], cwd=dest, env=env, check=True,
                       stdout=log, stderr=subprocess.STDOUT)
    return dest / '.lake/build/bin/nu8_acceptance'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['run', 'verify'])
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--retain-mutant', type=Path, help='external binary for producer identity only')
    roles = ('worker', 'sha', 'blake', 'native', 'pq', 'shielded')
    for role in roles:
        parser.add_argument('--' + role, type=Path)
    a = parser.parse_args()
    root = a.root.resolve(strict=True)
    out = root / 'header-order'
    if a.mode == 'run':
        out.mkdir()
        paths = {k: getattr(a, k).resolve(strict=True) for k in roles}
        execute(root, paths, out / 'positive.json')
        check(root, json.loads((out / 'positive.json').read_bytes()), False)
        with tempfile.TemporaryDirectory() as work:
            mutant = build_mutant(out, Path(work) / 'lean')
            execute(root, dict(paths, worker=mutant), out / 'mutant.json')
            if a.retain_mutant:
                if a.retain_mutant.resolve().is_relative_to(root):
                    parser.error('retained native binary must be outside the portable evidence')
                with mutant.open('rb') as src, a.retain_mutant.open('xb') as dst:
                    shutil.copyfileobj(src, dst)
    exact(json.loads((out / 'mutation.json').read_bytes()), mutation()[2], 'runtime mutant source closure')
    positive, mutant = [json.loads((out / name).read_bytes()) for name in ('positive.json','mutant.json')]
    control = json.loads((root / 'a642/transcript.json').read_bytes())
    exact(positive['programs'], control['programs'], 'positive producer')
    if mutant['programs']['worker'] == positive['programs']['worker']:
        raise ValueError('unchanged worker')
    exact(mutant['programs'], dict(positive['programs'], worker=mutant['programs']['worker']), 'changed provider')
    check(root, positive, False)
    check(root, mutant, True)
    print('Five compound permanent faults, local-only deferral, fresh eligible retry; isolated eligible rejection distinguished.')


if __name__ == '__main__':
    main()
