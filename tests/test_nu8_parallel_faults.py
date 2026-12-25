"""Run the Lean pool controls at actual H601 collector calls, never with fake receipts."""

import argparse
import json
import sys
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))

from bonsai_session import Session
from bonsai_state import same
from nu8_acceptance_campaign import PINS, SOURCES, Step, digest, require, wire

PROFILE = 'profiles/configured-regtest-nu7.json'
FIXTURE = 'fixtures/nu8-acceptance/suffix.json'
SELECTED = ('h600', 'h601-bad-legacy-auth', 'h601')
CHECKED = 'fault-pool:checked'


def run(inputs, programs, evidence):
    init, advance = ('Prefix-complete/initialize.jsonl', 'Prefix-complete/advance.jsonl')
    for name in (init, advance):
        require(digest(inputs / name) == PINS[name], 'changed historical input: ' + name)
    for name in (PROFILE, FIXTURE):
        require(digest(ROOT / name) == SOURCES[name], 'changed source fixture: ' + name)
    originals = {row['id']: row for row in json.loads((ROOT / FIXTURE).read_bytes())['cases']}
    blocks = {}
    for name in SELECTED:
        raw = (inputs / 'MixedFixtures' / (name + '.raw')).read_bytes()
        original = originals[name]
        require(sha256(raw).hexdigest() == original['sha256'], 'changed original: ' + name)
        blocks[name] = {'sourceHex': raw.hex(), 'receivedAt': original['receivedAt']}
    blocks['local-future'] = {**blocks['h600'], 'receivedAt': blocks['h600']['receivedAt'] - 7201}

    lean = ROOT / 'lean'
    sha, blake, native, pq, shielded = (path.resolve(strict=True) for path in programs)
    command = [str(lean / '.lake/build/bin/nu8_parallel_faults'), '--live',
               str(ROOT / PROFILE), str(inputs / init), str(inputs / advance), str(sha), str(blake), str(native),
               str(pq), digest(pq), digest(ROOT / 'crates/bonsai-native/Cargo.lock'), str(shielded)]
    evidence.mkdir(parents=True, exist_ok=False)
    (evidence / 'command.json').write_text(json.dumps(command, indent=2) + '\n')

    with Session(command, cwd=ROOT, stdout_path=evidence / 'stdout.jsonl', stderr_path=evidence / 'stderr') as child:
        boot = child.receive()
        require((boot['status'], boot['height']) == ('initialized', 599), 'not the genuine H599 cut')

        def submit(name, prior, height, status, reason, checked=False):
            request = wire(Step(name, (name,)).request(blocks, prior))
            (evidence / (name + '.request.json')).write_bytes(request)
            result = child.exchange(request)
            require((result['height'], result['status'], result['reason']) == (height, status, reason),
                    f'{name}: unexpected {result["status"]!r} / {result["reason"]!r} (see captured stderr)')
            require(result['session'] == prior['session'] and result['generation'] == prior['generation'] + 1,
                    name + ': retained owner did not advance')
            attempt, = result['attempts']
            require(attempt['generation'] == prior['generation'], name + ': wrong attempt generation')
            require(attempt['stages'].count(CHECKED) == int(checked), name + ': wrong pool coverage')
            if checked:
                require(attempt['scope']['block'] == originals[name]['headerHash'], name + ': wrong test source')
            if status != 'ok':
                require(result['issued'] == prior['issued'] and result['progress'] == 0, name + ': refusal issued state')
                same(result['observed'], prior['observed'], name + ': refusal changed published state')
            else:
                require(result['progress'] == 1 and len(result['issued']) == len(prior['issued']) + 1,
                        name + ': genuine continuation did not issue')
            return result

        deferred = submit('local-future', boot, 599, 'timeDeferred', 'local-future')
        require('planned' not in deferred['attempts'][0]['stages'], 'time refusal reached authorization planning')
        at600 = submit('h600', deferred, 600, 'ok', '')
        rejected = submit('h601-bad-legacy-auth', at600, 600, 'rejected', 'legacyScript', checked=True)
        submit('h601', rejected, 601, 'ok', '', checked=True)
        child.finish()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('inputs', 'sha', 'blake', 'native', 'pq', 'shielded', 'evidence'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    run(args.inputs.resolve(strict=True), (args.sha, args.blake, args.native, args.pq, args.shielded), args.evidence)
    print('NU8ParallelFaults: live pool checks, rejection noninstallation, and genuine continuation passed')


if __name__ == '__main__':
    main()
