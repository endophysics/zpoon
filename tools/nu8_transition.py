#!/usr/bin/env python3
"""Run independent workers. Only the detached comparison can qualify the matrix."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import platform
import shutil
import subprocess

import modern_build
from nu8_acceptance_campaign import PINS, SOURCES, REJECT, ADDITIONAL, Step, digest, wire, require
import nu8_acceptance_identity as identity
from nu8_acceptance_stages import A, B, C, D, ALT, SPENDS, L0, L1, L2, L3, X, Y, FUNDED
import nu8_acceptance_trees as runtime
import nu8_funded_prefix_verify as funded
import nu8_transition_fixtures as extras
import nu8_transition_isolates as isolates
import nu8_transition_spent_pq as spent_pq
import nu8_transition_deployments as additional
from observations import canonical_hash

ROOT = Path(__file__).resolve().parents[1]
BASE = '338ad48f05b64fd8a4dcd9947481f7c3303144f5'
DEPLOYMENT = '740c0985ab6a39595d4a6c329f9274daeaf03d72'
CONFIGURED = 'profiles/configured-regtest-nu7.json'
HISTORY = 'fixtures/nu8-acceptance/configured-regtest-nu8-history.json'
CLOCK = 'h600-local-future'
DETACH, RESTORE = 'invalidate', 'reconsider'
SOURCE = 'Zcash.Runtime.NU8Acceptance.run/Retained.switchM'
PRODUCTION = 'zebra_consensus::router::init/Request::Commit/zebra_state::init'
UNPAIRED = {'supplied', 'fault'}
REFUSALS = {**REJECT, **ADDITIONAL, extras.STRUCTURE: 'wire', extras.MEDIAN: 'header context',
            extras.EXCESS: 'sigops', CLOCK: 'header context',
            'h601-forward-reference':'missing', 'h602-bad-pq-signature':'pqScript', 'h603-spent-pq':'overwrite',
            spent_pq.NAME:'missing',
            **dict.fromkeys(('h603-duplicate-nullifiers','h604-duplicate-nullifiers'),
                'Zcash.Experimental.NU8.ShieldedState.Inventory.Error.duplicate (Zcash.Experimental.NU8.ShieldedState.Pool.sapling)')}


@dataclass(frozen=True)
class Lane:
    name: str
    cases: tuple
    funded: bool = False
    trace: bool = True
    activation: int = 600

    @property
    def variable(self):
        return self.name in additional.SOURCES or self.name == 'fork'

    @property
    def prefix(self):
        if self.variable:
            return 'Deployment/'+self.name
        return 'LivePrefix' if self.funded else 'Prefix-complete'

    @property
    def profile(self):
        if self.variable:
            return self.prefix+'/profile.json'
        return HISTORY if self.funded else CONFIGURED

    @property
    def origin(self):
        if self.variable:
            return self.name+'-parent'
        return 'live-h599' if self.funded else 'funded-h599' if self.name == 'supplied' else 'h599'

    def sequence(self):
        yield self.name + '-boot', None
        for i, case in enumerate(self.cases):
            yield f'{self.name}-{i:02}-{case}', case


# A rollback is not itself a verifier call. Reconsider is restoration of an
# already verified block; cold runs additionally require fresh full validation.
LANES = (
    Lane('expired', (extras.STRUCTURE, 'h600-invalid-equihash', 'h600-over-target', extras.MEDIAN,
                     'h600-premature-reset', extras.EXCESS, CLOCK, A,
                     'h601-bad-legacy-auth', B,
                     'h602-wrong-subsidy', 'h602-wrong-deposit', 'h602-reused-input',
                     'h602-reused-nullifier', C, 'h603-bad-old-binding', D, DETACH, RESTORE)),
    Lane('cold', (A, B, C, D), trace=False),
    Lane('untraced', ('h600-invalid-equihash', CLOCK, A, 'h601-bad-legacy-auth', B, C,
                      'h603-bad-old-binding', D), trace=False),
    Lane('anchor', (A, 'h601-foreign-anchor', B, C)),
    Lane('isolates', (A, isolates.NAMES[0], B, isolates.NAMES[1], C, isolates.NAMES[2],
                      spent_pq.NAME, isolates.NAMES[3], D, isolates.NAMES[4], isolates.NAMES[5])),
    Lane('modern-spends', (A, B, C, 'h603-bad-orchard', 'h603-bad-sapling', SPENDS)),
    Lane('coinbase', (extras.REMOVAL,)), Lane('limit', (extras.LIMIT,)),
    Lane('competing', (ALT,)),
    Lane('funded', (L0, 'live-h601-wrong-claim', L1, 'live-h602-invalid-note',
                    'live-h602-bad-binding', L2, L3, DETACH, RESTORE), True),
    Lane('funded-cold', (L0, L1, L2, L3), True),
    Lane('funded-competitor', (X, Y), True),
    Lane('supplied', (FUNDED,)),
    Lane('fault', (A, B, 'late', 'stale', C)),
)


VARIABLE = (Lane('a500',(additional.anchor.NAME,'a500-original'),True,activation=500),
            Lane('a642',(additional.BITS,additional.MEDIAN,additional.FUTURE,'a642-original','a643-original'),activation=642),
            Lane('fork',('a600-original',DETACH,RESTORE),True))
ALL = LANES + VARIABLE


def original(case):
    return {CLOCK:A, RESTORE:D, 'late':C}.get(case, case)


def name_for(lane, case):
    if case == RESTORE and lane.name == 'fork':
        return 'a600-original'
    return L3 if case == RESTORE and lane.funded else original(case)


def stamp(raw):
    return int.from_bytes(raw[100:104], 'little')


def frame(root, lane, case):
    if lane.variable:
        return additional.frame(root,lane,case)
    raw = (root / 'MixedFixtures' / (name_for(lane, case) + '.raw')).read_bytes()
    offset = 7201 if case == CLOCK else 7200 if CLOCK in lane.cases and case == A else 0
    return {'sourceHex': raw.hex(), 'receivedAt': stamp(raw) - offset}


def configured(root, lane):
    directory = root / lane.prefix
    path = (root if lane.variable else ROOT) / lane.profile
    pin = additional.profile_pin(lane) if lane.variable else SOURCES[lane.profile]
    profile = identity.load(path)
    boot = identity.load(directory / 'initialize.jsonl')
    require(boot['profileSha256'] == digest(path) == pin and
            boot['consensus'] == profile['consensus'], 'profile not selected at genesis')
    raw = bytes.fromhex(profile['consensus']['genesis']['rawHex'])
    frames = [{'sourceHex':raw.hex(), 'receivedAt':stamp(raw)}]
    tip = bytes.fromhex(profile['consensus']['genesis']['blockHash'])[::-1]
    with (directory / 'advance.jsonl').open('rb') as stream:
        for h, line in enumerate(stream, 1):
            row = json.loads(line)
            item, = row['blocks']
            source = item['request']['sourceHex']
            raw = bytes.fromhex(source)
            require(row['op'] == 'advance' and row['generation'] == h - 1 and raw[4:36] == tip,
                    f'original historical link H{h}')
            tip = sha256(sha256(raw[:1487]).digest()).digest()
            frames.append({'sourceHex':source, 'receivedAt':item['receivedAt']})
    require(len(frames) == lane.activation, 'prefix height')
    # Read-only probes are fixed before the first publication, including
    # rejected, competing and detached suffixes of this same configured cut.
    probes = sorted({frame(root, other, case)['sourceHex'] for other in ALL
                     if other.prefix == lane.prefix and other.name not in UNPAIRED
                     for case in other.cases if case not in (DETACH, RESTORE, extras.STRUCTURE)})
    return {'profile':profile, 'prefix':frames, 'trace':lane.trace, 'probes':probes}


def request(root, lane, case, previous, reference):
    if reference:
        if case is None:
            return configured(root, lane)
        if case in (DETACH, RESTORE):
            return {'op':case}
        return {'op':'commit', **frame(root, lane, case)}
    if case is None:
        return None
    if case == 'stale':
        return Step(case, op='expired').request({}, previous)
    if case == DETACH:
        return Step(case, detach=1).request({}, previous)
    return Step(case, (case,)).request({case:frame(root, lane, case)}, previous)


def contract(root, funded_lane):
    lane = next(x for x in LANES if x.funded == funded_lane)
    for key, pin in SOURCES.items():
        require(digest(ROOT / key) == pin, 'changed selected input: ' + key)
    for key, pin in PINS.items():
        if key.startswith('Prefix-complete/') or key == 'MixedFixtures/funded-h600.raw':
            require(digest(root / key) == pin, 'expired prefix identity: ' + key)
    if funded_lane:
        funded.check_saved(root, ROOT / HISTORY)
        live = identity.load(root / 'LiveFixtures/suffix.json')
        require(live['profile'] == SOURCES[HISTORY] and live['origin'] == 'configured-funding-from-genesis', 'funded origin')
        require(live['prefix'] == {name:digest(root / lane.prefix / name) for name in
                ('initialize.jsonl','advance.jsonl','h599.json')}, 'funded prefix drift')
        require(live['v6Receipts'] == digest(root / 'LiveFixtures/v6/receipts.json') and
                live['ironwood'] == digest(root / 'ShieldedFixtures/live-h602-ironwood.json'), 'funded witness identity')
        expected = live['cases']
    else:
        extras.check(root)
        isolates.check(root)
        spent_pq.check(root)
        fixtures = ROOT / 'fixtures/nu8-acceptance'
        expected = {row['id']:row for row in identity.load(fixtures / 'suffix.json')['cases']}
        expected[D] = identity.load(fixtures / 'suffix-spends.json')
        expected.update(identity.load(fixtures / 'alt-spends.json')['cases'])
        expected.update(identity.load(fixtures / 'negatives.json'))
    cases = {name_for(entry, case) for entry in LANES if entry.funded == funded_lane
             for case in entry.cases if case not in (DETACH, 'stale')}
    for key, row in expected.items():
        raw = (root / 'MixedFixtures' / (key + '.raw')).read_bytes()
        require(sha256(raw).hexdigest() == row['sha256'] and stamp(raw) == row['receivedAt'], 'original '+key)
    exceptions = {FUNDED, extras.MEDIAN, extras.STRUCTURE, extras.LIMIT, extras.EXCESS, extras.REMOVAL,
                  spent_pq.NAME, *isolates.NAMES}
    require(set(expected) - cases == (set() if funded_lane else {'h600-stale-time'}) and
            cases - set(expected) == (set() if funded_lane else exceptions), 'original case inventory')
    if funded_lane:
        additional.anchor.check(root)
        cases.update((additional.anchor.NAME,'a500-original'))
    return {'prefix':canonical_hash(configured(root, lane)),
            'deployments':{x.name:additional.inputs(root,x) for x in VARIABLE if x.funded == funded_lane},
            'blocks':{k:digest(root / 'MixedFixtures' / (k+'.raw')) for k in sorted(cases)}}


def prepare(source, root, live):
    groups = {'LivePrefix':('initialize.jsonl','advance.jsonl','h599.json','h505.json','report.json',
                            'reprocessed.json','applicability.jsonl')} if live else {
              'Prefix-complete':('initialize.jsonl','advance.jsonl','h599.json')}
    for folder, names in groups.items():
        for name in names:
            dest = root / folder / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / folder / name, dest)
    for folder in ('MixedFixtures','ShieldedFixtures'):
        (root / folder).mkdir(exist_ok=True)
        for path in (source / folder).iterdir():
            if path.name.startswith('live-') == live and path.suffix in ('.raw','.json'):
                shutil.copyfile(path, root / folder / path.name)
    if live:
        for name in ('suffix/suffix.json','v6/receipts.json','miner.jsonl','bonsai.jsonl','suffix.command.json','suffix.log'):
            dest = root / 'LiveFixtures' / name.removeprefix('suffix/')
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / 'LiveFixtures' / name, dest)
    else:
        shutil.copyfile(source / 'separating.jsonl', root / 'Proofs/separating.jsonl')
    identity.dump(root / 'Proofs' / ('funded.json' if live else 'expired.json'), contract(root, live))


def folder(root, reference):
    return root / ('Proofs/Zebra' if reference else 'Campaign')


def argv(lane, root, paths, reference):
    if reference:
        return [str(paths['zebra'])]
    command = [paths['worker']]
    if lane.name in UNPAIRED:
        command = [paths['controls'], 'supplied-funded',''] if lane.name == 'supplied' else [paths['controls'],'historical','2:late']
    if not lane.funded and not lane.variable:
        command.append('--legacy-h600')
    base = root / lane.prefix
    profile = (root if lane.variable else paths['producer']) / lane.profile
    return list(map(str, [*command, profile, base / 'initialize.jsonl', base / 'advance.jsonl',
                          paths['sha'],paths['blake'],paths['native'],paths['pq'],digest(paths['pq']),
                          digest(paths['producer'] / 'crates/bonsai-native/Cargo.lock'),paths['shielded']]))


def execute(root, lane, paths, reference):
    destination = folder(root, reference)
    destination.mkdir(parents=True, exist_ok=True)
    command = argv(lane, root, paths, reference)
    executable = Path(command[0])
    before = identity.info(executable)
    if reference:
        expected = identity.load(root / 'Proofs/Reference/closure.json')['binary']
    else:
        expected = identity.load(root / 'Proofs/Build.json')['programs']['controls' if lane.name in UNPAIRED else 'worker']['sha256']
    require(before['sha256'] == expected, 'wrong program before execution')
    cwd = paths['producer'] if not reference else ROOT
    log = destination / (lane.name+'.stderr')
    records = {}
    with log.open('xb') as err, subprocess.Popen(command, cwd=cwd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err) as child:
        previous = None
        try:
            for key, case in lane.sequence():
                sent = request(root, lane, case, previous, reference)
                if sent is not None:
                    data = wire(sent)
                    (destination / (key+'.request.json')).write_bytes(data)
                    child.stdin.write(data)
                    child.stdin.flush()
                reply = child.stdout.readline()
                require(reply.endswith(b'\n'), 'no response: '+key+'; see '+str(log))
                (destination / (key+'.json')).write_bytes(reply)
                previous = json.loads(reply)
                print(lane.name, key, previous['status'], previous.get('reason',previous.get('stage','')), flush=True)
                records[key] = {'request':canonical_hash(sent), 'response':sha256(reply).hexdigest()}
                require(previous['status'] != 'prefix-stopped', 'reference prefix stopped: '+key)
        finally:
            child.stdin.close()
        require(not child.stdout.read() and child.wait() == 0, 'unexpected extra response or exit '+lane.name)
    require(before == identity.info(executable), 'executable changed during execution')
    identity.dump(destination / (lane.name+'.run.json'), {'argv':command,'cwd':str(cwd),'host':platform.system()+'-'+platform.machine(),
        'path':PRODUCTION if reference else ('test-control' if lane.name in UNPAIRED else SOURCE), 'binary':before,
        'exit':child.returncode, 'stderr':identity.info(log), 'records':records})


def start_qualification(producer, root, programs):
    manifest = root / 'Proofs/Qualification.json'
    identity.seal_before(producer, root, programs, BASE, manifest)
    recorded = {key:dict(identity.info(path), name=path.name, file=subprocess.check_output(
        ['/usr/bin/file','-b',path],text=True).strip()) for key,path in programs.items()}
    identity.dump(root / 'Campaign/identity.json', {
        'revision':BASE, 'host':platform.system()+'-'+platform.machine(), 'programs':recorded,
        'lockSha':digest(producer / 'crates/bonsai-native/Cargo.lock')})


def produce(a):
    root, live = a.evidence.resolve(), a.group == 'funded'
    reference = a.command == 'reference'
    if a.command == 'prepare':
        prepare(a.originals.resolve(), root, live)
        return
    name = 'funded.json' if live else 'expired.json'
    selection = contract(root, live)
    require(selection == identity.load(root / 'Proofs' / name), 'changed sealed inputs')
    lanes = [x for x in ALL if x.funded == live and (not reference or x.name not in UNPAIRED)]
    if reference:
        output = a.reference.resolve()
        closure = identity.load(output / 'closure.json')
        modern_build.validate(ROOT, output, closure)
        retained = root / 'Proofs/Reference'
        retained.mkdir(exist_ok=True)
        for file in ('closure.json','metadata.json','build.jsonl','build.log'):
            if (retained / file).exists():
                require(digest(retained / file) == digest(output / file), 'changed reference build')
            else:
                shutil.copyfile(output / file, retained / file)
        paths = {'zebra':output / 'modern-transition'}
    else:
        programs = {key:Path(path) for key,path in identity.load(a.programs).items()}
        producer = a.producer.resolve()
        if not (root/'Proofs/Qualification.json').exists():
            start_qualification(producer, root, programs)
        before = identity.observe(producer, root, programs, BASE)
        require(before == identity.load(root / 'Proofs/Qualification.json')['before'], 'candidate qualification drift')
        paths = dict(programs, producer=producer)
    # Parallelism across isolated processes only. Each router still receives
    # exactly one outstanding request; neither cache nor state is shared.
    with ThreadPoolExecutor(max_workers=2 if reference else 4) as pool:
        for future in [pool.submit(execute, root, lane, paths, reference) for lane in lanes]:
            future.result()
    require(selection == contract(root, live), 'execution input drift')
    if reference:
        modern_build.validate(ROOT, output, closure)
    else:
        require(identity.observe(producer, root, programs, BASE) == before, 'candidate build drift')
    identity.dump(root / 'Proofs' / f'{a.command}-{a.group}.json', {'selection':selection,
        'beforeAfter':closure['binary'] if reference else before, 'lanes':[x.name for x in lanes]})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest='command', required=True)
    worker = ('producer','programs')
    commands = {'prepare':('originals',),'candidate':worker,'reference':('reference',),'collect':worker}
    for name,flags in commands.items():
        p = cmds.add_parser(name)
        p.add_argument('--evidence', required=True, type=Path)
        if name != 'collect':
            p.add_argument('--group', required=True, choices=('expired','funded'))
        else:
            p.set_defaults(group=None)
        for flag in flags:
            p.add_argument('--'+flag, required=True, type=Path)
    a = parser.parse_args()
    if a.command == 'collect':
        root = a.evidence.resolve()
        programs = {key:Path(path) for key,path in identity.load(a.programs).items()}
        inventory = {key+'.json':digest(folder(root, False) / (key+'.json')) for lane in ALL for key,_ in lane.sequence()}
        identity.dump(root / 'Campaign/files.json', inventory)
        identity.seal_after(root / 'Proofs/Qualification.json', a.producer.resolve(), root, programs)
        runtime.collect(root,programs['native'])
    else:
        produce(a)


if __name__ == '__main__':
    main()
