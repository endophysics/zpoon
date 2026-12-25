"""Extend the leaf recipe with signed siblings and effective activation cuts."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time

from nu8_acceptance_exact import exact
import nu8_acceptance_identity as files
import nu8_generated_blocks as blocks
import nu8_generated_deployments as deployments
import nu8_generated_matrix as matrix
import nu8_generated_mixed as mixed
import nu8_generated_shielded as notes
import nu8_transition as t
from observations import canonical_hash
from review_transport import archive_files, digest, load, require

OWNERS = {'notes': notes, 'mixed': mixed, 'deployments': deployments}
FACTORIES = {'miner': 'nu8-suffix-miner', 'factory': 'bonsai-native',
             'shielded_factory': 'nu8-suffix-spends-factory', 'ironwood_factory': 'shielded-native'}
SOURCES = (*blocks.ISSUER, 'tools/nu8_suffix_spends_factory.rs', 'tools/nu8_suffix_spends_build.sh',
           'tools/nu8_generated_branches.py', 'tools/nu8_generated_matrix.py',
           'crates/shielded-native/Cargo.lock', 'crates/shielded-native/Cargo.toml',
           *(f'tools/nu8_generated_{m}.py' for m in ('deployments', 'mixed', 'shielded')),
           *(p.relative_to(t.ROOT).as_posix() for p in (t.ROOT / 'crates/shielded-native/src').rglob('*.rs')))


def _construct(inputs, folder, data, programs=None):
    miner, workers = data['programs']['miner']['path'], data['workers']
    require(type(workers) is int and 1 <= workers <= 6 and type(data['parallel']) is int
            and 1 <= data['parallel'] <= 2, 'solver concurrency')
    require(type(data['seed']) is int and 0 <= data['seed'] < 2**64, 'unsigned 64-bit seed')
    mined = folder / 'mined'
    if programs:
        mined.mkdir()

    def mine(name, template):
        path = mined / (name + '.json')
        if programs:
            command = [miner, template[:140].hex(), str(workers)]
            started = time.monotonic()
            proc = subprocess.run(command, capture_output=True, text=True, timeout=1800)
            row = dict(command=command, stdout=proc.stdout, stderr=proc.stderr, exit=proc.returncode,
                       seconds=time.monotonic()-started, sourceHex=proc.stdout.strip()+template[1487:].hex())
            files.dump(path, row)
            proc.check_returncode()
            print('mined', name, row['seconds'], flush=True)
        else:
            row = load(path)
        exact(row['exit'], 0, 'solver exit')
        return blocks.original(template, row, miner, workers)

    def family(name):
        dest = folder / name
        if programs:
            dest.mkdir()
        return OWNERS[name].construct(inputs, data['seed'], dest, programs, mine)

    if programs and data['parallel'] > 1:
        with ThreadPoolExecutor(max_workers=data['parallel']) as pool:
            batches = list(pool.map(family, OWNERS))
    else:
        batches = [family(k) for k in OWNERS]
    result = {k: v for group in batches for k, v in group.items()}
    expected = {k for names in matrix.SUFFIXES.values() for k in names}
    exact(set(result), expected, 'mandatory distinct signed products')
    exact(archive_files(mined), {k + '.json' for k in expected}, 'mined sources')
    exact(sum(map(len, batches)), len(expected), 'overlapping producers')
    result.update({k: (inputs / 'MixedFixtures' / (k + '.raw')).read_bytes() for k in matrix.ANCESTORS})
    require(len(set(result.values())) == len(result), 'duplicated block under different family')
    return result


def generate(args):
    out = args.output.resolve()
    require(args.shielded_factory and args.ironwood_factory, 'both shielded fixture factories required')
    programs = {k: getattr(args, k).resolve(strict=True) for k in FACTORIES}
    ids = {k: blocks.identity(p) for k, p in programs.items()}
    out.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(t.ROOT / 'tools/nu8_suffix_miner/Cargo.lock', out / 'miner.lock')
    data = dict(revision=matrix.REVISION, base=matrix.BASE, seed=args.seed, workers=args.workers,
                parallel=args.parallel, programs=ids, host=platform.platform(), argv=sys.argv,
                sources={p: digest(t.ROOT / p) for p in SOURCES}, minerLock=digest(out / 'miner.lock'),
                compiler=subprocess.check_output(['rustc', '-Vv'], text=True),
                architecture={k: subprocess.check_output(['file', '-b', p], text=True).strip()
                              for k, p in programs.items()})
    start = time.monotonic()
    # In generation only, use the factory build's real verifier in a second
    # process. Publication uses the independently built no-feature executable.
    products = _construct(args.inputs.resolve(strict=True), out, data, dict(programs, shielded=programs['ironwood_factory']))
    exact({k: blocks.identity(p) for k, p in programs.items()}, ids, 'generation binary change')
    data.update(seconds=time.monotonic()-start, originals={k: sha256(v).hexdigest() for k,v in products.items()},
                witnesses={p: digest(out / p) for p in sorted(archive_files(out))})
    files.dump(out / 'generation.json', data)


def consume(inputs, products):
    data = load(products / 'generation.json')
    exact([data['revision'], data['base'], data['sources'], data['minerLock']],
          [matrix.REVISION, matrix.BASE, {p: digest(t.ROOT / p) for p in SOURCES}, digest(products / 'miner.lock')],
          'generation sources, compiler inputs and solver lock')
    exact(set(data['programs']), set(FACTORIES), 'factory roster')
    for key, name in FACTORIES.items():
        record = data['programs'][key]
        require(Path(record['path']).name == name and record['bytes'] > 0 and len(bytes.fromhex(record['sha256'])) == 32
                and data['architecture'][key] and 'rustc 1.91.0' in data['compiler'], 'prover identity: ' + key)
    exact(data['witnesses'], {p: digest(products / p) for p in archive_files(products) - {'generation.json'}},
          'generator witness inventory')
    originals = _construct(inputs, products, data)
    exact(data['originals'], {k: sha256(v).hexdigest() for k, v in originals.items()}, 'signed original identities')
    return data, originals


def _lane(inputs, originals, name, prefix, activation, funded, steps):
    variable = prefix.startswith('Deployment/')
    profile = (t.additional.profile_pin(next(x for x in t.VARIABLE if x.prefix == prefix))
               if variable else t.SOURCES[t.CONFIGURED])
    pin = load(inputs / prefix / 'initialize.jsonl')['profileSha256']
    exact(profile, pin, 'pre-genesis network choice')
    parent = load(inputs / prefix / ('parent.json' if variable else 'h599.json'))['state']['snapshot'][0]['state']
    tip, height = parent['tip'], activation
    rows = []
    for product, expect in steps:
        raw = originals[product]
        exact(raw[4:36][::-1].hex(), tip, name + ' predecessor')
        rows.append(dict(case=product, product=product, parent=tip, height=height, expect=expect,
                         rawSha256=sha256(raw).hexdigest(), frame=dict(sourceHex=raw.hex(), receivedAt=t.stamp(raw)),
                         role='curated' if product in matrix.ANCESTORS else 'generated'))
        if expect['status'] == 'ok':
            height += 1
            tip = sha256(sha256(raw[:1487]).digest()).digest()[::-1].hex()
    expected = ([] if variable else list(matrix.ANCESTORS)) + list(matrix.SUFFIXES[name])
    exact([s['case'] for s in rows], expected, 'mandatory interaction and continuation')
    return dict(id=name, broad=True, activation=activation, profile=profile, prefix=prefix, funded=funded,
                origin='configured_checkpoint_origin', control=None, steps=rows, modes=list(matrix.MODES[name]))


def plan(inputs, products):
    data, originals = consume(inputs, products)
    lanes = []
    for name in matrix.PAYMENTS:
        bad, good = matrix.SUFFIXES[name]
        steps = [(k, dict(status='ok', reason='')) for k in matrix.ANCESTORS]
        steps += [(bad, dict(status='rejected', reason='shielded authorization')), (good, dict(status='ok', reason=''))]
        lanes.append(_lane(inputs, originals, name, 'Prefix-complete', 600, False, steps))
    for module in (mixed, deployments):
        lanes.extend(_lane(inputs, originals, **case) for case in module.scenarios(inputs, originals))
    exact([lane['id'] for lane in lanes], list(matrix.SUFFIXES), 'complete broader lanes')
    return dict(grammar=matrix.REVISION, seed=data['seed'], choices=canonical_hash(data), obligations=matrix.COVERAGE,
                products=data['originals'], lanes=lanes, targets=matrix.TARGETS, repairs=matrix.REPAIRS,
                shielded=notes.summary(products / 'notes'), exclusions=matrix.EXCLUDED)
