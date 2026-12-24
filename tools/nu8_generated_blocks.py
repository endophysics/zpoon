"""Finite NU8 leaf grammar. Reconstruct templates without asking either validator.

The repair pair is deliberately issued up front. A reducer never gets to edit a
signed transaction or reuse the original PoW after changing the payment vector.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import platform
import shutil
import sys
import subprocess
import time

import nu8_header_provider as headers
import nu8_suffix as suffix
import nu8_suffix_cases as recipes
import nu8_transition_isolates as base
import v7_legacy_cases as scripts
import v7_legacy_reference as legacy
import v7_pq_reference as pq
import v7_reference as wire
import v7_transparent_cases as transparent
from nu8_acceptance_exact import exact

REVISION = 'nu8-leaf-v1'
ROOT = Path(__file__).resolve().parents[1]
ISSUER = ('tools/nu8_generated_blocks.py', 'tools/nu8_suffix.py', 'tools/nu8_suffix_cases.py',
          'tools/nu8_suffix_miner/Cargo.toml', 'tools/nu8_suffix_miner/src/main.rs',
          'crates/bonsai-native/Cargo.lock', 'crates/bonsai-native/Cargo.toml', 'crates/bonsai-native/src/main.rs')
PARENT = '589a570ca88d47af101e36955e018f2f69eec7c4d67d60ad6fee8595dd5c0ed7'
ORIGINALS = {'h600': '9f19a2f41112f040a6ae4420fffb78b8c5b5af8e45f0394837581074bfd15735',
             'live-h600': 'ebbffd0b2b58c276e4bd03f29abda06e1928629ec856b72eb696a996db739107',
             **{f'h{h}': digest for h, digest in base.ORIGINALS.items()}}


def choices(seed):
    if type(seed) is not int or not 0 <= seed < 2**64:
        raise ValueError('seed must be uint64')

    def draw(label, bound):
        data = REVISION.encode() + b'\0' + seed.to_bytes(8, 'big') + label.encode('ascii')
        return int.from_bytes(sha256(data).digest(), 'big') % bound

    def split(label, start):
        return {'seconds': 1 + draw(label + '/time', 30), 'split': start + draw(label + '/split', 7),
                'tag': 1 + draw(label + '/tag', 15), 'padding': 1 + draw(label + '/nop', 3)}

    return {'first': split('first', 1), 'second': split('second', 8),
            'spend': split('spend', 1), 'older': split('older', 1),
            'repair': {'seconds': 0, 'split': 0, 'padding': 0, 'tag': 2},
            'funded': {'seconds': 1 + draw('funded/time', 30)},
            'delay': 1 + draw('selection/delay', 7)}


def payouts(value, option):
    split = option['split']
    script = bytes([0x50 + option['tag']])
    if not split:
        return [transparent.legacy(value, script)]
    if value <= split:
        raise ValueError('payout split exceeds available value')
    return [transparent.legacy(value - split, b'\x51' + b'\x61' * option['padding']),
            transparent.legacy(split, script)]


class Signing:
    """Record and later consume exactly one request per fixture-factory call."""
    def __init__(self, factory=None, rows=None):
        self.factory, self.retained, self.rows = factory, rows, []
        self.seconds = []

    def sign(self, message):
        request = {'seed': 37, 'message': message.hex(), 'context': pq.CONTEXT.hex()}
        if self.factory is not None:
            start = time.monotonic()
            key, signature = self.factory.sign(message)
            self.seconds.append(time.monotonic() - start)
        else:
            row = self.retained[len(self.rows)]
            exact(row['request'], request, 'stale signing transcript')
            key, signature = bytes.fromhex(row['key']), bytes.fromhex(row['signature'])
        self.rows.append({'request': request, 'key': key.hex(), 'signature': signature.hex()})
        return key, signature


def templates(inputs, seed, signing):
    options = choices(seed)
    originals = {}
    for name, digest in ORIGINALS.items():
        raw = (inputs / 'MixedFixtures' / (name + '.raw')).read_bytes()
        exact(base.digest(raw), digest, 'foreign ' + name)
        originals[name] = raw
    txs = {name: base.txs(raw) for name, raw in originals.items() if name != 'live-h600'}
    result = {}

    def issue(name, height, option, group):
        raw = originals[f'h{height}']
        cut = {'profile': base.PROFILE, 'revision': wire.SOURCE, 'activation': '600',
               'maxSubsidy': '1250000000', 'parentId': raw[4:36].hex(),
               'parent': str(height - 1), 'height': str(height)}
        header = delayed(raw[:1487], option)
        result[name], _ = suffix.block_candidate(header, group, base.HISTORY.get(height, PARENT), legacy.EPOCH, cut)

    for name, height in [('first', 600), ('second', 600), ('older', 603)]:
        group = txs[f'h{height}']
        _, _, _, _, outputs, _ = recipes._frame(group[0], legacy.EPOCH, 0)
        if len(outputs) != 1 or outputs[0]['kind'] != 'legacy':
            raise ValueError('unexpected reward shape')
        option = options[name]
        cb = suffix.old_coinbase(6, legacy.EPOCH, height, payouts(int(outputs[0]['value']), option))
        issue(name, height, option, [cb, *group[1:]])
    result['funded'] = delayed(originals['live-h600'], options['funded'])
    coin = recipes._created(txs['h601'][1], legacy.EPOCH, 601, 1, 1)
    value = int(coin['value'])
    for name in ('spend', 'repair'):
        option = options[name]

        def build(script):
            return suffix.v7_transaction(legacy.EPOCH, pq_inputs=[(recipes._v7_input(coin), value)],
                                         legacy_outputs=payouts(value - 15, option), unlocks=[script],
                                         fee=13, removal=2)

        healthy = suffix.sign_pq(signing, build, [coin], legacy.EPOCH, 1)
        exact(healthy['commitment'].hex(), coin['commitment'], 'fixture key vs shared output 1')
        issue(name, 602, option, [txs['h602'][0], healthy['transaction']])
        other = sha256(b'nu8-other-site:' + healthy['message']).digest()
        key, signature = signing.sign(other)
        if (key != healthy['key'] or other == healthy['message'] or signature == healthy['signature']
                or len(signature) != len(healthy['signature'])):
            raise ValueError('not a signature-only association fault')
        bad = build(scripts.push(signature) + scripts.push(healthy['body']))
        issue(name + '-wrong', 602, option, [txs['h602'][0], bad])
    return result


def delayed(raw, option):
    stamp = int.from_bytes(raw[100:104], 'little') + option['seconds']
    return raw[:100] + stamp.to_bytes(4, 'little') + raw[104:]


def original(template, product, miner, workers):
    exact(product['command'], [miner, template[:140].hex(), str(workers)], 'miner template')
    header = bytes.fromhex(product['stdout'].strip())
    if len(header) != 1487 or header[:108] != template[:108] or not headers.verify(header, 200, 9):
        raise ValueError('foreign or invalid Equihash header')
    bits = int.from_bytes(header[104:108], 'little')
    target = (bits & 0x7fffff) << (8 * ((bits >> 24) - 3))
    if int.from_bytes(sha256(sha256(header).digest()).digest(), 'little') > target:
        raise ValueError('insufficient work')
    raw = header + template[1487:]
    exact(product['sourceHex'], raw.hex(), 'retained block')
    return raw


def identity(path):
    return {'path': str(path), 'sha256': base.digest(path.read_bytes()), 'bytes': path.stat().st_size}


def generate(inputs, out, seed, miner, factory, workers=4, parallel=1):
    if not 1 <= workers <= 6 or not 1 <= parallel <= 2:
        raise ValueError('expected 1..6 solver threads and 1..2 jobs')
    out.mkdir(parents=True, exist_ok=False)
    started = time.monotonic()
    ids = {'miner': identity(miner), 'factory': identity(factory)}
    shutil.copyfile(ROOT / 'tools/nu8_suffix_miner/Cargo.lock', out / 'miner.lock')
    inspect = ['file', '-b'] if shutil.which('file') else ['readelf', '-h']
    provenance = {'sources': {p: base.digest((ROOT / p).read_bytes()) for p in ISSUER},
                  'minerLock': base.digest((out / 'miner.lock').read_bytes()),
                  'compiler': subprocess.check_output(['rustc', '-Vv'], text=True),
                  'architecture': {k: subprocess.check_output([*inspect, p], text=True).strip()
                                   for k, p in [('miner', miner), ('factory', factory)]},
                  'argv': sys.argv, 'python': sys.version}
    with suffix.BonsaiFactory(factory, seed=37) as prover:
        signing = Signing(prover)
        pending = templates(inputs, seed, signing)
    timings = {'constructAndSignSeconds': time.monotonic() - started, 'newProofs': 0,
               'signSeconds': signing.seconds}
    data = {'revision': REVISION, 'seed': seed, 'choices': choices(seed), 'signing': signing.rows,
            'workers': workers, 'parallel': parallel, 'programs': ids, 'host': platform.platform(),
            'provenance': provenance}
    (out / 'generation.json').write_text(json.dumps(data, sort_keys=True) + '\n')

    def mine(item):
        name, template = item
        command = [str(miner), template[:140].hex(), str(workers)]
        start = time.monotonic()
        proc = subprocess.run(command, capture_output=True, text=True, timeout=1800)
        product = {'command': command, 'stdout': proc.stdout, 'stderr': proc.stderr,
                   'exit': proc.returncode, 'seconds': time.monotonic() - start,
                   'sourceHex': proc.stdout.strip() + template[1487:].hex()}
        (out / (name + '.json')).write_text(json.dumps(product, sort_keys=True) + '\n')
        proc.check_returncode()
        raw = original(template, product, str(miner), workers)
        print(name, base.digest(raw), product['seconds'], flush=True)

    start = time.monotonic()
    with ThreadPoolExecutor(parallel) as pool:
        list(pool.map(mine, pending.items()))
    timings['mineWallSeconds'] = time.monotonic() - start
    exact({'miner': identity(miner), 'factory': identity(factory)}, ids, 'generation binary drift')
    (out / 'timing.json').write_text(json.dumps(timings, sort_keys=True) + '\n')
