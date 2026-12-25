"""Mined economic siblings on the exact retained H499 and H641 histories.

Prefix accounting, header work and ZIP 221 history are projected from the
originals, not an installed cut. The history oracle takes the opaque pool
roots from pinned, source-associated native primitive receipts. Neither that
oracle nor the generator is an authorization or full-Commit result.
"""
from collections import deque
from dataclasses import dataclass
from hashlib import blake2b, sha256
import json
from pathlib import Path

from historical_difficulty_vectors import decode_compact, encode_compact
from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource
from historical_nu7_evidence import NU7_BRANCH, _scheduled
import mixed_block_reference as old
import nu8_deployment_reference as economics
from nu8_funded_prefix_mine import retarget
import nu8_suffix as suffix
import nu8_suffix_cases as recipes
from nu8_transition_deployments import SOURCES
import v7_reference as wire
import v7_transparent_cases as transparent
import zip229_reference
import zip244_reference

BRANCH = 0x42E13092
REVISION = 'nu8-deployments-v1'
RECORD = 'deployments.json'
HEADER = 1487
WINDOW = 113
DONOR_HEIGHT = 426
STEPS = {
    'a500': ((500, 'fresh', ''), (501, 'wrong-deposit', 'funding'), (501, 'fresh', ''),
             (502, 'late-deposit', 'funding'), (502, 'fresh', '')),
    'a642': ((642, 'wrong-bits', 'header context'), (642, 'wrong-subsidy', 'funding'),
             (642, 'fresh', ''), (643, 'fresh', '')),
}


def _hash(raw):
    return sha256(sha256(raw).digest()).digest()


def _equal(actual, expected, label):
    if actual != expected:
        raise ValueError(f'{label} differs')


def _word(raw, offset):
    return int.from_bytes(raw[offset:offset + 4], 'little')


def _window_row(raw):
    return _word(raw, 100), _word(raw, 104)


@dataclass(frozen=True)
class Prefix:
    consensus: dict
    sources: dict
    tip: bytes  # Wire order.
    window: tuple[tuple[int, int], ...]
    chainwork: int
    reserve: int
    deferred: int
    history: dict
    roots: tuple[bytes, bytes, bytes]  # Sapling, Orchard, Ironwood, in wire order.
    donor: dict


def _rows(root, genesis, activation, pins):
    yield genesis, None
    stream_hash = sha256()
    with (root / 'advance.jsonl').open('rb') as stream:
        for h, line in zip(range(1, activation), stream, strict=True):
            stream_hash.update(line)
            row = json.loads(line)
            block, = row['blocks']
            request = block['request']
            raw = bytes.fromhex(request['sourceHex'])
            _equal((row['op'], row['generation'], request['start'], request['limit']),
                   ('advance', h - 1, 0, len(raw)), f'H{h} original request scope')
            yield raw, block['finalize']['receipts']
    _equal(stream_hash.hexdigest(), pins['advance.jsonl'], 'pinned advance stream')


def _transactions(raw):
    end, _ = old._header(raw, 0, len(raw))
    _equal(end, HEADER, 'retained header width')
    reader = old._Reader(raw, end, len(raw))
    count, _, _ = reader.compact('historical transaction count')
    at = reader.at
    for _ in range(count):
        _, stop, tx, _, v5, v6 = old._transaction(raw, at, len(raw))
        if v5 is not None:
            txid = bytes.fromhex(zip244_reference.txid_tree(v5)['digest'])
        elif v6 is not None:
            txid = bytes.fromhex(zip229_reference.txid_tree(v6)['digest'])
        else:
            txid = _hash(raw[at:stop])
        yield txid, tx, v5, v6
        at = stop
    _equal(at, len(raw), 'historical source extent')


def _pool_roots(receipts, owner):
    roots = []
    for pool, kind in (('sapling', 7), ('orchard', 12), ('ironwood', 16)):
        receipt, = (r for r in receipts if r['job']['kind'] == kind)
        if receipt['ok'] is not True or not owner.items() <= receipt['job'].items():
            raise ValueError(f'unbound historical {pool} tree primitive')
        root = bytes.fromhex(receipt[pool + 'Root'])[::-1]
        _equal(len(root), 32, 'historical pool root width')
        roots.append(root)
    return tuple(roots)


def derive_prefix(inputs: Path, name: str) -> Prefix:
    """Reconstruct the two original cuts without opening parent.json."""
    root = inputs / 'Deployment' / name
    pins = dict(zip(('profile.json', 'initialize.jsonl', 'advance.jsonl'),
                    (pin for _, pin in SOURCES[name][:3]), strict=True))
    profile, init = ((root / key).read_bytes() for key in ('profile.json', 'initialize.jsonl'))
    for key, raw in (('profile.json', profile), ('initialize.jsonl', init)):
        _equal(sha256(raw).hexdigest(), pins[key], f'pinned {name} {key}')
    co = json.loads(profile)['consensus']
    init = json.loads(init)
    activation = co['activations']['nu8']
    _equal((activation, init['profileSha256'], init['consensus']),
           (STEPS[name][0][0], pins['profile.json'], co), 'historical deployment initialization')
    genesis = bytes.fromhex(co['genesis']['rawHex'])
    _equal((sha256(genesis).hexdigest(), _hash(genesis[:HEADER])[::-1].hex()),
           (co['genesis']['rawSha256'], co['genesis']['blockHash']), 'genesis original')
    limit = int(co['pow']['powLimit'], 16)
    a = co['activations']
    params = co['subsidy']
    epoch = HistoryEpoch(3, NU7_BRANCH)
    frontier = HistoryFrontier(epoch)
    tip = bytes(32)
    work = reserve = deferred = 0
    window = deque(maxlen=WINDOW)
    unspent, donor = {}, None
    for height, (raw, receipts) in enumerate(_rows(root, genesis, activation, pins)):
        _equal(raw[4:36], tip, f'H{height} historical parent link')
        window.append(_window_row(raw))
        target = decode_compact(window[-1][1])
        digest = _hash(raw[:HEADER])
        if not 0 < target <= limit or int.from_bytes(digest, 'little') > target:
            raise ValueError(f'H{height} historical target or work')
        work += (1 << 256) // (target + 1)
        fees, counts, actions, auths = 0, [0, 0, 0], [0, 0], []
        for ordinal, (txid, tx, v5, v6) in enumerate(_transactions(raw)):
            orchard = tx.get('orchard') or {}
            ironwood = tx.get('ironwood') or {}
            balance = (tx['saplingBalance'] + orchard.get('valueBalance', 0) + ironwood.get('valueBalance', 0)
                       + sum(js['vpubNew'] - js['vpubOld'] for js in tx['joinSplits']))
            net = sum(out['value'] for out in tx['outputs']) - balance
            if ordinal == 0:
                _equal([(i['prevHash'], i['index']) for i in tx['inputs']], [('00' * 32, 0xffffffff)],
                       f'H{height} historical coinbase')
                claim = net
            else:
                fee = sum(unspent.pop((bytes.fromhex(i['prevHash'])[::-1], i['index']))
                          for i in tx['inputs']) - net
                if fee < 0:
                    raise ValueError(f'H{height} negative historical fee')
                fees += fee
            for index, output in enumerate(tx['outputs']):
                script = output['scriptPubKey']
                if height != 0 and not script.startswith('6a') and len(script) <= 20000:
                    outpoint = txid, index
                    if outpoint in unspent:
                        raise ValueError(f'H{height} duplicate historical outpoint')
                    unspent[outpoint] = output['value']
                    if (height, ordinal, index) == (DONOR_HEIGHT, 1, 0):
                        donor = dict(hash=txid.hex(), index='0', kind='legacy', value=str(output['value']),
                                     created=str(height), version=str(tx['version']), creator=None,
                                     coinbase=False, script=script)
            if height >= a['nu7']:
                counts[0] += bool(tx['saplingSpends'] or tx['saplingCommitments'])
                for i, bundle in enumerate((orchard, ironwood)):
                    size = len(bundle.get('actions', ()))
                    counts[i + 1] += bool(size)
                    actions[i] += size
                if height > a['nu7']:
                    tree = zip229_reference.authorization_tree(v6) if v6 else zip244_reference.authorization_tree(v5)
                    auths.append(bytes.fromhex(tree['digest']))
        if height >= a['nu7']:
            if height == a['nu7']:
                reserve = co['nu7']['initialNsmValueBalance']
            schedule, reissuance = economics.issuance(co, height, reserve)
            nsm_fees = fees * 6 // 10
            reserve += nsm_fees - reissuance
            subsidy = schedule + reissuance
            owner = {'height': height, 'profileSha256': pins['profile.json'], 'blockHash': digest[::-1].hex(),
                     'parentHash': tip[::-1].hex(), 'rawSha256': sha256(raw).hexdigest()}
            roots = _pool_roots(receipts, owner)
            if auths:
                auth, _, _ = old._authorization_tree(auths)
                preimage = bytes.fromhex(frontier.cache()['root'])[::-1] + auth + bytes(32)
                commitment = blake2b(preimage, person=old.COMMITMENT_PERSONALIZATION, digest_size=32).digest()
                _equal(commitment, raw[68:100], f'H{height} source-derived historical commitment')
            source = HistorySource(digest, raw[100:108], tuple(counts), tuple(actions))
            frontier = frontier.append(source.leaf(height, roots, epoch))
        else:
            subsidy, nsm_fees = _scheduled(co, height), 0
        if height >= a['nu6']:
            change = sum(subsidy * s['numerator'] // s['denominator'] for s in params['fundingStreams']
                         if s['startHeight'] <= height < s['endHeight'] and s['recipients'][0]['kind'] == 'deferred')
            if height == a['nu6_1']:
                change -= sum(d['value'] for d in params['lockboxDisbursements'])
            _equal(claim + change, subsidy + fees - nsm_fees, f'H{height} historical coinbase funding')
            deferred += change
        tip = digest
    if donor is None or unspent.get((bytes.fromhex(donor['hash']), 0)) != int(donor['value']):
        raise ValueError('missing unspent historical donor')
    return Prefix(co, pins, tip, tuple(window), work, reserve, deferred, frontier.cache(), roots, donor)


def _draw(seed, label, bound):
    return int.from_bytes(sha256(REVISION.encode() + b'\0' + seed.to_bytes(8, 'big') + label.encode()).digest(),
                          'big') % bound


def _payouts(seed, label, amount):
    split = 1 + _draw(seed, label, 511)
    if amount <= split:
        raise ValueError('payout cannot be split')
    return [transparent.legacy(value, b'\x51') for value in (amount - split, split)]


def _donor_chain(prefix, seed, height, versions):
    coin = prefix.donor
    value = int(coin['value'])
    outs = _payouts(seed, f'H{height}/donor', value)

    def build(script):
        return suffix.v7_transaction(BRANCH, legacy_inputs=[(recipes._v7_input(coin), value)],
                                     legacy_outputs=outs, unlocks=[script])

    signed = suffix.sign_legacy_input(build, [coin], BRANCH, 1, *suffix.historical_test_key())
    group = [signed['transaction']]
    origin = recipes._created(group[0], BRANCH, height, 1, 0)
    for version in versions:
        tx = _spend_true(version, height, origin)
        group.append(tx)
        origin = recipes._created(tx, BRANCH, height, len(group), 0)
    proof = {key: signed[key].hex() for key in ('message', 'key', 'signature')}
    return group, proof, origin


def _spend_true(version, height, coin):
    return suffix.old_transaction(version, BRANCH, height, [recipes._old_input(coin)],
                                  [transparent.legacy(int(coin['value']), b'\x51')])


def _coinbase(prefix, seed, height, reserve, mutation):
    plan = economics.rewards(prefix.consensus, height, reserve)
    if plan['additional'] <= 0 or bool(plan['deposits']) != (height in (500, 501)):
        raise ValueError('non-discriminating configured economic boundary')
    deposits, subsidy = plan['deposits'], plan['subsidy']
    if mutation == 'wrong-deposit':
        (d, deferred), (f, future) = deposits
        deposits = [(d, deferred + 1), (f, future - 1)]
    elif mutation == 'late-deposit':
        # Inclusive-end bug would compute both credits with *this* block's subsidy.
        deposits = sorted((0 if s['id'] == 3 else 1, subsidy * s['numerator'] // s['denominator'])
                          for s in prefix.consensus['subsidy']['fundingStreams']
                          if s['endHeight'] == height and s['id'] in (2, 3))
        if len(deposits) != 2 or any(value <= 0 for _, value in deposits):
            raise ValueError('missing exclusive-end discriminator')
    elif mutation == 'wrong-subsidy':
        subsidy = plan['scheduled']  # Omit only the positive reserve-dependent reissuance.
    payout = subsidy - sum(value for _, value in deposits)
    outputs = _payouts(seed, f'H{height}/reward', payout)
    tx = (suffix.old_coinbase(6, BRANCH, height, outputs) if height == 643 else
          suffix.v7_coinbase(BRANCH, height, subsidy, deposits, outputs))
    return tx, plan, {'subsidy': subsidy, 'deposits': [list(pair) for pair in deposits], 'claim': payout}


def _template(prefix, seed, height, tip, history, window, txs, mutation):
    limit = int(prefix.consensus['pow']['powLimit'], 16)
    expected = retarget(window, limit)
    # The wrong word has a harder target. Meeting it also meets the correctly
    # computed target, making contextual nBits equality the separator.
    bits = encode_compact(decode_compact(expected) * 999 // 1000) if mutation == 'wrong-bits' else expected
    if mutation == 'wrong-bits' and not decode_compact(bits) < decode_compact(expected):
        raise ValueError('non-discriminating target')
    mtp = sorted(t for t, _ in window[-11:])[5]
    timestamp = max(window[-1][0], mtp) + 75 + _draw(seed, f'H{height}/time', 11)
    fields = timestamp.to_bytes(4, 'little') + bits.to_bytes(4, 'little')
    header = b'\x04\x00\x00\x00' + tip + bytes(64) + fields + bytes(32) + b'\xfd\x40\x05' + bytes(1344)
    co = prefix.consensus
    cut = dict(profile=prefix.sources['profile.json'], revision=wire.SOURCE, parentId=tip.hex(),
               parent=str(height - 1), height=str(height), activation=str(co['activations']['nu8']),
               maxSubsidy=str(co['subsidy']['maxSubsidy']))
    template, roots = suffix.block_candidate(header, txs, history['root'], BRANCH, cut)
    return template, {'time': timestamp, 'medianPast': mtp, 'bits': bits, 'expectedBits': expected,
                      **{k: roots[k] for k in ('transactionRoot', 'authorizationRoot', 'combinedCommitment')}}


def construct(inputs: Path, seed: int, folder: Path, programs: dict[str, Path] | None, mine) -> dict[str, bytes]:
    """Construct the frozen campaign cases, invoking only the caller's miner.

    In detached consumption `mine` must consume and validate retained solver
    transcripts, as for the other generated lanes. The owner manifest contains
    no paths and is checked against the reconstructed objects without writes.
    """
    if type(seed) is not int or not 0 <= seed < 2**64:
        raise ValueError('deployment seed must be uint64')
    originals, record = {}, {'revision': REVISION, 'seed': seed, 'lanes': {}}
    for name, steps in STEPS.items():
        prefix = derive_prefix(inputs, name)
        tip, history, reserve = prefix.tip, prefix.history, prefix.reserve
        window = list(prefix.window)
        deferred, fdldf, work = prefix.deferred, 0, prefix.chainwork
        frontier = HistoryFrontier(HistoryEpoch(3, BRANCH))
        donor_height = 502 if name == 'a500' else 642
        chain, auth, output = _donor_chain(prefix, seed, donor_height, (5, 6) if name == 'a500' else ())
        records = {}
        record['lanes'][name] = {'inputs': prefix.sources, 'historicalCut': {
            'parent': tip[::-1].hex(), 'history': history, 'reserve': reserve, 'deferred': deferred,
            'chainWork': str(work), 'donor': prefix.donor, 'roots': [root.hex() for root in prefix.roots],
        }, 'signing': auth, 'cases': records}
        for height, mutation, reason in steps:
            product = f'a{height}-{mutation}'
            coinbase, plan, claimed = _coinbase(prefix, seed, height, reserve, mutation)
            txs = [coinbase]
            if height == donor_height:
                txs += chain
            if height == 643:
                txs.append(_spend_true(5, height, output))
            template, header = _template(prefix, seed, height, tip, history, window, txs, mutation)
            raw = mine(product, template)
            digest = _hash(raw[:HEADER])
            if (raw[:108] != template[:108] or raw[140:143] != template[140:143] or raw[HEADER:] != template[HEADER:]
                    or int.from_bytes(digest, 'little') > decode_compact(header['bits'])):
                raise ValueError(f'{product}: miner returned foreign or insufficient-work original')
            originals[product] = raw
            deposits = dict(plan['deposits'])
            plan['deposits'] = [list(pair) for pair in plan['deposits']]
            row = {'height': height, 'parent': tip[::-1].hex(), 'parentHistoryRoot': history['root'],
                   'parentReserve': reserve, 'header': header, 'expectedEconomics': plan, 'claimed': claimed,
                   'transactions': [sha256(tx).hexdigest() for tx in txs],
                   'templateSha256': sha256(template).hexdigest(), 'originalSha256': sha256(raw).hexdigest()}
            records[product] = row
            if not reason:
                tip, reserve = digest, plan['reserve']
                deferred += deposits.get(0, 0)
                fdldf += deposits.get(1, 0)
                work += (1 << 256) // (decode_compact(header['bits']) + 1)
                window.append(_window_row(raw))
                source = HistorySource(tip, raw[100:108], (0, 0, 0), (0, 0))
                frontier = frontier.append(source.leaf(height, prefix.roots, frontier.epoch))
                history = frontier.cache()
                row['installedProjection'] = {'tip': tip[::-1].hex(), 'chainWork': str(work), 'history': history,
                                              'reserve': reserve, 'deferred': deferred, 'fdldf': fdldf}
    manifest = folder / RECORD
    if programs is None:
        _equal(json.loads(manifest.read_bytes()), record, 'source-derived deployment provenance')
    else:
        with manifest.open('x') as stream:
            json.dump(record, stream, sort_keys=True, separators=(',', ':'))
            stream.write('\n')
    return originals


def scenarios(inputs, originals):
    """Describe the installed ancestry and first-failure expectations; no suffix reuse."""
    result = []
    for name, sequence in STEPS.items():
        steps = []
        for height, mutation, reason in sequence:
            product = f'a{height}-{mutation}'
            if product not in originals:
                raise ValueError(f'missing deployment original: {product}')
            steps.append((product, {'status': 'rejected' if reason else 'ok', 'reason': reason}))
        result.append(dict(name=f'deployment-{name}', prefix=f'Deployment/{name}', activation=sequence[0][0],
                           funded=name == 'a500', steps=steps))
    return result
