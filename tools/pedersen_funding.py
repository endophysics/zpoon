#!/usr/bin/env python3
"""Check H425's separate Sapling funding-policy exercise, without Lean or an SDK.

The original accepted block and recovery rows are retained inputs. The added
stream is a component test, not a deployed policy or a chain acceptance.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from review_transport import archive_files, digest, load, require, unique

RAW = '475473cb73255e6c38b4a47e01bf5bb4a8f612f95ce6b45f79185b19932b8503'
BLOCK = '00219937ae2fc7fd3f0907ed35bd299c902195812c69ec21ca9711b89499520a'
PROFILE = 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
RECIPIENT = '176079ebbaf1e265fc315068605779ed3574ec2db7d74bcfcbf3705176cab4e312aebba245817dc5bf29ba'
ADDRESS = 'zregtestsapling1zas8n6a6783xtlp32p5xq4mea56hfmpdklt5hn7t7dc9zak2kn339t4m5fzczlw9hu5m5xqqxy5'
POLICY = {'streamId': 4, 'startHeight': 425, 'endHeight': 426, 'numerator': 2, 'denominator': 3125,
          'targetIndex': 1, 'recipient': RECIPIENT, 'address': ADDRESS}


def compact(raw, start):
    n = raw[start]
    if n < 253:
        return n, start + 1
    width = {253: 2, 254: 4, 255: 8}[n]
    value = int.from_bytes(raw[start + 1:start + 1 + width], 'little')
    require(value >= {2: 253, 4: 1 << 16, 8: 1 << 32}[width], 'noncanonical compact integer')
    return value, start + 1 + width


def coinbase_parts(raw):
    """Independent readback for this single V6 coinbase: no Sapling spends."""
    solution_len, solution = compact(raw, 140)
    header_end = solution + solution_len
    require(sha256(sha256(raw[:header_end]).digest()).digest()[::-1].hex() == BLOCK, 'original block header')
    count, tx_start = compact(raw, header_end)
    require(count == 1, 'not a sole coinbase')
    require(raw[tx_start:tx_start + 8].hex() == '0600008098b684d8', 'not the original V6 body')
    branch = int.from_bytes(raw[tx_start + 8:tx_start + 12], 'little')
    require(int.from_bytes(raw[tx_start + 16:tx_start + 20], 'little') == 425, 'original expiry height')
    inputs, cur = compact(raw, tx_start + 20)
    require(inputs == 1 and raw[cur:cur + 36] == bytes(32) + bytes.fromhex('ffffffff'), 'not coinbase input')
    script_len, cur = compact(raw, cur + 36)
    require(raw[cur:cur + script_len] == bytes.fromhex('02a901'), 'original coinbase height bytes')
    outputs, cur = compact(raw, cur + script_len + 4)
    transparent = []
    for _ in range(outputs):
        value = int.from_bytes(raw[cur:cur + 8], 'little', signed=True)
        size, cur = compact(raw, cur + 8)
        transparent.append({'value': value, 'scriptPubKey': raw[cur:cur + size].hex()})
        cur += size
    spends, cur = compact(raw, cur)
    require(spends == 0, 'not original Sapling coinbase')
    size, cur = compact(raw, cur)
    require(size == 3 and cur + size * 756 <= len(raw), 'wrong original Sapling output frame')
    return branch, transparent, [cur + i * 756 for i in range(size)]


def source(data):
    init = load(data / 'initialize.jsonl')
    require(init['profileId'] == 'configured-regtest-nu7' and init['profileSha256'] == PROFILE, 'recorded profile')
    config = load(data / 'profile.json')
    require(digest(data / 'profile.json') == PROFILE and config['consensus'] == init['consensus'], 'profile bytes')
    frame = load(data / 'healthy.stdin.jsonl')
    installed = load(data / 'healthy.stdout.jsonl')
    origin = load(data / 'origin.json')
    for role, name in [('stdin', 'healthy.stdin.jsonl'), ('stdout', 'healthy.stdout.jsonl')]:
        provenance = origin[role]
        start, stop = provenance['slice']
        require(0 <= start < stop <= provenance['bytes'] and stop - start == (data / name).stat().st_size
                and digest(data / name) == provenance['sliceSha256'], f'original stream slice {role}')
    request = frame['request']
    raw = bytes.fromhex(request['sourceHex'])
    require(request['id'] == 'healthy' and request['start'] == 0 and request['limit'] == len(raw)
            and installed['request'] == request and sha256(raw).hexdigest() == RAW,
            'different or unassociated original input')
    branch, transparent, starts = coinbase_parts(raw)
    require(installed['status'] == 'ok' and installed['before']['height'] == 424
            and installed['installed']['height'] == 425 and installed['fullBefore']['nsmRaw'] == 0
            and installed['block']['rawSha256'] == RAW and installed['block']['hash'] == BLOCK
            and len(installed['block']['transactions']) == 1
            and installed['block']['transactions'][0]['outputs'] == transparent, 'original installed outcome')
    receipts = [item for item in frame['finalize']['receipts'] if item['job']['kind'] == 10]
    require(len(receipts) == 1, 'not unique original recovery receipt')
    receipt, = receipts
    job = receipt['job']
    require(receipt['ok'] and job['height'] == 425 and job['txIndex'] == 0 and job['profileSha256'] == PROFILE
            and job['blockHash'] == BLOCK and job['rawSha256'] == RAW, 'wrong recovery receipt association')
    accepted_outputs = receipt['recoveredOutputs']
    require(len(accepted_outputs) == len(receipt['saplingRecovery']) == len(starts)
            and accepted_outputs == installed['saplingRecovered'], 'different accepted recovery projections')
    observed = installed['saplingRecoveryLocal']
    require(len(observed) == 2 * len(starts), 'missing actual local recovery operations')
    for i, (start, trace, output) in enumerate(zip(starts, receipt['saplingRecovery'], accepted_outputs)):
        require(trace['rawSha256'] == RAW and trace['start'] == start and trace['branchId'] == branch
                and trace['outputIndex'] == i and bytes.fromhex(trace['output']) == raw[start:start + 756],
                f'wrong raw Sapling output {i}')
        calls = {call['role']: call for call in trace['calls']}
        require(len(calls) == len(trace['calls']), 'duplicate report operation')
        plain = bytes.fromhex(trace['sdkPlaintext'])
        pkd = bytes.fromhex(calls['pkd']['output'])
        require(len(plain) == 564 and len(pkd) == 32 and plain.hex() == calls['note']['output'], 'bad note readback')
        require(output == {'outputIndex': i, 'recipient': (plain[1:12] + pkd).hex(),
                           'value': int.from_bytes(plain[12:20], 'little'), 'plaintextVersion': plain[0]},
                f'not the recorded recipient/value at {i}')
        require(plain[0] == 2 and calls['gd']['input'] == plain[1:12].hex()
                and calls['commit']['output'] == raw[start + 32:start + 64].hex(), f'wrong gd or original cmu at {i}')
        for role, actual in zip(('gd', 'commit'), observed[2*i:2*i + 2]):
            require(actual['txIndex'] == 0 and actual['outputIndex'] == i and actual['start'] == start
                    and actual['rawSha256'] == RAW and actual['branchId'] == branch and actual['role'] == role
                    and actual['input'] == calls[role]['input'] and actual['local'] == actual['supplied'] == calls[role]['output']
                    and actual['match'] is True, f'local {role} not the actual original occurrence {i}')
    original = init['consensus']
    activations = original['activations']
    subsidy = original['subsidy']
    require(activations['blossom'] == 6 and activations['nu7'] > 425 and subsidy['slowStartInterval'] == 0,
            'unexpected subsidy regime')
    intervals = ((activations['blossom'] * 2) + (425 - activations['blossom'])) // subsidy['postBlossomHalvingInterval']
    total = (subsidy['maxSubsidy'] // 2) >> intervals
    require(total == 312500000 and not any(stream['startHeight'] <= 425 < stream['endHeight']
                                          for stream in subsidy['fundingStreams']), 'unexpected original funding policy')
    return total, transparent, accepted_outputs


def cases(data):
    total, transparent, recovered = source(data)
    require(load(data / 'policy.json') == POLICY, 'not the frozen component policy')
    first, target, last = recovered
    payment = {'streamId':4, 'kind':'sapling', 'address':ADDRESS, 'recipient':RECIPIENT, 'value':total * 2 // 3125}
    require(target == {'outputIndex':1, 'recipient':RECIPIENT, 'value':200000, 'plaintextVersion':2}
            and payment['value'] == target['value'], 'no genuine recovered payment for the component stream')
    altered = bytearray.fromhex(target['recipient'])
    altered[42] ^= 1
    specs = [('original', 'recorded', [], recovered, True), ('original-omitted', 'recorded', [], [], True),
             ('funded', 'component', [payment], recovered, True),
             ('omitted', 'component', [payment], [first, last], False),
             ('recipient-mismatch', 'component', [payment], [first, dict(target, recipient=altered.hex()), last], False),
             ('value-mismatch', 'component', [payment], [first, dict(target, value=200001), last], False),
             ('restored', 'component', [payment], recovered, True)]
    expected = []
    for label, policy, payments, recoveries, outcome in specs:
        remaining = payments.copy()
        for row in recoveries:
            match = next((p for p in remaining if p['kind'] == 'sapling' and
                          (p['recipient'], p['value']) == (row['recipient'], row['value'])), None)
            if match is not None:
                remaining.remove(match)
        require((not remaining) == outcome, f'independent funding computation {label}')
        expected.append({'case':label, 'policy':policy, 'height':425, 'totalSubsidy':total, 'payments':payments,
                         'transparentOutputs':transparent, 'recovered':recoveries, 'fundingSatisfied':outcome})
    return expected


def verify_index(data, sha):
    index = data / 'index.json'
    require(digest(index) == sha, 'index identity')
    files = load(index)['files']
    require(archive_files(data) == {'index.json', *files}, 'index inventory')
    for name, metadata in files.items():
        file = data / name
        require(digest(file) == metadata['sha256'] and file.stat().st_size == metadata['bytes'], f'index dependency: {name}')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('bundle', type=Path)
    cli.add_argument('--index')
    args = cli.parse_args()
    if args.index:
        verify_index(args.bundle, args.index)
    expected = cases(args.bundle)
    with (args.bundle / 'lean.stdout.jsonl').open() as stream:
        actual = [json.loads(line, object_pairs_hook=unique) for line in stream]
    require(len(actual) == len(expected), 'funding case cardinality')
    for observed, reference in zip(actual, expected):
        require(json.dumps(observed, sort_keys=True) == json.dumps(reference, sort_keys=True),
                f'funding checker disagreement: {reference["case"]}')
    print('ok: genuine H425 readback; component funding succeeds, omission and mismatches fail, restored inputs succeed')


if __name__ == '__main__':
    main()
