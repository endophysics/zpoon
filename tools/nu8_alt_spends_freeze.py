"""Freeze independently observed alternate V7 historical-spend candidates."""
import argparse
import hashlib
import json
from pathlib import Path


def identity(path):
    data = path.read_bytes()
    return {'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}


def load(path):
    return json.loads(path.read_bytes())


def main():
    p = argparse.ArgumentParser()
    for flag in ('evidence', 'old', 'corpus', 'provider', 'output'):
        p.add_argument('--' + flag, type=Path, required=True)
    a = p.parse_args(); d = a.evidence
    names = ('h603-v7', 'h603-bad-sapling', 'h603-bad-orchard')
    original = load(a.old / 'MixedFixtures/h599-note-scan.json')
    sap, = [x for x in original['sapling'] if x['seed'] == 244 and x['position'] == 120 and not x['spent']]
    orchard, = [x for x in original['orchard'] if x['seed'] == 208 and x['position'] == 21 and not x['spent']]
    trees = {pool: load(d / f'h603-v7-{pool}.json')['blocks'][-1] for pool in ('sapling', 'orchard')}
    for pool, note in (('sapling', sap), ('orchard', orchard)):
        tree = trees[pool]
        if note['nullifierWire'] not in tree['nullifiersWire'] or note['anchorWire'] != tree['parent']['root']:
            raise ValueError(pool + ' historical witness mismatch')
    cases = {}
    txid = None
    for name in names:
        raw = (d / (name + '.raw')).read_bytes()
        meta = load(d / (name + '-mined.json'))
        if hashlib.sha256(raw).hexdigest() != meta['sha256']:
            raise ValueError('mined raw mismatch')
        if txid is None:
            txid = meta['transactionId']
        if meta['transactionId'] != txid or len(meta['mutations']) != (0 if name == 'h603-v7' else 1):
            raise ValueError('negative changed effects or wrong mutation count')
        if trees['sapling']['sha256'] != cases.get('h603-v7', meta)['sha256']:
            raise ValueError('tree does not refer to positive source')
        native = load(d / (name + '-native-shielded.json'))
        target = {'h603-bad-sapling': ('sapling', 'spendSignature'),
                  'h603-bad-orchard': ('orchard', 'actionSignature')}.get(name)
        summaries = []
        for req, response in zip(native['requests'], native['responses'], strict=True):
            if response.get('request') != req or req['scope']['rawSha256'] != meta['sha256']:
                raise ValueError('foreign native observation')
            rejected = [(call['role'], call['index']) for call in response['calls'] if not call['accepted']]
            expected = [(target[1], 0)] if target and req['pool'] == target[0] else []
            if rejected != expected:
                raise ValueError('unexpected native false result')
            summaries.append({'pool': req['pool'], 'calls': len(response['calls']), 'false': rejected})
        cases[name] = {**meta, 'rawHex': raw.hex(), 'native': summaries}
    plans = load(d / 'authorization-plans.json')
    messages = {}
    for plan in plans:
        calls = [x for x in plan['calls'] if x['args']['kind'] == 'signature']
        messages[plan['pool']] = [{'role': x['role'], 'index': x['index'], 'message': x['args']['message']} for x in calls]
        if len({x['message'] for x in messages[plan['pool']]}) != len(calls):
            raise ValueError('V7 signing sites unexpectedly share a message')
    files = ['build.log', 'generate.log', 'tree.log', 'commands.sh', 'headers.json', 'factory-transcript.jsonl', 'authorization-request.json',
             'authorization-plans.json', 'h603-v7-projection.json', 'h603-v7-sapling.json', 'h603-v7-orchard.json']
    files += [name + suffix for name in names for suffix in ('-candidate.raw', '.raw', '-mined.json', '-native-shielded.json')]
    inputs = {
        'historicalIndex': a.corpus / 'prefix.index.jsonl',
        **{f'historicalBlock{h}': a.corpus / f'blocks/{h:010}.raw' for h in (426, 483, 599, 603)},
        'parent': a.old / 'Sealed/Prefix-complete/h599.json',
        'h600': a.old / 'MixedFixtures/h600.raw',
        'h601': a.old / 'MixedFixtures/h601.raw',
        'h602': a.old / 'MixedFixtures/h602.raw',
        'h602history': a.old / 'MixedFixtures/h602-history.json',
        'h602projection': a.old / 'MixedFixtures/h602-projection.json',
        'historicalScan': a.old / 'MixedFixtures/h599-note-scan.json',
        'miner': a.old / 'MixedFixtures/target/release/nu8-suffix-miner',
        'historicalNative': a.old / 'ProductionHistorical/release/historical-canopy-reference',
        'shieldedNative': a.provider, 'fixtureFactory': d / 'nu8-suffix-spends-factory',
    }
    result = {'schema': 'configured-nu8-alt-v7-historical-spends-v1',
        'scope': 'mined original-block candidates and native component observations, not endpoint acceptance',
        'notice': 'Public deterministic nonproduction fixture keys only.', 'height': 603, 'parent': 'h602',
        'parentHeaderHash': bytes.fromhex(cases['h603-v7']['rawHex'])[4:36][::-1].hex(),
        'economics': load(d / 'h603-v7-projection.json')['economics'],
        'saplingNote': sap, 'orchardNote': orchard, 'cases': cases, 'signingSites': messages,
        'trees': {pool: {'displayRoot': row['displayRoot'], 'count': row['child']['count'],
                         'nullifiersWire': row['nullifiersWire'], 'commitmentsWire': row['commitmentsWire']}
                  for pool, row in trees.items()},
        'inputs': {name: {'file': path.name, **identity(path)} for name, path in inputs.items()},
        'externalEvidence': {name: identity(d / name) for name in files},
        'generationSources': ['tools/nu8_suffix_spends_factory.rs', 'tools/nu8_suffix_spends_build.sh',
                              'tools/nu8_alt_spends_generate.py', 'tools/nu8_alt_spends_tree.py', 'tools/nu8_alt_spends_headers.py',
                              'tools/nu8_alt_spends_freeze.py'],
        'reproduction': 'See the recorded commands in AltSpends/commands.sh; new mining may produce different headers.'}
    a.output.parent.mkdir(parents=True, exist_ok=True)
    a.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
