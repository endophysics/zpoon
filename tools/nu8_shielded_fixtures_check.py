"""Exercise real fixture proofs and exact V7 signing; no block-validity claim."""
import argparse
import json
from pathlib import Path

import nu8_shielded_fixtures as fixtures
import typed_coin_cases as coins
import v7_authorization_cases as cases
import v7_authorization_reference as authorization
import v5_cases
import zip244_cases
import zip244_reference


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--factory', required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    legacy = coins._coin(9, 20)
    pq = coins._coin(12, 10, kind='pq', created=499, version=7)

    def build(payloads):
        q = cases._base()
        q['context'].update(parent='599', height='600')
        q['funding']['cut'] = dict(q['context'])
        q['entries'] = [coins._entry(legacy), coins._entry(pq)]
        source = cases._envelope(payloads, legacy, pq, height=600)
        coins._add(q, source)
        return q

    with (args.output / 'native.jsonl').open('w') as transcript:
        with fixtures.Factory(args.factory, transcript) as factory:
            request, plans = fixtures.sign_v7(factory, {2: 'output', 4: 'ironwood-negative-balance'}, build, 1)
            replies = factory.verify(plans, {'case': 'nu8-shielded-fixture-check'})
            suffix_raw, suffix_request, suffix_replies = fixtures.suffix_ironwood(
                factory, legacy, 0x42e13092, 600, 7, 2, 1)
            def old_transaction(sections):
                header = b''.join(x.to_bytes(4, 'little') for x in
                                  (0x80000005, 0x26a7270a, 0x42e13092, 0, 0))
                return header + b'\x00\x00' + sections['sapling'] + sections['orchard']

            def old_digest(raw):
                signing = {'target': 'shielded', 'inputIndex': None, 'hashType': None,
                           'previousOutputs': []}
                req = zip244_cases._base_request('fixture', raw, 'signature', signing, job=1)
                return bytes.fromhex(zip244_reference.evaluate(req)['digest'])

            raw, old_fixtures = fixtures.sign_legacy(
                factory, {'sapling': 'output', 'orchard': 'orchard'},
                old_transaction, old_digest)
            parsed = v5_cases.parse_v5(raw, 0, len(raw))
            if parsed['classification'] != 'exact':
                raise ValueError('legacy transaction did not parse exactly')
            # Reuse the V7 projection only to decode identical proof/signature
            # objects; all signature messages below come from the V5 ZIP-244 digest.
            projected = authorization.inventory(build({2: old_fixtures['sapling'],
                                                        3: old_fixtures['orchard']}), 1)
            digest = old_digest(raw).hex()
            for plan in projected:
                bundle = plan['bundle']
                for site in bundle.get('spends', bundle.get('actions', [])):
                    site['auth']['message'] = digest
                bundle['binding']['message'] = digest
                for call in plan['calls']:
                    if call['args']['kind'] == 'signature':
                        call['args']['message'] = digest
            old_replies = factory.verify(projected, {'case': 'legacy-fixture-check'})
    (args.output / 'case.json').write_text(json.dumps({'request': request, 'plans': plans, 'replies': replies,
        'legacyBytes': raw.hex(), 'legacyDigest': digest, 'legacyPlans': projected,
        'legacyReplies': old_replies, 'suffixBytes': suffix_raw.hex(),
        'suffixRequest': suffix_request, 'suffixReplies': suffix_replies}, indent=2) + '\n')
    print('validated V7: ' + ', '.join(p['pool'] for p in plans) +
          '; V5: ' + ', '.join(p['pool'] for p in projected))


if __name__ == '__main__':
    main()
