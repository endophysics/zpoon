"""Experimental NU8 transparent component corpus, not node validation.

Sources: v7_legacy_cases and the independently authored typed_coin_reference /
v7_digest_reference; Bonsai signatures are frozen nonproduction public-seed
fixtures from v7_pq_cases. The expected signature outcomes are fixed per case;
no candidate output or native execution is consulted. Zebra and the SDK share
production parser/sighash components, and Zebra and the fixture factory share
Bonsai; differential agreement is not an independent proof of cryptography.
The adapter requests the cached production sighasher for a selected input and
runs the production verifier. Its API does not expose signature-check callbacks,
so the message is a candidate site message, not an observed interpreter trace.
The selected fixtures each have an actual checking opcode, but the result does
not inventory internal calls. Context is supplied, outpoints are associated to
source inputs, and neither coin existence nor chain history is authenticated.
Only V7 NU8, SIGHASH_ALL legacy and no-hash-type PQ are supported; other eras,
other hash types, shielded sites and arbitrary internal trace claims are excluded.
"""
import json

import typed_coin_reference as reference
import v7_legacy_cases as legacy
import v7_pq_cases as pq


def _coin(c):
    out = {'hash': c['hash'], 'index': int(c['index']), 'value': int(c['value'])}
    if c['kind'] == 'legacy':
        out['script'] = c['script']
    else:
        out.update(format=int(c['format']), scheme=int(c['scheme']), commitment=c['commitment'])
    return out


def _request(q, role, index=0):
    coins = [e['coin'] for e in q['entries']]
    return {'source': q['transactions'][1]['source']['bytes'],
            'legacy': [_coin(c) for c in coins if c['kind'] == 'legacy'],
            'pq': [_coin(c) for c in coins if c['kind'] == 'pq'],
            'role': role, 'index': index, 'hash_type': 1 if role == 'legacy' else None}


def _success(q, role, index, verified):
    request = _request(q, role, index)
    observed = reference.expected(q)
    if 'error' in observed:
        raise ValueError(observed['error'])
    signatures = observed['rows'][1]['signing']['signatures']
    site = next(s for s in signatures if s['kind'] == role and s['index'] == index)
    result = {'status': 'ok', **request, 'candidate_message': site['digest'], 'verified': verified}
    return request, result


def cases(root):
    # All selected scripts contain real signature checks; private test keys and
    # fixture seeds are public deterministic test material, never wallet keys.
    legacy_rows = {name: q for name, _, q in legacy.cases()
                   if name in ('legacy-checksig', 'legacy-wrong-script', 'legacy-two-distinct-signed')}
    fixtures = json.loads((root / 'fixtures/v7-pq/signatures.json').read_text())['cases']
    entry = fixtures['single']
    key = bytes.fromhex(entry['key'])
    sigs = [bytes.fromhex(s) for s in entry['signatures']]
    single = pq.signed_request('single', key, sigs)
    changed = pq.signed_request('mixed', key, sigs)
    for name, q, role, index, verdict in [
        ('legacy_signed', legacy_rows['legacy-checksig'], 'legacy', 0, True),
        ('legacy_changed_coin', legacy_rows['legacy-wrong-script'], 'legacy', 0, False),
        ('legacy_first_site', legacy_rows['legacy-two-distinct-signed'], 'legacy', 0, True),
        ('legacy_second_site', legacy_rows['legacy-two-distinct-signed'], 'legacy', 1, True),
        ('pq_signed', single, 'pq', 0, True),
        ('pq_changed_context', changed, 'pq', 0, False),
    ]:
        request, expected = _success(q, role, index, verdict)
        yield name, request, expected
    request = _request(legacy_rows['legacy-checksig'], 'legacy')
    request['legacy'][0]['hash'] = 'ab' * 32
    yield 'wrong_outpoint', request, {'status': 'precondition', 'stage': 'coin_association'}
    request = _request(single, 'pq')
    request['role'] = 'shielded'
    yield 'unsupported_shielded', request, {'status': 'unsupported', 'stage': 'role'}
    request = _request(single, 'pq')
    request['source'] = '00'
    yield 'refused_codec', request, {'status': 'refused', 'stage': 'codec'}
    request, expected = _success(single, 'pq', 0, True)
    yield 'healthy_after_refusal', request, expected
