#!/usr/bin/env python3
"""Controls for the independent source-byte digest oracle; no candidate is run."""
import hashlib
import json
from copy import deepcopy
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import v7_digest_cases as cases
import v7_digest_reference as ref


def run():
    frozen = json.loads((ROOT / 'fixtures/v7-digests/controls.json').read_text())
    rows = cases.cases()
    packed = json.dumps(rows, sort_keys=True, separators=(',', ':')).encode()
    assert hashlib.sha256(packed).hexdigest() == frozen['canonical_case_json_sha256']
    protocol = cases.protocol_cases()
    packed = json.dumps(protocol, sort_keys=True, separators=(',', ':')).encode()
    assert hashlib.sha256(packed).hexdigest() == frozen['canonical_protocol_json_sha256']
    for request, diagnostic in protocol:
        try:
            ref.expectation(request)
        except ref.ProtocolError as exc:
            assert str(exc) == diagnostic, (request['id'], exc)
        else:
            raise AssertionError(request['id'] + ': protocol failure treated as a digest observation')
    requests = {q['id']: q for _, q in rows}
    assert len(requests) == len(rows)
    predictions = {name: ref.expectation(q) for name, q in requests.items()}
    results = {name: response for name, (response, _) in predictions.items()}
    for source in ('index-65535', 'legacy-context-65535', 'pq-context-65535'):
        assert predictions[source][1] is None
        for fault in ('transport', 'width', 'swap', 'omit', 'extra', 'signing'):
            name = source + '-' + fault
            assert requests[name] == dict(requests[source], route='staged', fault=fault, id=name)
            assert predictions[name] == (dict(results[source], id=name), {
                'fault': fault, 'batch': None, 'cardinality': None, 'classification': 'not-applied'})
    for name, source in [('index-overflow-fault', 'index-65536'), ('pq-missing-fault', 'pq-context-missing')]:
        assert predictions[name] == (dict(results[source], id=name), {
            'fault': requests[name]['fault'], 'batch': None, 'cardinality': None, 'classification': 'not-applied'})
    for label, source, count in [('roots', 'empty-roots', None), ('zero', 'coinbase-plain-all', 0),
                                 ('one', 'site-2-binding-binding', 1),
                                 ('', 'mixed-all', len(results['mixed-all']['signatures']))]:
        for fault in ('swap', 'omit', 'extra', 'signing'):
            name = 'fault-' + (label+'-' if label else '') + fault
            result, challenge = predictions[name]
            assert requests[name] == dict(requests[source], route='staged', fault=fault, id=name)
            assert challenge['batch'] == 'signatures' and challenge['cardinality'] == count
            if label in ('roots', 'zero') or (label == 'one' and fault == 'swap'):
                assert challenge['classification'] == ('unchanged' if label == 'one' else 'not-applied')
                assert result == dict(results[source], route='staged', id=name)
            else:
                assert challenge['classification'] == 'rejected'
                assert result['error'] == ('wrongCardinality' if fault in ('omit', 'extra') else 'requestMismatch')
    for source in ('budget-only', 'unknown-effect'):
        name = 'fault-' + source
        assert predictions[name][1]['classification'] == 'not-applied'
        assert results[name] == dict(results[source], id=name)
    for kind in ('legacy', 'pq'):
        prefix = kind+'-context-'
        first = results[kind+'-all']['signatures'][0]['context']
        assert results[prefix+'65535']['context'] == first[:-4] + 'ffff'
        assert results[prefix+'65536']['error'] == 'overflow'
        assert results[prefix+'missing']['error'] == 'site'
        assert results[prefix+'unassociated']['error'] == 'coins'
    for name in ('empty-roots', 'mixed-all', 'legacy-all', 'pq-all', 'outputs-only',
                 'sapling-spend-only', 'sapling-output-only', 'sapling-mixed',
                 'pool-3-disabled', 'pool-4-disabled', 'coinbase-raw-counts', 'delta-boundaries',
                 'coinbase-plain-all', 'coinbase-shielded-signing', 'mixed-distinct-pools',
                 'zero-branch-raw', 'spent-int64-boundaries', 'mixed-metadata-roots',
                 'mixed-metadata-select-supported'):
        assert results[name]['status'] == 'ok', (name, results[name])
    for key in ('txid', 'auth'):
        assert results['empty-roots'][key] == frozen['empty_roots'][key]
        assert results['mixed-all'][key] == frozen['mixed_all'][key]
    assert ref.H('ZTxPqSpentOutHsh', b'').hex() == frozen['empty_pq_spent_zip_literal']

    def trace(name, role):
        found = [x for x in results[name]['trace'] if x['role'] == role]
        assert len(found) == 1, (name, role, len(found))
        return found[0]
    def message(name, role):
        return bytes.fromhex(trace(name, role)['input'])
    def digest(name, role):
        return bytes.fromhex(trace(name, role)['digest'])
    for name in ('script-uppercase', 'script-whitespace', 'commitment-uppercase', 'script-odd',
                 'script-invalid', 'script-nontext', 'hash-short', 'hash-uppercase', 'commitment-long',
                 'commitment-space', 'commitment-null', 'index-negative', 'index-uint32-overflow',
                 'index-decimal', 'format-boolean', 'format-overflow', 'scheme-negative', 'scheme-decimal',
                 'value-boolean', 'value-decimal', 'value-string', 'occurrence-decimal', 'coins-null',
                 'coins-missing-list', 'coins-not-array', 'pq-width-budget', 'pq-width-branch',
                 'pq-width-unsupported', 'one-width-budget', 'demand-width-branch', 'hash-uppercase-branch',
                 'uint32-overflow-branch', 'component-wire-coins', 'wire-before-provider'):
        assert results[name] == {'id': name, 'status': 'error', 'error': 'coins'}, name
    assert predictions['wire-before-provider'][1]['classification'] == 'not-applied'
    for name, source in (
            ('valid-coins-unsupported', 'unknown-effect'), ('valid-coins-envelope', 'bounds-only'),
            ('association-unsupported', 'unknown-effect'), ('association-branch', 'wrong-branch'),
            ('int64-budget', 'budget-only'), ('int64-branch', 'wrong-branch'),
            ('uint32-max-branch', 'wrong-branch'), ('component-wire-branch', 'wrong-branch'),
            ('component-wire-budget', 'budget-only'), ('component-wire-unsupported', 'unknown-effect'),
            ('roots-ignore-coins', 'empty-roots'), ('roots-without-coins', 'empty-roots'),
            ('commitment-lowercase', 'changed-pq-commitment')):
        assert results[name] == dict(results[source], id=name), name
    for name, script in [('script-lowercase', b'\xab'), ('script-contiguous', b'\x51\x52'), ('script-empty', b'')]:
        sized = bytes([len(script)]) + script
        assert message(name, 'scripts') == sized + b'\x01\x51'
        context = bytes.fromhex(results[name]['signatures'][0]['context'])
        assert context[36+8:-6] == sized
        assert results[name]['txid'] == results['mixed-pure']['txid']
        assert results[name]['auth'] == results['mixed-pure']['auth']
        assert digest(name, 'scripts') != digest('mixed-pure', 'scripts')
    assert message('commitment-lowercase', 'pqSpent')[10:42] == b'\xab'*32
    assert bytes.fromhex(results['commitment-lowercase']['signatures'][2]['context'])[-38:-6] == b'\xab'*32

    # The empty transaction consists of four original header words and three
    # independently personalized, empty map messages. No map count is hashed.
    raw = bytes.fromhex(requests['empty-roots']['source'])
    assert message('empty-roots', 'header') == raw[:16]
    assert message('empty-roots', 'deltas') == b''
    assert message('empty-roots', 'effects') == b''
    assert message('empty-roots', 'auths') == b''
    assert message('empty-roots', 'txid') == b''.join(digest('empty-roots', x) for x in ('header','deltas','effects'))
    assert message('empty-roots', 'auth') == digest('empty-roots', 'auths')
    assert results['empty-roots']['auth'] != trace('empty-roots','auths')['digest']
    # Every trace entry is a real personalized BLAKE2b-256 hash of its message.
    for name in ('empty-roots', 'mixed-all', 'sapling-output-only', 'coinbase-raw-counts'):
        for row in results[name]['trace']:
            h = hashlib.blake2b(bytes.fromhex(row['input']), digest_size=32, person=bytes.fromhex(row['person'])).hexdigest()
            assert row['digest'] == h, (name, row['role'])
    assert message('legacy-all','pqEffects') == b'\0\0'
    assert message('legacy-all','pqAuth') == b''
    assert len(message('outputs-only','transparent')) == 128
    assert len(message('legacy-all','transparent')) == 132
    assert message('sapling-output-only','spends') == b''
    assert len(message('sapling-output-only','saplingAuth')) == 192+66
    assert len(message('sapling-spend-only','saplingAuth')) == 32+192+66+66
    assert message('coinbase-raw-counts','coinbase')[:12] == (42).to_bytes(4,'little')+b'\xff'*8
    assert len(message('mixed-all','orchard')) == 97
    assert len(message('mixed-all','ironwood')) == 97
    assert message('mixed-all','orchardAuth') == message('mixed-all','ironwoodAuth')
    assert message('mixed-distinct-pools','orchardAuth') != message('mixed-distinct-pools','ironwoodAuth')
    assert results['coinbase-plain-all']['sites'] == []
    assert results['coinbase-plain-all']['signatures'] == []
    assert [(s['type'],s['kind'],s['index']) for s in results['coinbase-shielded-signing']['sites']] == [
        (2,'binding',None),(3,'action',0),(3,'binding',None)]
    assert trace('mixed-all','orchard')['person'] != trace('mixed-all','ironwood')['person']
    assert trace('mixed-all','orchardAuth')['digest'] != trace('mixed-all','ironwoodAuth')['digest']
    # The proof length prefix is absent, even though its bytes are present in
    # the original auth payload. A 2-action aggregate proof is 7264 bytes.
    assert len(message('mixed-all','orchardAuth')) == 32+7264+3*66
    assert message('delta-boundaries','deltas') == (b'\x05\0'+(-(1<<63)).to_bytes(8,'little',signed=True)+
        b'\x06\0'+((1<<63)-1).to_bytes(8,'little',signed=True)+b'\xfd\xfd\0\x07'+(-1).to_bytes(8,'little',signed=True)+
        b'\xfd\xfe\0\x01'+(17).to_bytes(8,'little',signed=True))
    assert results['mixed-all']['txid'] == results['same-total-changed-values']['txid']
    assert results['mixed-all']['auth'] == results['same-total-changed-values']['auth']
    assert trace('mixed-all','amounts')['digest'] != trace('same-total-changed-values','amounts')['digest']
    assert trace('mixed-all','scripts')['digest'] != trace('changed-script','scripts')['digest']
    assert trace('mixed-all','pqSpent')['digest'] != trace('changed-pq-commitment','pqSpent')['digest']
    assert results['mixed-all']['signatures'][-1]['digest'] != results['changed-pq-commitment']['signatures'][-1]['digest']
    for name in ('changed-sapling-anchor', 'changed-orchard-proof'):
        assert results[name]['txid'] == results['mixed-all']['txid']
        assert results[name]['auth'] != results['mixed-all']['auth']
        assert results[name]['signatures'] == results['mixed-all']['signatures']
    assert results['changed-locktime']['txid'] != results['mixed-all']['txid']
    assert results['changed-locktime']['auth'] == results['mixed-all']['auth']
    assert message('long-legacy-script','scripts').startswith(b'\xfd\xfd\0'+b'\x51'*253)
    duplicate = results['duplicate-actions']['signatures']
    assert [s['index'] for s in duplicate] == [0,1,None]
    assert duplicate[0]['context'] == '0000' and duplicate[1]['context'] == '0100'
    assert duplicate[0]['digest'] != duplicate[1]['digest']
    for sig in results['mixed-all']['signatures']:
        row = next(x for x in results['mixed-all']['trace'] if x['role']=='signature' and x['digest']==sig['digest'])
        data = bytes.fromhex(row['input'])
        assert len(data) == (181+1+len(bytes.fromhex(requests['mixed-all']['coins']['legacy'][sig['index']]['script'])) if sig['kind']=='legacy'
                             else 231 if sig['kind']=='pq' else 133 if sig['index'] is not None else 131)
        assert data[0] == 0 and data[129:131] == bytes([sig['type'],sig['variant']])
        assert data.endswith(bytes.fromhex(sig['context']))
    assert results['site-0-pq-1']['signatures'][0]['context'].endswith('0100')
    assert results['site-2-binding-binding']['signatures'][0]['context'] == ''
    assert results['index-65535']['encoding'] == 'ffff'
    for name, error in [('index-65536','overflow'),('wrong-branch','branch'),('wrong-version','envelope'),
                        ('trailing-bytes','envelope'),('unknown-effect','unsupported'),('reordered-coins','coins'),
                        ('wrong-occurrence','coins'),('missing-site','site'),('unknown-metadata-sign','metadata'),
                        ('bad-zero-metadata','payload'),('demand-bad','suffix'),('demand-nonlegacy','site'),
                        ('wrong-kind-outpoint','coins'),('wrong-pq-width','coins'),('hash-budget-refused','budget'),
                        ('fault-omit','wrongCardinality'),('fault-width','digestWidth'),
                        ('fault-swap','requestMismatch'),('fault-transport','transport'),
                        ('bounds-and-budget','budget'),('bounds-only','envelope'),('budget-only','budget'),
                        ('zero-branch-contextual','branch'),('missing-metadata','payload'),
                        ('missing-coin','coins'),('spent-int64-underflow','coins'),
                        ('spent-int64-overflow','coins'),('site-wrong-type','site'),
                        ('site-wrong-variant','site'),('site-wrong-kind','site'),
                        ('unknown-auth-algorithm','unsupported'),('mixed-metadata-all','metadata'),
                        ('missing-transparent-auth','payload'),('invalid-orchard-flags','payload')]:
        assert results[name]['error'] == error, (name, results[name])
    assert results['unknown-auth-algorithm']['key'] == {'type':1,'variant':0}
    assert results['zero-branch-raw']['branch'] == 0
    assert results['zero-branch-raw']['contextual'] is False
    assert message('spent-int64-boundaries','amounts') == (-(1<<63)).to_bytes(8,'little',signed=True)+((1<<63)-1).to_bytes(8,'little',signed=True)
    # Metadata in an authorization is committed even when unsupported for signing.
    assert results['unknown-metadata-roots']['status'] == 'ok'
    assert results['mixed-metadata-select-supported']['signatures'][0]['index'] == 1
    assert [s['info'] for s in results['mixed-metadata-roots']['sites']] == ['0112', '00']
    assert results['demand-good']['signatures'] == results['demand-empty']['signatures']
    assert results['bounded-slice']['reconstructed'] == requests['empty-roots']['source']
    assert results['bounded-slice']['txid'] == results['empty-roots']['txid']
    assert results['duplicate-occurrence']['txid'] == results['mixed-all']['txid']
    print('v7 digest independent controls: %d cases passed' % len(rows))


if __name__ == '__main__':
    run()
