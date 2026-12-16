"""Exercise the digest reader against same-size replacements of a real capture."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import v7_digest_qualification as gate


def controls(original):
    probe, vendor = ROOT / gate.review.PROBE, ROOT / 'vendor/zebra'
    gate.verify(ROOT, original, probe, vendor)
    results = []
    with tempfile.TemporaryDirectory() as temp:
        output = Path(temp).resolve() / 'gate'
        shutil.copytree(original, output)
        receipt = gate.load(original / 'receipt.json')
        rows = [gate.loads(line) for line in (original / 'probe.stdout').read_bytes().splitlines()]
        positions = {row['id']: i for i, row in enumerate(rows)}

        def reject(label, name, changed, reason):
            target = output / name
            target.write_bytes(changed)
            # Repair artifact identities. A failure at the hash layer alone is
            # not evidence that the semantic reader detects the substitution.
            (output / 'receipt.json').write_bytes(gate.encoded(dict(receipt, artifacts=gate.artifacts(output))))
            try:
                gate.verify(ROOT, output, probe, vendor)
            except ValueError as exc:
                if reason not in str(exc):
                    raise AssertionError(f'{label}: wrong failure: {exc}') from exc
            else:
                raise AssertionError(f'{label}: substitution accepted')
            target.write_bytes((original / name).read_bytes())
            results.append(label)

        def substitute(label, source, replacement):
            affected = [row['id'] for row in rows if source(row)]
            assert affected
            changed = list(rows)
            for name in affected:
                changed[positions[name]] = dict(rows[positions[replacement]], id=name)
            reject(label, 'probe.stdout', b''.join(map(gate.encoded, changed)),
                   affected[0] + ': different digest observation')

        for name in ('mixed-pure', 'mixed-all', 'mixed-concrete', 'duplicate-occurrence',
                     'site-0-pq-1', 'sapling-output-only', 'coinbase-shielded-signing', 'legacy-all'):
            substitute(name, lambda row: row['id'] == name,
                       'mixed-all' if name != 'mixed-all' else 'mixed-pure')
        for role in ('transparent', 'sapling', 'coinbase', 'orchard', 'ironwood'):
            substitute('entire-' + role, lambda row: any(t['role'] == role for t in row.get('trace', [])), 'empty-roots')
        for label in ('context', 'metadata', 'job', 'occurrence', 'order', 'digest', 'bool-index'):
            changed = list(rows)
            i = positions['mixed-all']
            item = changed[i] = deepcopy(rows[i])
            if label == 'context':
                item['signatures'][2]['context'] = item['signatures'][0]['context']
            elif label == 'metadata':
                item['sites'][0]['info'] = '0012'
            elif label == 'order':
                item['trace'][-2:] = item['trace'][-2:][::-1]
            elif label == 'digest':
                item['trace'][-1]['digest'] = item['trace'][-2]['digest']
            elif label == 'bool-index':
                item['sites'][0]['index'] = False
            else:
                item['trace'][-1][label] += 1
            reject(label, 'probe.stdout', b''.join(map(gate.encoded, changed)), 'mixed-all: different digest observation')
        raw = (original / 'requests.jsonl').read_bytes().splitlines(keepends=True)
        raw[positions['duplicate-occurrence']] = raw[positions['mixed-all']]
        reject('original-occurrence', 'requests.jsonl', b''.join(raw), 'original requests differ')
        reject('audit-edge', 'audit.stdout', gate.audit.expected().split(b'digest-audit: dependency')[0], 'incomplete declaration audit')
        reject('missing-signing-batch', 'probe.stdout',
               b''.join(gate.encoded(row) for row in rows if row['id'] != 'fault-zero-omit'),
               'incomplete digest response sequence')
        for name, replacement in (
                ('fault-roots-swap', 'fault-swap'), ('fault-roots-omit', 'fault-omit'),
                ('fault-roots-extra', 'fault-extra'), ('fault-roots-signing', 'fault-signing'),
                ('fault-one-swap', 'fault-swap'), ('fault-zero-omit', 'fault-omit'),
                ('fault-budget-only', 'fault-transport'), ('fault-unknown-effect', 'fault-transport'),
                ('bounds-and-budget', 'bounds-only'), ('bounds-only', 'budget-only'),
                ('budget-only', 'bounds-only'), ('provider-roots', 'empty-roots'),
                ('legacy-context-65535', 'pq-context-65535'), ('pq-context-65535', 'legacy-context-65535'),
                ('legacy-context-65536', 'legacy-context-missing'), ('pq-context-65536', 'pq-context-missing')):
            substitute(name, lambda row: row['id'] == name, replacement)
        # Keep every original request and case ID. Substitute the old
        # predictions or the failure of a different phase, not just a count.
        for name, replacement in (
                ('index-65535-transport', 'fault-transport'), ('legacy-context-65535-width', 'fault-width'),
                ('pq-context-65535-omit', 'fault-omit'), ('pq-context-65535-swap', 'fault-swap'),
                ('script-uppercase', 'script-lowercase'), ('script-whitespace', 'script-contiguous'),
                ('commitment-uppercase', 'commitment-lowercase'), ('script-empty', 'script-invalid'),
                ('pq-width-budget', 'budget-only'), ('pq-width-branch', 'wrong-branch'),
                ('pq-width-unsupported', 'unknown-effect'), ('wire-before-provider', 'fault-transport'),
                ('component-wire-branch', 'component-wire-coins'), ('component-wire-budget', 'component-wire-coins'),
                ('component-wire-unsupported', 'component-wire-coins'), ('int64-budget', 'spent-int64-overflow'),
                ('association-branch', 'wrong-occurrence'), ('roots-ignore-coins', 'wrong-pq-width')):
            substitute(name, lambda row: row['id'] == name, replacement)
        for name in ('index-65535-extra', 'pq-context-65535-signing', 'script-whitespace', 'pq-width-budget'):
            reject('omit-'+name, 'probe.stdout', b''.join(gate.encoded(row) for row in rows if row['id'] != name),
                   'incomplete digest response sequence')
        protocol = gate.load(original / 'protocol-errors.json')
        reject('omitted-protocol-error', 'protocol-errors.json', gate.encoded(protocol[1:]),
               'wrong input protocol failure')
        protocol[0]['exit'] = True
        reject('boolean-protocol-exit', 'protocol-errors.json', gate.encoded(protocol),
               'wrong input protocol failure')
        protocol[0]['exit'] = 1
        protocol[0]['stderr'] = protocol[1]['stderr']
        reject('unrelated-protocol-error', 'protocol-errors.json', gate.encoded(protocol),
               'wrong input protocol failure')
        for kind in ('legacy', 'pq'):
            name = kind + '-context-unassociated'
            substitute(name, lambda row: row['id'] == name, kind + '-context-65535')
        example = (original / 'example.stdout').read_bytes().splitlines(keepends=True)
        reject('missing-fallible-observation', 'example.stdout', b''.join(example[:-1]),
               'fallible provider observations differ')
        reject('replaced-fallible-observation', 'example.stdout', b''.join(example[:-1] + example[:1]),
               'fallible provider observations differ')
        metadata = 'mutations/metadata/results.json'
        mutant = gate.load(original / metadata)
        mutant[0]['signatures'][0]['index'] = False
        reject('boolean-mutant-index', metadata, gate.encoded(mutant), 'metadata: unrelated response field changed')
        log = 'mutations/coupled-domain/compile-results.json'
        records = gate.load(original / log)
        records[0]['code'] = False
        reject('boolean-compile-code', log, gate.encoded(records), 'compilation evidence mismatch')
        records[0]['code'] = 0
        data = gate.encoded(records)
        reject('duplicate-compile-code', log, data.replace(b'"code":0', b'"code":0,"code":0', 1),
               'duplicate JSON key')
        reject('nonfinite-compile-code', log, data.replace(b'"code":0', b'"code":1e9999', 1),
               'non-finite JSON number')
        for kind in ('legacy', 'pq'):
            folder = 'mutations/' + kind + '-context-bound/'
            reject(kind+'-widening', folder+'results.json', (original / (folder+'baseline.json')).read_bytes(),
                   'distinction mismatch')
        reject('coupled-baseline', 'mutations/coupled-domain/results.json',
               (original / 'mutations/coupled-domain/baseline.json').read_bytes(), 'distinction mismatch')
        reject('mutation-source', 'mutations/metadata/mutant.lean',
               (original / 'mutations/map-tags/mutant.lean').read_bytes(), 'mutant source mismatch')
        def reject_receipt(label, cases):
            (output / 'receipt.json').write_bytes(gate.encoded(dict(receipt, cases=cases)))
            try:
                gate.verify(ROOT, output, probe, vendor)
            except ValueError as exc:
                assert 'digest receipt differs' in str(exc), exc
            else:
                raise AssertionError(label + ': accepted')
            results.append(label)

        reject_receipt('receipt-order', receipt['cases'][::-1])
        cases = deepcopy(receipt['cases'])
        case = next(c for c in cases if c['id'] == 'fault-one-swap')
        assert case['challenge']['classification'] == 'unchanged'
        case['challenge']['classification'] = 'rejected'
        reject_receipt('identity-permutation-credit', cases)
        del case['challenge']
        reject_receipt('missing-challenge', cases)
        cases = deepcopy(receipt['cases'])
        case = next(c for c in cases if c['id'] == 'fault-zero-omit')
        assert case['challenge']['cardinality'] == 0
        case['challenge']['cardinality'] = False
        reject_receipt('boolean-batch-size', cases)
        for name, fault in (('index-65535-transport', 'fault-transport'),
                            ('legacy-context-65535-signing', 'fault-signing'),
                            ('pq-context-65535-extra', 'fault-extra')):
            cases = deepcopy(receipt['cases'])
            by_id = {c['id']: c for c in cases}
            component = by_id[name]
            assert component['challenge']['batch'] is None and component['challenge']['cardinality'] is None
            component['challenge']['classification'] = 'rejected'
            reject_receipt('false-credit-'+name, cases)
            component['challenge'] = by_id[fault]['challenge']
            reject_receipt('invented-batch-'+name, cases)
    return results


if __name__ == '__main__':
    print(json.dumps(controls(Path(sys.argv[1]).resolve(strict=True))))
