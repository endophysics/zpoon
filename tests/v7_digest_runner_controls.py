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
        rows = [json.loads(line) for line in (original / 'probe.stdout').read_bytes().splitlines()]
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
        reject('coupled-baseline', 'mutations/coupled-domain/results.json',
               (original / 'mutations/coupled-domain/baseline.json').read_bytes(), 'reference challenge mismatch')
        reject('mutation-source', 'mutations/metadata/mutant.lean',
               (original / 'mutations/map-tags/mutant.lean').read_bytes(), 'mutant source mismatch')
        (output / 'receipt.json').write_bytes(gate.encoded(dict(receipt, cases=receipt['cases'][::-1])))
        try:
            gate.verify(ROOT, output, probe, vendor)
        except ValueError as exc:
            assert 'digest receipt differs' in str(exc), exc
        else:
            raise AssertionError('reordered receipt accepted')
        results.append('receipt-order')
    return results


if __name__ == '__main__':
    print(json.dumps(controls(Path(sys.argv[1]).resolve(strict=True))))
