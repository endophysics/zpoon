"""Challenge both live and retained mutation-evidence comparisons."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import v7_digest_json as strict
import v7_digest_mutations as mutations


def controls(gate):
    original = gate / 'mutations'
    mutations.verify(ROOT, original)
    accepted = ['unchanged-capture']
    for value in (b'{"a":1,"a":2}', b'NaN', b'Infinity', b'-Infinity', b'1e9999'):
        try:
            strict.loads(value)
        except ValueError:
            pass
        else:
            raise AssertionError('malformed JSON accepted: ' + repr(value))
    accepted.append('strict-json')
    for a, b in ((False, 0), (True, 1), (0, 0.0), (1, 1.0)):
        assert not strict.equal({'x': [a]}, {'x': [b]})
    accepted.append('strict-scalars')

    with tempfile.TemporaryDirectory() as temp:
        copy = Path(temp).resolve() / 'mutations'
        shutil.copytree(original, copy)

        def reject(label, name, filename, change, reason):
            target = copy / name / filename
            raw = target.read_bytes()
            obj = strict.loads(raw)
            change(obj)
            target.write_bytes(strict.encoded(obj))
            try:
                mutations.verify(ROOT, copy)
            except ValueError as exc:
                if reason not in str(exc):
                    raise AssertionError(f'{label}: wrong rejection: {exc}') from exc
            else:
                raise AssertionError(label + ': accepted')
            finally:
                target.write_bytes(raw)
            accepted.append(label)

        def replace_numeric(obj, path, value):
            for key in path[:-1]:
                obj = obj[key]
            assert type(obj[path[-1]]) is int and obj[path[-1]] == value
            obj[path[-1]] = bool(value)

        def false_index(rows):
            replace_numeric(rows, [0, 'signatures', 0, 'index'], 0)

        def float_version(row):
            row['version'] = float(row['version'])

        reject('live-pristine-omission', 'metadata', 'module-artifacts/inventory.json',
               lambda x: x['live']['pristine'].popitem(), 'retained module role inventory mismatch')
        reject('live-terminal-substitution', 'source-only-domain', 'module-artifacts/inventory.json',
               lambda x: x['live'].__setitem__('sourceOnly', mutations.Closure.name(mutations.PROBE)),
               'retained module role inventory mismatch')
        reject('witness-false-index', 'metadata', 'results.json', false_index, 'unrelated response field changed')
        for name in ('metadata', 'coupled-domain'):
            baseline = strict.load(original / name / 'baseline.json')
            results = strict.load(original / name / 'results.json')
            requests = strict.load(original / name / 'requests.json')
            mutation_name = 'ironwood-domain' if name == 'coupled-domain' else name
            mutations._validate_observations(mutation_name, requests, baseline, results)
            def reject_live(label, change, reason):
                changed = deepcopy(results)
                change(changed)
                try:
                    mutations._validate_observations(mutation_name, requests, baseline, changed)
                except ValueError as exc:
                    assert reason in str(exc), exc
                else:
                    raise AssertionError(name + ': live ' + label + ' substitution accepted')
                accepted.append(name + '-live-' + label)

            if name == 'metadata':
                reject_live('false-index', false_index, 'unrelated response field changed')
            for label, change, reason in (
                    ('association', lambda x: float_version(x[0]['trace'][0]), 'trace association changed'),
                    ('positive-float', lambda x: float_version(x[1]['trace'][0]), 'distinction mismatch')):
                reject_live(label, change, reason)
                reject(name + '-retained-' + label, name, 'results.json', change, reason)
            reject(name + '-code-false', name, 'compile-results.json',
                   lambda x: x[0].__setitem__('code', False), 'compilation evidence mismatch')
            reject(name + '-code-float', name, 'compile-results.json',
                   lambda x: x[0].__setitem__('code', 0.0), 'compilation evidence mismatch')
            reject(name + '-command-float', name, 'commands.json',
                   lambda x: x.__setitem__('seed', float(x['seed'])), 'command')
        reject('source-only-true-exit', 'source-only-domain', 'compile-results.json',
               lambda x: x[-1].__setitem__('code', True), 'compilation evidence mismatch')
        reject('request-boolean', 'metadata', 'requests.json',
               lambda x: replace_numeric(x, [0, 'start'], 0), 'witness mismatch')
        reject('baseline-boolean', 'metadata', 'baseline.json',
               lambda x: replace_numeric(x, [0, 'signatures', 0, 'index'], 0), 'witness mismatch')
        reject('witness-true-index', 'local-index', 'results.json',
               lambda x: replace_numeric(x, [0, 'signatures', 0, 'index'], 1), 'unrelated response field changed')
        reject('receipt-occurrence-float', 'metadata', 'results.json',
               lambda x: x[0]['trace'][0].__setitem__('occurrence', float(x[0]['trace'][0]['occurrence'])), 'trace association changed')
        reject('receipt-signing-float', 'metadata', 'results.json',
               lambda x: next(t for t in x[0]['trace'] if t['signingRequest'] is not None).__setitem__(
                   'signingRequest', float(next(t['signingRequest'] for t in x[0]['trace'] if t['signingRequest'] is not None))),
               'trace association changed')
        reject('coupled-request-float', 'coupled-domain', 'requests.json',
               lambda x: x[0].__setitem__('occurrence', float(x[0]['occurrence'])), 'reference challenge mismatch')
        reject('coupled-baseline-float', 'coupled-domain', 'baseline.json',
               lambda x: x[0].__setitem__('occurrence', float(x[0]['occurrence'])), 'reference challenge mismatch')
    return accepted


if __name__ == '__main__':
    print(json.dumps(controls(Path(sys.argv[1]).resolve(strict=True))))
