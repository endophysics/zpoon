#!/usr/bin/env python3
"""Compare parameter-only zero-fee worker projections against integer arithmetic."""
import argparse
import json
from pathlib import Path
import subprocess

from nu8_deployment_capabilities import encoded, sha
from nu8_deployment_reference import rewards


def cases(directory):
    for label, delta, offset in [('before', -1, 1), ('at', 0, 0), ('after', 2, -1)]:
        path = directory / ('funding-' + label + '.json')
        raw = path.read_bytes()
        co = json.loads(raw)['consensus']
        a, subsidy = co['activations']['nu8'], co['subsidy']
        if co['nu7']['nsmReissuanceHeight'] != a + offset or any(
                max(s['endHeight'] for s in subsidy['fundingStreams'] if s['id'] == i) != a + delta for i in (2, 3)):
            raise ValueError('unexpected funding/reissuance endpoint ' + label)
        heights = [a, a + 1, a + 2]
        if label == 'after':
            # First one-zat and first zero-zat scheduled subsidies, independent
            # of the reserve. Avoid selecting a boundary from the worker.
            for target in (1, 0):
                lo, hi = a, 499_999_999
                while lo < hi:
                    mid = (lo + hi) // 2
                    if rewards(co, mid, 0)['scheduled'] <= target:
                        hi = mid
                    else:
                        lo = mid + 1
                if rewards(co, lo, 0)['scheduled'] != target or rewards(co, lo - 1, 0)['scheduled'] <= target:
                    raise ValueError('missing halving boundary')
                heights.extend([lo - 1, lo])
        for h in heights:
            for reserve in (0, 20001):
                model = rewards(co, h, reserve)
                deposits = dict(model['deposits'])
                expected = {k: model[k] for k in ('scheduled', 'additional', 'subsidy', 'reserve')}
                expected.update(status='parameters', profile=sha(raw), deferred=deposits.get(0, 0), fdldf=deposits.get(1, 0))
                yield path, h, reserve, expected


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=['run', 'verify'])
    p.add_argument('--profiles', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--worker', type=Path)
    a = p.parse_args()
    if a.mode == 'run':
        if not a.worker:
            p.error('run needs --worker')
        records = []
        worker = sha(a.worker.read_bytes())
        for profile, h, reserve, expected in cases(a.profiles):
            result = subprocess.run([a.worker, '--economics', profile, str(h), str(reserve)],
                                    check=True, capture_output=True)
            if json.loads(result.stdout) != expected or result.stderr:
                raise ValueError((profile.name, h, reserve, expected, result.stdout, result.stderr))
            records.append([profile.name, h, reserve, result.stdout.decode()])
        if worker != sha(a.worker.read_bytes()):
            raise ValueError('worker changed')
        with a.output.open('xb') as f:
            f.write(encoded({'workerSha256': worker, 'records': records}))
    rows = json.loads(a.output.read_bytes())['records']
    for row, (profile, h, reserve, expected) in zip(rows, cases(a.profiles), strict=True):
        if row[:3] != [profile.name, h, reserve] or encoded(json.loads(row[3])) != encoded(expected):
            raise ValueError((profile.name, h, reserve))
    print(len(rows), 'parameter projections; not accepted-history evidence')


if __name__ == '__main__':
    main()
