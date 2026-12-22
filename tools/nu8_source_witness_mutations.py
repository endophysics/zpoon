#!/usr/bin/env python3
"""Challenge the inhabited Facts predicate without changing constructor arity."""
import argparse
import json
from pathlib import Path
import re

import nu8_deployment_mutations as isolation


CHANGED = isolation.PREFIX + 'SourceHistory'
ROOT = 'Tests.NU8Witness.Facts'
TARGET = '  case time => cases b <;> decide +kernel'


def cases():
    source = (isolation.ROOT / 'lean' / isolation.relative(CHANGED)).read_text()
    start = source.index('  time : raw.receivedAt < 2 ^ 64\n')
    end = source.index('\ndef Canonical ', start)
    original = source[start:end]
    if original.count('generation,h.time,') != 1:
        raise ValueError('missing or ambiguous projection of the original time bound')
    for name, condition, contradiction in (
            ('impossible', 'False', 'h.time.2'),
            ('generation-zero-only', 'g = 0', 'Nat.noConfusion h.time.2')):
        # The eliminator still consumes the original bound. Compile a separate
        # refutation at generation one before checking the frozen constructor.
        changed = original.replace('time : raw.receivedAt < 2 ^ 64\n',
                                   f'time : raw.receivedAt < 2 ^ 64 ∧ {condition}\n', 1)
        changed = changed.replace('generation,h.time,', 'generation,h.time.1,')
        changed += ('\nprivate theorem excludesSuccessor {m s raw i} : ¬ Facts m s 1 raw i :=\n'
                    f'  fun h => {contradiction}\n')
        yield (name, CHANGED, ROOT, original, changed, None, 'facts')


def verify(output, selected):
    summary = json.loads((output / 'summary.json').read_text())
    if summary['challengeSha256'] != isolation.digest(Path(__file__)):
        raise ValueError('source challenge identity changed')
    isolation.verify(output, selected)
    lines = (isolation.ROOT / 'lean' / isolation.relative(ROOT)).read_text().splitlines()
    site = lines.index(TARGET) + 1
    for name, *_ in selected:
        record = json.loads((output / name / 'result.json').read_text())
        steps = record['mutant']
        if ([s['module'] for s in steps] != record['affected'] or steps[-1]['module'] != ROOT
                or any(s['result']['returncode'] != 0 for s in steps[:-1])):
            raise ValueError('mutant did not reach the frozen source constructor: ' + name)
        result = steps[-1]['result']
        diagnostic = result['stdout'] + result['stderr']
        errors = re.findall(r'(?m)^.*?\.lean:(\d+):\d+: error[^\n]*', diagnostic)
        expected = 2 if name == 'impossible' else 1
        if (errors != [str(site)] * expected or diagnostic.count('is false') != expected or
                diagnostic.count('Tactic `decide` proved that the proposition') != expected or
                ('False' if name == 'impossible' else 'gen true = 0') not in diagnostic):
            raise ValueError('not the expected false source obligation: ' + name)
        print(name + ': refutation built; fixed witness rejected at the false time conjunct')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--verify', action='store_true', help='check retained diagnostics without executing Lean')
    args = parser.parse_args()
    output = args.output.resolve()
    if output.is_relative_to(isolation.ROOT):
        parser.error('evidence directory must be outside the checkout')
    selected = list(cases())
    if not args.verify:
        output.mkdir(parents=True, exist_ok=False)
        results = [isolation.case_run(case, output, 300) for case in selected]
        isolation.save(output / 'summary.json', {
            'cases': results, 'runnerSha256': isolation.digest(Path(isolation.__file__)),
            'challengeSha256': isolation.digest(Path(__file__)),
            'interpretation': 'Source proof challenges. Unchanged imported companions are borrowed, not rebuilt.'})
    verify(output, selected)


if __name__ == '__main__':
    main()
