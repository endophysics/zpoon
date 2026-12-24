#!/usr/bin/env python3
"""Collect fresh compression answers separately from trusted, offline review."""
import argparse
import os
import subprocess
import sys
from pathlib import Path

from nu8_acceptance_identity import dump
from nu8_selection_capsule import file_info, load, require
import nu8_selection_reader as reader
import nu8_selection_reference as reference
from nu8_selection_scenarios import ROOTS
from v7_state_tree_reference import Trees


def collect(root, name, native):
    folder = root / 'sessions' / name
    identity = reader.read(root / 'producer.json')
    provider = identity['programs']['native']
    binary = {k: provider[k] for k in ('sha256', 'bytes')}
    require(file_info(native) == binary, 'changed native tree provider')
    stream = folder / 'replies.jsonl'
    stamp = file_info(stream)
    expected = reader.read(folder / 'receipt.json')['rows']
    inputs = {}
    with stream.open('rb') as f:
        for _, line in zip(expected, f, strict=True):
            for attempt in load(line)['attempts']:
                for family in ('sapling', 'action'):
                    for row in attempt.get(family, []):
                        req = row['request']
                        key = (family, req['level'], req['left'], req['right'])
                        inputs.setdefault(key, {'request': req})
    with Trees(native) as oracle:
        answers = oracle.record_runtime_inputs(list(inputs.values()))
    require(file_info(native) == binary and file_info(stream) == stamp and len(answers) == len(inputs),
            'changed collection or coverage')
    dump(folder / 'trees.json', {'session': name, 'provider': provider, 'stream': stamp, 'observations': answers})
    print(name, len(answers), 'distinct compression inputs', flush=True)


def controls(root):
    # The receipt is required by seal, including the focused anchor,
    # capacity and strict tree-retirement tests, not just a suite total.
    suites = ['test_nu8_selection_capsule', 'test_nu8_selection_reference', 'test_nu8_selection_tree',
              'test_nu8_selection_lifecycle']
    suites.extend('catalog_requirements.CatalogRequirements.test_nu8_' + suffix for suffix in (
        'selection_specification_requires_its_opt_in_facade', 'selection_cannot_claim_a_modeled_upgrade',
        'economic_specification_uses_only_the_opt_in_root'))
    with (root / 'logs/controls.log').open('wb') as log:
        subprocess.run([sys.executable, '-B', '-m', 'unittest', '-v', *suites], cwd=reader.ROOT,
                       env=dict(os.environ, PYTHONPATH=os.pathsep.join(('tests', 'tools'))),
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    reader.lifecycle_controls((root / 'logs/controls.log').read_text())


def seal(root):
    source = reader.ROOT
    from lean_artifacts import require_standalone
    require_standalone(source / 'lean')
    modules = reader.read(root / 'producer.json')['sources']['lean']
    companions = {m: {role: file_info(source / 'lean/.lake/build/lib/lean' / p)['sha256'] for role, p in
                    reader.audit.module_files(Path(m.replace('.', '/') + '.olean')).items()} for m in modules}
    reader.producer.put(root / 'worker-companions.json', reader.cases.wire(companions))
    reader.producer.put(root / 'reference.json', reader.cases.wire(reference.run()))
    reader.producer.put(root / 'shared/reconciliation.json', reader.cases.wire(
        reader.reconcile(root, reader.read(root / 'producer.json'))))
    files = reader.inventory(root)
    reader.required(files)
    report = reader.evaluate(root, source)
    require(files == reader.inventory(root), 'review input drift')
    dump(root / 'review.json', {'format': reader.FORMAT, 'files': files, 'sources': reader.pins(source), 'review': report})
    print('Bound', len(files), 'files to', report['work'], report['stateEquality'])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--evidence', type=Path, required=True)
    sub = p.add_subparsers(dest='command', required=True)
    trees = sub.add_parser('trees')
    trees.add_argument('--native', type=Path, required=True)
    trees.add_argument('sessions', choices=list(ROOTS), nargs='+')
    sub.add_parser('controls')
    sub.add_parser('seal')
    args = p.parse_args()
    root = args.evidence.resolve(strict=True)
    if args.command == 'controls':
        controls(root)
    elif args.command == 'trees':
        for name in args.sessions:
            collect(root, name, args.native.resolve(strict=True))
    else:
        seal(root)


if __name__ == '__main__':
    main()
