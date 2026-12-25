"""Run the scoped branch qualification controls, with no fixture skips."""
import argparse
import os
from pathlib import Path
import sys
import unittest


FOCUSED = ('test_nu8_broader_conformance', 'test_nu8_generated_mixed',
           'test_nu8_generated_shielded', 'test_nu8_generated_forks', 'nu8_generated_deployments_tests')
LIFECYCLE = ('test_nu8_broader_reducer', 'test_nu8_broader_issue')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bundle-root', required=True, type=Path, help='extracted prior branch delivery')
    parser.add_argument('--challenge', required=True, type=Path, help='current-source shielded smoke capsule')
    args = parser.parse_args()
    root = args.bundle_root.resolve(strict=True)
    source = Path(__file__).resolve().parents[1]
    sys.path[:0] = [str(source/'tools'), str(source/'tests')]
    bindings = {'NU8_BRANCH_BUNDLE':root, 'NU8_BRANCH_CHALLENGE':args.challenge,
                'NU8_TRANSITION_INPUTS':root/'histories/worker', 'NU8_DEPLOYMENT_INPUTS':root/'histories/worker',
                'NU8_BRANCH_PRODUCTS':root/'core/products', 'NU8_MIXED_PRODUCTS':root/'core/products/mixed'}
    for key, path in bindings.items():
        os.environ[key] = str(path.resolve(strict=True))
    for modules in (FOCUSED, LIFECYCLE):
        suite = unittest.defaultTestLoader.loadTestsFromNames(modules)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.skipped or not result.testsRun:
            return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
