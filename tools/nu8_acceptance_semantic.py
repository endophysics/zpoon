#!/usr/bin/env python3
"""Run isolated history and shared-budget semantic probes; never edit production."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
OWNER = LEAN / 'Zcash/Upgrades/HistoricalShieldedLimits.lean'
HISTORY = ROOT / 'tests/nu8-acceptance/SemanticHistory.lean'
COST = ROOT / 'tests/nu8-acceptance/SemanticCost.lean'
REPLAY = ROOT / 'tests/nu8-acceptance/SemanticReplay.lean'
OLD = 'counts.saplingOutputs + 2 * counts.joinSplits'
NEW = '0 + 2 * counts.joinSplits'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, env=None):
    print('+', ' '.join(map(str, args)), flush=True)
    subprocess.run(args, cwd=LEAN, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', type=Path, required=True, help='new, empty external directory')
    parser.add_argument('--replay', type=Path, nargs=9,
                        metavar=('PROFILE', 'INIT', 'ADVANCE', 'SHA', 'BLAKE', 'NATIVE', 'H600', 'V5_FIXTURE', 'H601'),
                        help='run H599/H600 stage probes with these absolute paths')
    args = parser.parse_args()
    work = args.work.resolve()
    if work == ROOT or ROOT in work.parents:
        parser.error('work directory must be outside the checkout')
    work.mkdir(parents=True, exist_ok=False)
    source = OWNER.read_text()
    if source.count(OLD) != 1:
        raise RuntimeError('semantic mutation anchor changed; refusing to guess')
    baseline_dir = work / 'baseline'
    mutant_dir = work / 'mutant'
    baseline_dir.mkdir()
    mutant_dir.mkdir()
    baseline = baseline_dir / 'SemanticMutant.lean'
    mutant = mutant_dir / 'SemanticMutant.lean'
    baseline.write_text(source)
    mutant.write_text(source.replace(OLD, NEW, 1))
    for path in (Path(__file__).resolve(), OWNER, HISTORY, COST, baseline, mutant,
                 LEAN / 'Zcash/Experimental/NU8/Acceptance/History.lean',
                 LEAN / 'Zcash/Experimental/NU8/Acceptance/Ready.lean',
                 LEAN / 'Zcash/Experimental/NU8/Fees/BatchExec.lean'):
        print(f'sha256 {digest(path)} {path}', flush=True)
    print(f'isolated diff: {OLD!r} -> {NEW!r}', flush=True)
    run(['lake', 'env', 'lean', '--run', str(HISTORY)])
    lean_path = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=LEAN, text=True).strip()
    for mode, directory, file in (('baseline', baseline_dir, baseline), ('mutant', mutant_dir, mutant)):
        run(['lake', 'env', 'lean', '-R', str(directory), '-o', str(directory / 'SemanticMutant.olean'), str(file)])
        env = os.environ.copy()
        env['LEAN_PATH'] = str(directory) + os.pathsep + lean_path
        run(['lean', '--run', str(COST), mode], env)
    if args.replay:
        inputs = [p.resolve(strict=True) for p in args.replay]
        for path in (REPLAY, *inputs):
            print(f'sha256 {digest(path)} {path}', flush=True)
        run(['lake', 'env', 'lean', '--run', str(REPLAY), *map(str, inputs)])


if __name__ == '__main__':
    main()
