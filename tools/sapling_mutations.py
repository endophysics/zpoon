"""Run unchanged Sapling component tests against isolated, single-fault candidates."""
import argparse
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from historical_mutation import Edit, build_lean, isolated_lean, isolated_rust, run_bounded
from observations import identity, source_closure
from qualification import require, run_process
import sapling_boundary as boundary
from sapling_components import NATIVE_TESTS

LEAN = {
    'balance-sign': (Edit('Zcash/Validation/Historical/SaplingBalanceSpec.lean', 'def Witnesses.net ',
                          ':= totalNet w.spends w.outputs', ':= -totalNet w.spends w.outputs'),
                     'negative-net: expected -6, got 6'),
    'nonidentity': (Edit('Zcash/Pools/Sapling/Statement/Spec.lean', 'def GroupOps.nonSmall ',
                         'g.scale 8 p ≠ g.identity', 'p ≠ g.identity'), 'order-two: expected smallOrder, got accepted'),
    'association': (Edit('Zcash/Primitives/Blake2b256/Batch/Exec.lean', 'def checkLoop :',
                         'if reply.request = request then', 'if { reply.request with job := request.job } = request then'),
                    'plan-association: expected batch.requestMismatch, got unexpected'),
}
PROOF = Edit('crates/offline-native/src/historical/nu5_sapling_adapter.rs', 'pub(super) fn check_source(',
             'for spend in spends { match_action_bytes(&mut source, spend.zkproof(), "Sapling spend proof")?; }',
             'for (i, spend) in spends.iter().enumerate() { if i == 0 { match_action_bytes(&mut source, '
             'spend.zkproof(), "Sapling spend proof")?; } else { source = &source[192..]; } }')


def run(root, output, fault):
    output.mkdir(parents=True)
    commands = []
    report = {'id': fault, 'sourceSha256': source_closure(root), 'commands': commands}
    if fault == 'later-spend':
        test = next(iter(NATIVE_TESTS))
        command = [os.environ.get('ZPOON_CARGO', 'cargo'), 'test', '--offline', '--locked', '--release',
                   '--manifest-path', 'crates/offline-native/Cargo.toml', '--bin', 'historical-canopy-reference',
                   test, '--', '--exact']
        text, _, _ = run_process(root, output, 'positive', command, commands, timeout=1200)
        require(f'test {test} ... ok' in text and '1 passed; 0 failed; 0 ignored' in text, 'Rust positive absent')
        with TemporaryDirectory(dir=output) as temp:
            with isolated_rust(root, Path(temp), (PROOF,), report) as (candidate, target):
                shutil.copyfile(report['patch']['path'], output / 'mutation.diff')
                report['patch'] = identity(output / 'mutation.diff')
                text, _, code = run_process(candidate, output, 'mutant', command, commands, timeout=1800, check=False,
                                             env={**os.environ, 'CARGO_TARGET_DIR': str(target)})
                require(code != 0 and f'test {test} ... FAILED' in text and 'later repetition at ' in text and
                        '0 passed; 1 failed; 0 ignored' in text, 'not a later-Spend behavioral detection')
                report['distinction'] = 'later repetition at unchanged multiplicity'
    else:
        edit, expected = LEAN[fault]
        lake = os.environ.get('ZPOON_LAKE', 'lake')
        run_process(root / 'lean', output, 'build-positive', [lake, 'build', boundary.TARGET], commands, timeout=1200)
        executable = Path('.lake/build/bin') / boundary.TARGET
        counts, _, files = boundary.run(root, output, root / 'lean' / executable)
        report.update(positive=counts, positiveFiles=files)
        with isolated_lean(root, output, (edit,), report) as candidate:
            build_lean(candidate, output, boundary.TARGET, commands, seconds=1200, memory_mib=8192)
            report['executable'] = identity(candidate / executable, executable=True)
            text, _, code = run_bounded(candidate, output, 'mutant', [str(candidate / executable)], commands,
                                        seconds=60, memory_mib=2048, check=False)
            require(code != 0 and expected in text and 'plan-pure-staged' in text,
                    'not a behavioral detection at ' + expected)
            report['distinction'] = expected
    report['class'] = 'behavioral-component-detection'
    with (output / 'result.json').open('x') as out:
        json.dump(report, out, sort_keys=True, indent=2)
    print(fault, report['class'], report['distinction'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fault', choices=[*LEAN, 'later-spend'])
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    run(Path(__file__).resolve().parents[1], args.output.resolve(), args.fault)
