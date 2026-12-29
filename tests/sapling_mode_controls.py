"""Exercise the explicit comparison route on the first original V4 Output."""

from copy import deepcopy
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import delivery_combined as history


def controls(packet, output):
    runtime = history.load(packet / 'runtime.json')
    launch = history.load(packet / 'local/launch.json')
    actor, sha, blake, *_, init, tree, native = launch['argv']
    before = [actor, sha, blake]
    after = [init, tree, native]
    for conflict in (['--local-sapling'], ['--local-redjubjub'], ['--local-groth16'],
                     ['--concrete-sha-history', '--concrete-blake-history']):
        proc = subprocess.run(before + ['--local-sapling'] + conflict + after, cwd=launch['cwd'],
                              stdin=subprocess.DEVNULL, capture_output=True, timeout=30)
        history.equal([proc.returncode, proc.stdout == b'', proc.stderr.startswith(b'usage:')],
                      [2, True, True], 'did not reject contradictory options: ' + str(conflict))
    frames = history.inputs(packet)[:8]
    v4 = frames[-1]
    changed = deepcopy(v4)
    receipt, = (r for r in changed['finalize']['receipts'] if r['job']['kind'] == 6)
    receipt['saplingV4Authorization']['bindingKey'] = '00' * 32
    retry = deepcopy(v4)
    changed['request'].update(id='wrong-v4-key', job=9)
    retry['request'].update(job=10)
    history.run(output, before + ['--local-groth16'] + after,
                [*frames[:-1], history.without_batch(v4), changed, retry], Path(launch['cwd']),
                history.dependencies(packet, runtime))
    *prefix, missing, displaced, healthy = history.records(output / 'stdout.jsonl')
    history.equal([row['installed']['height'] for row in prefix], list(range(8)), 'checked V4 prefix')
    for failure in missing, displaced:
        history.equal([failure['status'], failure['installed']], ['refused', prefix[-1]['installed']],
                      'comparison refused without moving parent')
    history.equal(displaced['code'], 'sapling-batch-discrepancy', 'mismatched comparison')
    expected, = history.expected_authorization(v4, 8, history.load(Path(init)), (packet / 'profile.json').read_bytes())
    history.equal([healthy['status'], healthy['installed']['height'], healthy['redJubjub']],
                  ['ok', 8, [expected | {'nativeComparison': 'matched-combined-sapling-batch'}]],
                  'healthy V4 comparison after refusal')
    print('H8 comparison:', missing['code'], displaced['code'], healthy['installed']['tip'])


if __name__ == '__main__':
    controls(*(Path(p).resolve() for p in sys.argv[1:]))
