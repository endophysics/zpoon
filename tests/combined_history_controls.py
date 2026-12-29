"""Read both genuine exchanges once, then challenge the semantic comparisons."""

from copy import deepcopy
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import delivery_combined as history


def refused(label, check, *args):
    try:
        check(*args)
    except ValueError as error:
        if label not in str(error):
            raise
        print('refused:', error)
    else:
        raise AssertionError('accepted substitution: ' + label)


def controls(packet):
    originals = history.inputs(packet)
    runtime = history.load(packet / 'runtime.json')
    paths = {name: history.PROVIDER_NAMES[name] for name in runtime['providers']}
    history.provider_readback(packet, originals[-1], runtime, paths)
    local, reference = (history.observations(packet, lane, originals, runtime, paths) for lane in ('local', 'reference'))
    before, after, row = local
    print(history.wire(history.compare(local, reference)).decode().strip())
    altered = deepcopy(after)
    coins = next(frame['entries'] for frame in altered['snapshot'][1:-1] if frame['component'] == 'utxos')
    coins[0]['originVersion'] += 1
    refused('full published state', history.compare, (before, altered, row), reference)
    frame = next(f for f in history.stream(originals, 'local') if f.get('request', {}).get('job') == 109)
    args = (frame, originals[-1], {'installed': row['before']}, 'local',
            history.load(packet / 'initialize.jsonl'), (packet / 'profile.json').read_bytes())
    displaced = deepcopy(row)
    displaced['redPallas'][0]['actionAuthorization']['actions'][0]['ordinal'] += 1
    refused('Action job/instance/signature', history.accepted_row, displaced, *args)
    moved = deepcopy(row)
    moved['localSapling'][0]['outputProofs'][0]['span'][0] += 1
    refused('original fields/signature/proof sites', history.accepted_row, moved, *args)
    # The unmodified original remains admissible after the controls.
    history.accepted_row(row, *args)


if __name__ == '__main__':
    controls(Path(sys.argv[1]).resolve())
