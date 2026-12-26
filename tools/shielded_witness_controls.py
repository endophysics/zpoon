"""Independent oracles for the facts emitted by Tests.ShieldedWitness."""
from collections import Counter
from functools import cache
from itertools import zip_longest
import json
from pathlib import Path
import shutil
import subprocess

from review_transport import require


# Small depths use a complete, explicitly padded bottom-up array. The Lean
# specification is top-down over subintervals; its output is checked too.
def small():
    sequence = (2, 7, 7, 5, 2, 11, 3)
    for depth in range(6):
        size = 1 << depth
        for count in range(size + 1):
            layers = [[sequence[i % len(sequence)] if i < count else 2 for i in range(size)]]
            for level in range(depth):
                row = layers[-1]
                layers.append([(31 * left + 251 * right + 1009 * (level + 1)) % 65521
                               for left, right in zip(row[::2], row[1::2], strict=True)])
            root, = layers[-1]
            for i in range(size + 1):
                # Out-of-capacity indices select the last interval in the
                # unguarded reference. They must never produce a witness.
                j = min(i, size - 1)
                siblings = [row[(j >> level) ^ 1] for level, row in enumerate(layers[:-1])]
                path = [i, layers[0][i], root, *siblings, root] if i < count else []
                yield [0, depth, count, i, count + 1, 0, count, root, root, *siblings, *path]


def actions(pool, h):
    if pool == 0:
        return [[0, h, 0, 0, h, 2], [0, h, 0, 1, 10 + h, 7], [0, h, 2, 0, 20 + h, 7]]
    return [[1, h, 0, 0, 10 + h, 7], [1, h, 2, 0, 30 + h, 2]]


def intervals():
    keys = [base + offset for base in (0, 10, 20, 30) for offset in range(1, 5)] + [41]
    for n in range(5):
        for mask in range(1 << n):
            for pool in (0, 1):
                events = [row for i in range(n) if mask & (1 << i) for row in actions(pool, i + 1)]
                for a in range(n + 2):
                    for b in range(n + 2):
                        by_key = {e[4]: e for e in events if a < e[1] <= b}
                        for key in keys:
                            result = [1] if a <= b <= n else [0]
                            if key in by_key and b <= n:
                                event = by_key[key]
                                result = [2, event[1] - 1, event[1], *event]
                            yield [1, n, mask, pool, a, b, key, *result]


@cache
def mix(level, left, right):
    """Test interpretation only, including 10 + 255 + 255 little-endian bits."""
    bits = level | left << 10 | right << 265
    value = 1
    for _ in range(520):
        value = (31 * value + (bits & 1)) % 65521
        bits >>= 1
    return value


def layers32(events):
    leaves = [row[5] for row in events]
    empty, layers = 2, []
    for level in range(32):
        if len(leaves) % 2:
            leaves.append(empty)
        layers.append(leaves)
        leaves = [mix(level, a, b) for a, b in zip(leaves[::2], leaves[1::2], strict=True)]
        empty = mix(level, empty, empty)
    return layers, leaves[0] if leaves else empty


def path32(events, layers, root, i):
    return [i, events[i][5], root, *(row[(i >> level) ^ 1] for level, row in enumerate(layers)), *events[i]]


def full():
    for pool in (0, 1):
        events = []
        for cut in range(8):
            if cut not in (0, 4):
                events.extend(actions(pool, cut))
            layers, root = layers32(events)
            for i in range(len(events) + 1):
                path = path32(events, layers, root, i) + [root] if i < len(events) else []
                yield [2, pool, cut, i, len(events), root, *path]


def controls():
    events = [e for h in (1, 2, 3) for e in actions(0, h)]
    layers, root = layers32(events)
    interior = path32(events, layers, root, 1)
    # Malformed second append, attempted partial commit, out-of-batch index,
    # quiet block, rechecks, and complete paths (sequential, batch and new).
    yield [3, 0, 0, 0, 4, 1, 1, 1, 0, *interior, *interior, *path32(events, layers, root, 8)]
    # Equation and source positives; sibling order, truncation, extension,
    # direction, level, reversed children, occurrence, pool, leaf and root.
    yield [4, 1, 1, *([0] * 14)]
    # Adjacent and empty-right positives, gap, overlap, both reversals,
    # missing cut, swapped pool/key, key in second or first half.
    yield [5, 1, 1, *([0] * 9)]
    # Same commitments, divergent raw records and nullifier sets. Only the
    # shared prefix can move, and selecting it loses later creations.
    yield [6, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 41, 2]
    # Padded and arbitrary-sibling paths satisfy the nonbinding equation.
    yield [7, 1, 1, 1, 1, 0, 0, 1, 0]
    # Live owner, owner swap, foreign originals, unretained cut, missing
    # checkpoint, stale repeat-tip handle, new live handle, successful detach.
    yield [8, 1, 0, 0, 0, 0, 0, 1, 1]
    counted = events[:6]
    layers, root = layers32(counted)
    yield [9, 1, 1, *path32(counted, layers, root, 5), root]
    # The repeated post-quiet root is not permission to select cut 2 from
    # cut 1. Equal cmx=7 at position 2 and in Ironwood is not this output.
    first = [0, 1, 0, 1, 11, 7]
    yield [10, 1, 0, 0, 1, 0, 0, *first, 100, 100, 1, 1, 0, 0, 11, 7]
    # Fresh, already in the first block, earlier in this same transaction.
    # A query starting after the first block wrongly misses the second case.
    for key in (40, 11, 39):
        yield [11, key, 2, 0, 3, 0, 0, 37, 8, 0, 3, 1, 0, 39, 8,
               int(key != 39), 1, 0, *(first if key == 11 else []), 100]


def expected():
    yield from small()
    yield from intervals()
    yield from full()
    yield from controls()


def measured(path):
    markers = {'track-3': 4, 'append-3': 3, 'lookup': 0, 'interval': 0, 'rebuild-6': 7, 'equation': 1}
    rows = iter(path.read_text(encoding='ascii').splitlines())
    line = next(rows, None)
    counts = {}
    for operation, per_level in markers.items():
        require(line == operation, f'missing operation marker: {operation}')
        calls = Counter()
        while (line := next(rows, None)) is not None and line.startswith('merge:'):
            calls[line] += 1
        require(calls == Counter({f'merge:{i}': per_level for i in range(32)}), f'merge trace: {operation}')
        counts[operation] = calls.total()
    require(line == 'done' and next(rows, None) is None, 'incomplete or trailing merge trace')
    return counts


def _verify(path, trace, expected_rows):
    counts = Counter()
    with path.open(encoding='ascii') as stream:
        for number, (line, want) in enumerate(zip_longest(stream, expected_rows), 1):
            require(line is not None and want is not None, f'bounded campaign length at {number}')
            got = json.loads(line)
            if not isinstance(got, list) or not all(type(x) is int for x in got) or got != want:
                raise ValueError(f'bounded observation {number}: expected {want!r}, got {got!r}')
            if want[0] == 0:
                counts['smallProbes'] += 1
                if want[3] == 0:
                    counts['shapes'] += 1
                    counts['appendSplits'] += want[4]
            elif want[0] == 1:
                counts[['invalid', 'absent', 'present'][want[7]]] += 1
            elif want[0] == 2:
                counts['depth32Paths' if want[3] < want[4] else 'depth32Boundaries'] += 1
            elif want[0] != 9:
                counts['faultFamilies'] += 1
    return {**counts, 'measuredCompressions': measured(trace)}


def verify(path, trace):
    return _verify(path, trace, expected())


def run(root: Path, directory: Path, *, lake: str | Path) -> dict:
    """Execute the bounded Lean suite and verify fresh stdout and stderr."""
    require(not any(directory.iterdir()), 'bounded witness evidence directory is not empty')
    selected = shutil.which(lake)
    require(selected is not None, f'Lake executable not found: {lake}')
    # Make a relative PATH entry safe across cwd changes without dereferencing
    # a toolchain wrapper symlink whose invocation name selects Lake.
    lake = str(Path(selected).absolute())
    lean = root / 'lean'
    subprocess.run([lake, 'build', '+Zcash.Chain.Historical.Witness.Proofs',
                    '+Tests.HistoricalGenesisFixtures'], cwd=lean, check=True)
    path, trace = directory / 'bounded.jsonl', directory / 'merges.log'
    with path.open('xb') as observations, trace.open('xb') as errors:
        # --run elaborates the driver (including its examples) and calls main.
        subprocess.run([lake, 'env', 'lean', '--run', 'Tests/ShieldedWitness.lean'],
                       cwd=lean, stdout=observations, stderr=errors, check=True)
    return verify(path, trace)


if __name__ == '__main__':
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('observations', type=Path)
    parser.add_argument('trace', type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.observations, args.trace), sort_keys=True))
