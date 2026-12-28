"""Source/statement separation cases and fresh-seal reader challenges.

Only the selected retained actor rows were executed by those actors. This
module does not run mutated blocks or attempt any real primitive collision.
"""

from copy import deepcopy
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from sapling_lifecycle_read import BASE, digest, equal, members, records, serial
from sapling_lifecycle_witness import Q, R, enc, fixture_key, nfp, point, require, scale, walk


def reject(operation, label):
    try:
        operation()
    except (ValueError, KeyError) as error:
        require(label in str(error), f'wrong diagnostic for {label}: {error}')
        return str(error)
    raise ValueError(f'not rejected: {label}')


def cases(result):
    witness, opening = result['witness'], result['opening']
    siblings, pos = witness['siblings'], witness['position']
    cm = point(bytes.fromhex(opening['cm']))
    anchor = int.from_bytes(bytes.fromhex(result['spends']['6']['anchor']), 'little')
    first, *rest = siblings
    # The Spend ordinal is zero on both branches; the creator's output index
    # is also unrelated to its global position. This is not a hash search.
    require(walk(cm[0], 0, siblings)[0] != anchor, 'Spend ordinal substituted as position')
    require(walk(cm[0], pos ^ 1, siblings)[0] != anchor, 'sibling orientation not checked')
    require(walk(cm[0], pos, siblings[::-1])[0] != anchor, 'leaf-to-root sibling order not checked')
    reject(lambda: walk(cm[0], pos, rest), 'path depth')
    reject(lambda: walk(cm[0], pos + 2**32, siblings), 'position width')
    reject(lambda: walk(cm[0], pos, siblings, representatives=[(cm[0] + 1) % Q] + [None] * 31),
           'incongruent node decomposition')
    equal([q['layer'] for q in witness['queries']], list(range(31, -1, -1)), 'statement layer order')
    equal([witness['queries'][0]['left'], witness['queries'][0]['right']], [first, cm[0]], 'first ordered query')
    gd, pkd = bytes.fromhex(opening['gd']), bytes.fromhex(opening['pkd'])
    first_rep, other_rep = 1, R + 1
    require(first_rep != other_rep and other_rep < 2**252 and first_rep % R == other_rep % R,
            'raw randomness representative mistaken for normalized opening')
    ak_internal, _, nk_internal, ivk_internal = fixture_key(b'\xea' * 32, internal=True)
    equal(enc(ak_internal).hex(), witness['ak'], 'ZIP 32 scope changed ak')
    require(enc(scale(point(gd), ivk_internal)) != pkd, 'internal scope admitted for external note')
    nk = point(bytes.fromhex(witness['nk']))
    original, nf = nfp(cm, pos, nk)
    require(nfp(cm, pos, nk_internal)[0] != original, 'same ak incorrectly determines the scoped nullifier key')
    require(nfp(cm, pos + 1, nk)[0] != original, 'repeat preimage erased the position')

    # Symbolic ledger model, seeded by actual source occurrences, NOT a replay
    # of duplicate candidates. Within one connected history each successful
    # step extends the current inventory, rather than the chosen cut's set.
    cut = frozenset(result['spends']['6']['freshAgainst'])
    target = nf.hex()

    def insert(current, candidates):
        staged = set(current)
        for occurrence, nullifier in candidates:
            if nullifier in staged:
                return current, occurrence
            staged.add(nullifier)
        return frozenset(staged), None

    v5 = ('v5:429:2:0', target)
    v6 = ('v6:429:1:0', target)
    accepted, refused = insert(cut, [v5])
    equal(refused, None, 'fixture positive in symbolic parent')
    require(insert(accepted, [v6]) == (accepted, v6[0]), 'cross-block repeat with an old anchor')
    require(insert(cut, [v5, v6]) == (cut, v6[0]), 'same-block repeat must roll back staged state')
    require(insert(cut, [v6]) == (accepted, None), 'healthy alternative branch from common parent')
    require(target not in cut and target in accepted, 'old-anchor/current-inventory distinction')

    # Equal payloads are deliberate duplicate records (not a collision);
    # matching the first digest, or selecting the padded slot, is unsound.
    cmu = result['creator']['cmu']
    stream = [('v4:8:0:0', cmu), ('v6:425:1:1', cmu)]
    require(stream[1][0] != next(site for site, value in stream if value == cmu), 'missing position countermodel')
    require(2 >= len(stream), 'padding not allocated')
    repeated_root = result['spends']['6']['anchor']
    abandoned = ('branch-A', 429, repeated_root)
    published = ('branch-B', 429, repeated_root)
    require(abandoned != published and abandoned[1:] == published[1:], 'root/height substitution countermodel')
    return {
        'executedFixtureEquations': ['depth', 'sibling-order', 'position-width', 'position-versus-index',
                                     'layer-and-ordered-query', 'incongruent-decomposition', 'foreign-key-scope',
                                     'normalized-randomness', 'position-mixed-preimage'],
        'connectedInventoryModel': ['older-cut-cross-block-duplicate', 'same-block-duplicate',
                                    'refusal-preserves-current-state', 'healthy-sibling-branch'],
        'symbolicOccurrenceModel': ['equal-cmu-distinct-positions', 'unallocated-padding', 'foreign-history-at-equal-root'],
        'compiledOnly': ['noncanonical-permitted', 'located-toy-compression-collision', 'padding-without-creator',
                         'zero-value-path-waiver', 'extraction-ambiguity', 'opening-mismatch', 'note-does-not-determine-nk'],
    }


def rehash(root, base=BASE):
    manifest = serial(dict(schema='sapling-lifecycle-cases/1', base=base, files=members(root)))
    root.joinpath('manifest.json').write_bytes(manifest)
    return digest(manifest)


def challenge(root, verify_reader, *, positive=None):
    output = {}
    with TemporaryDirectory() as work:
        tmp = Path(work) / 'relocated'
        shutil.copytree(root, tmp)

        def run(label, name, rewrite, expected, *, stale=False):
            target = tmp / name
            original = target.read_bytes()
            try:
                rewrite(target)
                pin = rehash(tmp, base='0' * 40 if stale else BASE)
                output[label] = reject(lambda: verify_reader(tmp, pin), expected)
            finally:
                target.write_bytes(original)

        run('stale-base', 'original/profile.json', lambda _: None, 'stale qualification base', stale=True)
        run('stale-source-contract', 'basis/requirements/current-contract.json',
            lambda p: p.write_bytes(p.read_bytes() + b'\n'), 'stale source contract')
        run('missing-role', 'original/v5.stderr.raw', Path.unlink, 'v5.stderr.raw')
        run('missing-case', 'original/v5.stdout.jsonl', lambda p: p.write_bytes(b'\n'.join(p.read_bytes().splitlines()[:-1]) + b'\n'),
            'required original case order')

        def substitute(path):
            rows = records(path)
            rows[-1] = deepcopy(rows[-2])
            rows[-1]['request']['id'] = 'v6-continue'
            path.write_bytes(b''.join(map(serial, rows)))

        run('equal-count-substituted', 'original/v6.stdout.jsonl', substitute, 'actor request association')

        def mutate_row(path, field, value, *, row=-1):
            rows = records(path)
            target = rows[row]
            *parents, field = field
            for key in parents:
                target = target[key]
            require(target[field] != value, 'unchanged challenge input')
            target[field] = value
            path.write_bytes(b''.join(map(serial, rows)))

        for version, other in ((6, 5), (5, 6)):
            lane = f'original/v{version}.stdout.jsonl'
            sibling = records(tmp / f'original/v{other}.stdout.jsonl')[-1]
            signature_rows = sibling['redJubjub']
            run(f'v{other}-redjubjub-rows-in-v{version}', lane,
                lambda p: mutate_row(p, ['redJubjub'], signature_rows), 'observed local RedJubjub rows')
            run(f'v{version}-foreign-signing-digest', lane,
                lambda p: mutate_row(p, ['redJubjub', 0, 'sighash'], signature_rows[0]['sighash']),
                'observed local RedJubjub rows')
            run(f'v{other}-installed-tip-in-v{version}', lane,
                lambda p: mutate_row(p, ['installed', 'tip'], sibling['installed']['tip']), 'installed branch identity')
            run(f'v{version}-sibling-tip-as-predecessor', lane,
                lambda p: mutate_row(p, ['before', 'tip'], sibling['installed']['tip']), 'owning predecessor identity')
            run(f'v{version}-successful-rows-on-refusal', lane,
                lambda p: mutate_row(p, ['redJubjub'], signature_rows, row=-2), 'observed local RedJubjub rows')
            run(f'v{version}-false-refusal-retention', lane,
                lambda p: mutate_row(p, ['retained'], False, row=-2), 'failed SpendAuth control outcome')
            for flag in ('completionEqual', 'stateEqual', 'headerEqual'):
                run(f'v{version}-false-{flag}', lane,
                    lambda p: mutate_row(p, ['pureFinish', flag], False), 'successful pure finish equality')
            run(f'v{version}-positive-finish-on-refusal', lane,
                lambda p: mutate_row(p, ['pureFinish'], sibling['pureFinish'], row=-2), 'refused pure finish')

            inputs = f'original/v{version}.stdin.jsonl'
            receipts = records(tmp / inputs)[-1]['finalize']['receipts']
            sapling_index, = (i for i, r in enumerate(receipts) if r['job']['kind'] == 6)
            sapling = ['finalize', 'receipts', sapling_index]
            run(f'v{version}-native-comparison-digest', inputs,
                lambda p: mutate_row(p, [*sapling, 'saplingAuthorization', 'sighash'], signature_rows[0]['sighash']),
                'Sapling authorization.sighash')
            run(f'v{version}-native-refusal-valid-bit', inputs,
                lambda p: mutate_row(p, [*sapling, 'ok'], True, row=-2), 'Sapling receipt.ok')

        def contradictory(path):
            rows = records(path)
            rows[-1]['installed']['saplingValueBalance'] += 1
            path.write_bytes(b''.join(map(serial, rows)))

        run('rehashed-contradictory-installation', 'original/v6.stdout.jsonl', contradictory, 'installed signed balance delta')

        def foreign_creator(path):
            value = records(path)[0]
            value['creator']['position'] -= 1
            path.write_bytes(serial(value))

        run('rehashed-creator-position', 'witness-readback.json', foreign_creator, 'supplied fixture witness readback')
        if positive is None:
            positive = verify_reader(root, digest(root.joinpath('manifest.json').read_bytes()))
        pin = rehash(tmp)
        equal(verify_reader(tmp, pin), positive, 'unchanged relocated positive')
        output['unchanged-relocated-positive'] = 'ok'
    return output
