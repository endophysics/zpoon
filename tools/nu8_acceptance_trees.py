"""Complete the independent compression inventory, then consume actual ordered runtime traces.

Only collect() runs the pinned provider. No campaign reply is an expected node.
"""
from pathlib import Path

import nu8_acceptance_identity as identity
from nu8_acceptance_exact import exact
from nu8_reports import logical_file
import nu8_acceptance_projection as projection
import v7_state_tree_reference as trees

SUPPLEMENT = 'Proofs/TreeSupplement.json'
SEEDS = ('h601-ironwood', 'h602-ironwood', 'live-h602-ironwood', 'h603-sapling', 'h603-orchard',
         'h603-v7-sapling', 'h603-v7-orchard')


def _key(row):
    return row['primitive'], row['level'], row['left'], row['right']


def _seed(root):
    inputs, records = {}, {}
    for name in SEEDS:
        path = root / 'ShieldedFixtures' / (name + '.json')
        inputs[path.name] = identity.info(path)
        rows = identity.load(path)['compressionCalls']
        # Reject malformed and duplicate records within a witness. Between witnesses
        # the same primitive input must have exactly the same recorded answer.
        with trees.Trees(transcript=rows):
            for row in rows:
                exact(row, records.setdefault(_key(row), row), 'contradictory fixture primitive')
    return inputs, records


def _binding(root, inputs):
    build = identity.load(root / 'Proofs/Build.json')
    tools = Path(__file__).resolve().parent
    return {'format': 'nu8-compression-supplement-v1', 'producer': build['revision'],
            'build': identity.info(root / 'Proofs/Build.json'), 'provider': build['programs']['native'],
            'features': build['features']['native'], 'campaign': identity.info(root / 'Campaign/files.json'),
            'fixtures': inputs, 'collector': {name: identity.info(tools / name) for name in (
                'nu8_acceptance_trees.py', 'v7_state_tree_reference.py', 'sapling_tree_component.py',
                'sapling_tree_reference.py', 'historical_note_tree_reference.py')},
            'scope': 'Only missing Pedersen and Sinsemilla inputs. Recorded provider answers, not a proof of primitive truth.'}


def compression_inputs(paths, *, known=()):
    """Keep distinct primitive requests in first-use order, not the source reports."""
    missing = {}
    for path in paths:
        for attempt in logical_file(path)['attempts']:
            for family, kind in (('sapling', 'sapling'), ('action', 'sinsemilla')):
                for row in attempt[family]:
                    req = row['request']
                    key = kind, req['level'], req['left'], req['right']
                    if key not in known:
                        missing.setdefault(key, {'request': req})
    return missing


def collect(root, executable, *, additional=()):
    """After sealing the campaign, query only gaps, including unchanged and eager paths."""
    inputs, known = _seed(root)
    binding = _binding(root, inputs)
    exact(identity.info(executable), binding['provider'], 'foreign compression provider')
    paths = [root / 'Campaign' / name for name in sorted(identity.load(root / 'Campaign/files.json'))
             if name.endswith('.json') and not name.endswith('.request.json') and name != 'identity.json']
    missing = compression_inputs([*paths, *additional], known=known)
    with trees.Trees(executable) as native:
        answers = native.record_runtime_inputs(list(missing.values()))
    exact([_key(r) for r in answers], list(missing), 'supplement input association')
    exact(identity.info(executable), binding['provider'], 'compression provider changed')
    exact(_binding(root, _seed(root)[0]), binding, 'compression collection drift')
    identity.dump(root / SUPPLEMENT, {'binding': binding, 'answers': answers})
    print(f'TREE COLLECTION: {len(known)} unique fixture inputs; {len(answers)} fresh native queries')


def transcript(root):
    inputs, known = _seed(root)
    extra = identity.load(root / SUPPLEMENT)
    identity.require(type(extra) is dict and set(extra) == {'binding', 'answers'} and
                     type(extra['answers']) is list, 'supplement fields')
    exact(extra['binding'], _binding(root, inputs), 'supplement provider or input identity')
    result = list(known.values()) + extra['answers']
    # The interval oracle checks encoding and uniqueness across both inventories.
    with trees.Trees(transcript=result):
        return result


def check(attempt, before, effects, candidate, fingerprint, records):
    operations = []
    with trees.Trees(transcript=records) as oracle:
        for pool in trees.POOLS:
            parent = {'count': before[pool + 'LeafCount'], 'frontier': before[pool + 'Frontier'],
                      'root': projection._display(before[pool + 'Root'])}
            leaves = effects[pool]['leaves']
            operations.append((pool, parent, leaves, oracle.append(pool, parent, leaves)))
    context = dict(job=attempt['treeJob'], candidate=candidate, parent=before['tip'],
                   raw_sha256=fingerprint, transcript=records)
    trees.verify_runtime_trace(attempt['sapling'], operations[:1], **context)
    trees.verify_runtime_trace(attempt['action'], operations[1:], **context)
