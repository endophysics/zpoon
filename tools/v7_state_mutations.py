"""Isolated mutations of the experimental shielded-state source relation.

The proof witness is appended to the module whose predicate is changed, so it
cannot accidentally import a baseline copy of that predicate.  Runtime
experiments are kept separate from this source-level check.
"""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import tempfile

from mutation_module_closure import Closure
from v7_block_mutations import _compile, _process, _regular_evidence, _require, _responses, _save, _valid_logs
from v7_digest_json import equal, load
import v6_reference
import v7_block_reference as block_reference
import v7_state_reference as reference
import v7_state_tree_reference as tree_reference

SPEC = 'Zcash/Experimental/NU8/ShieldedState/Spec.lean'
EVENT_SPEC = 'Zcash/Experimental/NU8/ShieldedState/EventSpec.lean'
TERMINAL = Closure.name(SPEC)
PROBE = 'Zcash/Runtime/WireV7/StateProbe.lean'
EXEC = 'Zcash/Experimental/NU8/ShieldedState/Exec.lean'
INVENTORY_EXEC = 'Zcash/Experimental/NU8/ShieldedState/InventoryExec.lean'
EVENT_EXEC = 'Zcash/Experimental/NU8/ShieldedState/EventExec.lean'
PROBE_MODULE = Closure.name(PROBE)
RUNTIME = {
    'pool-balance-sign': (EXEC,
        'slice s.sapling trees.sapling p.fresh.sapling b.sapling',
        'slice s.sapling trees.sapling p.fresh.sapling (2 * s.sapling.valueBalance - b.sapling)',
        'balance-sapling-positive-balance', 'context-three-pool'),
    'whole-tree-provider-fallback': (EXEC,
        '| .ok trees => .ok (assemble s p trees)',
        '| .ok trees => .ok (assemble s p {trees with sapling := whole s})',
        'context-three-pool', 'capacity-continuation-sapling'),
    'wrong-anchor-namespace': (INVENTORY_EXEC,
        'checkAnchors s.sapling (anchors .sapling rows)',
        'checkAnchors s.orchard (anchors .sapling rows)',
        'anchor-wrong-owner-sapling', 'capacity-continuation-sapling'),
    'candidate-anchor': (INVENTORY_EXEC,
        'if !(anchorsPresent .sapling rows && checkAnchors s.sapling (anchors .sapling rows))',
        'if !(anchorsPresent .sapling rows)',
        'candidate-anchor-sapling', 'context-three-pool'),
    'early-publication': (EXEC,
        'if auth then return (s, ← authorize verify c)',
        'if auth then return (preview s c.pools, ← authorize verify c)',
        'native-invalid-orchard-binding', 'context-three-pool'),
    'unrelated-authorization': (EXEC,
        'let coverage ← (Shielded.finish plan answers).mapError Error.authorization',
        'let coverage ← (Shielded.finish {plan with rows := [answers.map Shielded.Answer.job]} answers).mapError Error.authorization',
        'native-invalid-orchard-binding', 'native-orchard'),
    'duplicate-event-row': (EXEC,
        'let rows := proposal.rows.map events',
        'let rows := (proposal.rows.map events).flatMap fun row => if row.version == 6 then [row, row] else [row]',
        'old-equal-leaves', 'context-three-pool'),
    'omit-freshness-insertion': (INVENTORY_EXEC,
        'else insertFresh (table.insert key key) keys',
        'else insertFresh table keys',
        'old-duplicate-action', 'capacity-continuation-sapling'),
    'omit-disabled-actions': (EVENT_EXEC,
        'let fields := actionFields v.actions',
        'let fields := if t.flags == 0 then ([], []) else actionFields v.actions',
        'old-duplicate-action', 'context-three-pool'),
}
_BEFORE = '0 ≤ r.balance .orchard ∧ (r.coinbase = true → r.orchard = none)'
_AFTER = 'r.balance .orchard ≤ 0 ∧ (r.coinbase = true → r.orchard = none)'
_WITNESS = '''
-- This consumer checks the actual source predicate, not an execution result.
theorem mutation_orchard_nonnegative (r : Zcash.Experimental.NU8.ShieldedState.Events) :
    Zcash.Experimental.NU8.ShieldedState.OrchardRule r →
      0 ≤ r.balance .orchard := by
  intro h
  exact h.1
'''
_FIELD_WITNESS = '''
theorem mutation_field_readback {α : Type} (xs : List α) (offset : Nat)
    (start : α → Nat) (value : α → Zcash.Types.Hash32)
    (out : List Zcash.Experimental.NU8.ShieldedState.Field) (i : Nat) (x : α) :
    Zcash.Experimental.NU8.ShieldedState.FieldStream xs offset start value out →
    xs[i]? = some x →
    out[i]? = some (Zcash.Experimental.NU8.ShieldedState.fieldAt i (start x) offset (value x)) := by
  intro h hit
  exact h.2 i x hit
'''
PROOFS = {
    'source-orchard-balance': (SPEC, _BEFORE, _AFTER, _WITNESS),
     'source-event-readback': (EVENT_SPEC,
         'out[i]? = some (fieldAt i (start x) offset (value x))',
         'out[i]? = some (fieldAt i (start x) (offset + 1) (value x))', _FIELD_WITNESS),
}


def inventory():
    return ([{'fault': name, 'kind': 'behavioral-kill', 'witness': row[3], 'preserved': row[4]}
             for name, row in RUNTIME.items()] +
            [{'fault': name + '-rejected', 'kind': 'expected-proof-failure',
              'witness': name, 'preserved': name + '-positive'} for name in PROOFS])


def _runtime_changes(root, name):
    path, before, after, _, _ = RUNTIME[name]
    source = (root / 'lean' / path).read_text()
    _require(source.count(before) == 1, name + ': mutation anchor')
    result = {path: source.replace(before, after, 1)}
    if name == 'whole-tree-provider-fallback':
        # Reintroduce a whole-tree callback on the live staged route. The
        # provider returns an unextended parent, correct only for empty input.
        for anchor in ('def complete [Monad m]', 'def submit [Monad m]', 'match ← complete sap'):
            replacement = (anchor + ' (whole : State → TreeState)' if anchor.startswith('def')
                           else 'match ← complete whole sap')
            _require(result[EXEC].count(anchor) == 1, name + ': callback anchor')
            result[EXEC] = result[EXEC].replace(anchor, replacement)
        probe = (root / 'lean' / PROBE).read_text()
        anchor = 'submit send (timed deadline'
        _require(probe.count(anchor) == 1, name + ': external provider anchor')
        result[PROBE] = probe.replace(anchor, 'submit (fun parent => parent.sapling.current) send (timed deadline')
    if name == 'candidate-anchor':
        execution = (root / 'lean' / EXEC).read_text()
        old = '| .ok trees => .ok (assemble s p trees)'
        new = ('| .ok trees =>\n'
               '      if (anchors .sapling p.rows).all (fun key => '
               '(s.sapling.anchors[key]?).isSome || key == trees.sapling.root) then\n'
               '        .ok (assemble s p trees)\n'
               '      else .error (.inventory (.anchor .sapling))')
        _require(execution.count(old) == 1, name + ': completion mutation anchor')
        result[EXEC] = execution.replace(old, new, 1)
    if name == 'unrelated-authorization':
        probe = (root / 'lean' / PROBE).read_text()
        substitutions = (
            ('(evidence : IO.Ref (List Json)) (jobs : List Job)',
             '(evidence : IO.Ref (List Json)) (cache : IO.Ref (Option (List Answer))) (jobs : List Job)'),
            ('| .ok (answers,rows) => evidence.set rows; return .ok answers',
             '| .ok (answers,rows) =>\n'
             '    evidence.set rows\n'
             '    let prior ← cache.get\n'
             '    cache.set (some answers)\n'
             '    return .ok (prior.getD answers)'),
            ('  let stdout ← IO.getStdout\n  try',
             '  let stdout ← IO.getStdout\n  let cache : IO.Ref (Option (List Answer)) ← IO.mkRef none\n  try'),
            ('(verify native evidence) job auth s q',
             '(verify native evidence cache) job auth s q'),
        )
        for before, after in substitutions:
            _require(probe.count(before) == 1, name + ': probe mutation anchor')
            probe = probe.replace(before, after, 1)
        result[PROBE] = probe
    return result


def _selected(requests, name):
    lookup = {q['id']: q for q in requests}
    _require(len(lookup) == len(requests), 'duplicate request identity')
    ids = RUNTIME[name][3:5]
    if name == 'unrelated-authorization':
        ids = ids[::-1]
    return [deepcopy(lookup[ident]) for ident in ids]


def _payload(requests):
    return b''.join((json.dumps(q, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()
                    for q in requests)


def _runtime_commands(modules):
    return {'compileModules': modules,
            'compileArgv': ['<selected-lean>', '-R', '<overlay>', '-o',
                            '<overlay>/<module>.olean', '<overlay>/<module>.lean'],
            'terminalArgv': ['<selected-lean>', '-R', '<overlay>', '--run',
                             '<overlay>/' + PROBE, '<tree-provider>', '<shielded-provider>'],
            'workingDirectory': '.', 'compileWorkingDirectory': 'lean'}


def _plain(q):
    from v7_state_qualification import state_input
    return state_input(q)


def _check_baseline(requests, results, transcript, indices=None):
    _require(len(results) == len(requests), 'incomplete baseline responses')
    if indices is None:
        indices = range(1, len(requests) + 1)
    with tree_reference.Trees(transcript=transcript) as trees:
        for index, q, actual in zip(indices, requests, results, strict=True):
            reference.verify_observation(_plain(q), actual, trees, job=index, transcript=transcript)


def _anchor_proxy(q, name):
    proxy = deepcopy(q)
    if name == 'wrong-anchor-namespace':
        proxy['retained']['pools']['sapling']['anchors'] = deepcopy(
            q['retained']['pools']['orchard']['anchors'])
    else:
        block = block_reference.expected({k: v for k, v in q.items() if k not in ('retained', 'authorize')})
        rows = reference.events(q, block)
        anchors = dict(q['retained']['pools']['sapling']['anchors'])
        missing = {r['sapling']['anchor'][0] for r in rows
                   if r['sapling'] is not None and r['sapling']['anchor'] is not None
                   and r['sapling']['anchor'][0] not in anchors}
        _require(len(missing) == 1, 'candidate-anchor witness must have one missing anchor')
        key = missing.pop()
        anchors[key] = key
        proxy['retained']['pools']['sapling']['anchors'] = reference._sorted_map(anchors)
    return proxy


def _event_model(q, trees, *, omit_insert=False, omit_disabled=False):
    block = block_reference.expected({k: v for k, v in q.items() if k not in ('retained', 'authorize')})
    _require(block['status'] == 'ok' and block['contextCheck'] == 'ok'
             and 'error' not in block['resolver'] and not q['authorize'],
             'freshness challenge preconditions')
    rows = reference.events(q, block)
    if omit_disabled:
        source = bytes.fromhex(q['sourceHex'])
        for row in rows:
            if row['version'] != 6:
                continue
            view = v6_reference.parse_v6(source, *row['span'])
            for name in ('orchard', 'ironwood'):
                bundle = row[name]
                if bundle is not None and view[name]['flags']['value'] == 0:
                    bundle['nullifiers'] = []
                    bundle['commitments'] = []
    pools = {}
    operations = []
    for name in reference.POOLS:
        before = q['retained']['pools'][name]
        parent_keys = dict(before['nullifiers'])
        bundles = [r[name] for r in rows if r[name] is not None]
        _require(all(b['anchor'] is None or b['anchor'][0] in dict(before['anchors'])
                     for b in bundles), 'freshness challenge anchor')
        for bundle in bundles:
            for field in bundle['nullifiers']:
                _require(field[3] not in parent_keys, 'model duplicate nullifier')
                if not omit_insert:
                    parent_keys[field[3]] = field[3]
        leaves = [field[3] for b in bundles for field in b['commitments']]
        parent_tree = {key: before[key] for key in ('root', 'frontier', 'count')}
        tree_reference.preflight(name, parent_tree, leaves)
        after = trees.append(name, parent_tree, leaves)
        anchors = dict(before['anchors'])
        anchors[after['root']] = after['root']
        pools[name] = {**before, **after,
                       'balance': str(int(before['balance']) - sum(int(b['balance']) for b in bundles)),
                       'anchors': reference._sorted_map(anchors),
                       'nullifiers': reference._sorted_map(parent_keys)}
        operations.append((name, parent_tree, leaves, after))
    result = {'id': q['id'], 'retained': deepcopy(q['retained']), 'scope': 'contextual',
              'obligations': [[r['ordinal'], r['version']] for r in rows if r['version'] != 7],
              'events': rows, 'pools': pools, 'native': []}
    return result, operations, block


def prime(trees, requests):
    """Populate primitive inputs for mutations that normally fail before trees."""
    for name in ('omit-freshness-insertion', 'omit-disabled-actions'):
        q = _plain(_selected(requests, name)[0])
        _event_model(q, trees, omit_insert=name == 'omit-freshness-insertion',
                     omit_disabled=name == 'omit-disabled-actions')
    for name in ('wrong-anchor-namespace', 'candidate-anchor'):
        q = _plain(_selected(requests, name)[0])
        result = reference.expected(_anchor_proxy(q, name), trees)
        _require('pools' in result, name + ': primitive priming did not reach trees')


def _check_operations(q, actual, operations, block, transcript):
    context = dict(job=1, candidate=block['header']['hash'],
                   parent=bytes.fromhex(q['retained']['tip'])[::-1].hex(),
                   raw_sha256=block['header']['rawSha256'], transcript=transcript)
    tree_reference.verify_runtime_trace(actual['saplingTrace'], operations[:1], **context)
    tree_reference.verify_runtime_trace(actual['actionTrace'], operations[1:], **context)


def _expected_runtime(name, requests, baseline, transcript):
    expected = deepcopy(baseline)
    with tree_reference.Trees(transcript=transcript) as trees:
        index = 1 if name == 'unrelated-authorization' else 0
        q = _plain(requests[index])
        if name == 'pool-balance-sign':
            good = reference.expected(q, trees)
            _require('pools' in good, 'sign challenge did not reach candidate')
            parent = int(q['retained']['pools']['sapling']['balance'])
            old = int(good['pools']['sapling']['balance'])
            expected[0]['pools']['sapling']['balance'] = str(2 * parent - old)
        elif name == 'whole-tree-provider-fallback':
            good = reference.expected(q, trees)
            _require('pools' in good, 'tree challenge did not reach candidate')
            before = q['retained']['pools']['sapling']
            after = expected[0]['pools']['sapling']
            for field in ('root', 'frontier', 'count'):
                after[field] = before[field]
            anchors = dict(before['anchors'])
            anchors[before['root']] = before['root']
            after['anchors'] = reference._sorted_map(anchors)
        elif name == 'early-publication':
            _require(baseline[0].get('error') == 'invalid', 'publication challenge did not reach authorization')
            contextual = dict(q, authorize=False)
            good = reference.expected(contextual, trees)
            _require('pools' in good, 'publication challenge did not construct pools')
            expected[0]['retained']['pools'] = good['pools']
        elif name == 'unrelated-authorization':
            _require(baseline[index].get('error') == 'invalid'
                     and baseline[0].get('scope') == 'v7-shielded'
                     and baseline[0]['native'] and baseline[index]['native']
                     and not equal(baseline[0]['native'], baseline[index]['native']),
                     'authorization challenge requires genuine distinct native outcomes')
            contextual = reference.expected(dict(q, authorize=False), trees)
            _require('pools' in contextual, 'authorization challenge did not construct pools')
            contextual['scope'] = 'v7-shielded'
            contextual['native'] = baseline[index]['native']
            contextual['saplingTrace'] = baseline[index]['saplingTrace']
            contextual['actionTrace'] = baseline[index]['actionTrace']
            expected[index] = contextual
        elif name == 'omit-freshness-insertion':
            _require(baseline[0].get('error') == 'duplicate:orchard',
                     'freshness challenge did not reach duplicate')
            expected[0], _, _ = _event_model(q, trees, omit_insert=True)
        elif name == 'omit-disabled-actions':
            _require(baseline[0].get('error') == 'duplicate:orchard',
                     'disabled-action challenge did not reach duplicate')
            expected[0], _, _ = _event_model(q, trees, omit_disabled=True)
        elif name == 'duplicate-event-row':
            _require('pools' in baseline[0], 'duplicate-row challenge did not reach candidate')
            rows = reference.events(q, block_reference.expected(
                {k: v for k, v in q.items() if k not in ('retained', 'authorize')}))
            _require(any(r['sapling'] is not None and r['sapling']['nullifiers'] for r in rows),
                     'duplicate-row challenge lacks sapling nullifier')
            expected[0] = {'id': q['id'], 'retained': deepcopy(q['retained']),
                           'error': 'duplicate:sapling', 'native': [],
                           'detail': {'category': 'rule', 'stage': 'inventory', 'pool': 'sapling'},
                           'saplingTrace': [], 'actionTrace': []}
        elif name in ('wrong-anchor-namespace', 'candidate-anchor'):
            _require(baseline[0].get('error') == 'anchor:sapling', name + ': challenge stage')
            proxy = _anchor_proxy(q, name)
            good = reference.expected(proxy, trees)
            _require('pools' in good, name + ': challenge did not reach candidate')
            if name == 'candidate-anchor':
                missing = set(dict(proxy['retained']['pools']['sapling']['anchors'])) - set(
                    dict(q['retained']['pools']['sapling']['anchors']))
                _require(missing == {good['pools']['sapling']['root']},
                         'source anchor is not final candidate root')
            good['retained'] = deepcopy(q['retained'])
            anchors = dict(q['retained']['pools']['sapling']['anchors'])
            root = good['pools']['sapling']['root']
            anchors[root] = root
            good['pools']['sapling']['anchors'] = reference._sorted_map(anchors)
            # Traces are checked independently against the proxy operation below.
            expected[0] = good
        else:
            raise ValueError('unknown runtime mutation')
    return expected


def _check_runtime(name, requests, baseline, actual, transcript):
    _check_baseline(requests, baseline, transcript)
    _require(len(actual) == len(requests), name + ': incomplete mutant responses')
    expected = _expected_runtime(name, requests, baseline, transcript)
    index = 1 if name == 'unrelated-authorization' else 0
    positive = 1 - index
    _require('scope' in baseline[positive], name + ': positive control did not succeed')
    _require(not equal(expected[index], {k: v for k, v in baseline[index].items()
                                        if name not in ('omit-freshness-insertion', 'omit-disabled-actions',
                                                        'wrong-anchor-namespace', 'candidate-anchor')
                                        or k not in ('saplingTrace', 'actionTrace')})
             and equal(expected[positive], baseline[positive]),
             name + ': ineffective challenge or positive')
    if name in ('omit-freshness-insertion', 'omit-disabled-actions'):
        q = _plain(requests[0])
        with tree_reference.Trees(transcript=transcript) as trees:
            _, operations, block = _event_model(q, trees,
                omit_insert=name == 'omit-freshness-insertion',
                omit_disabled=name == 'omit-disabled-actions')
        _check_operations(q, actual[0], operations, block, transcript)
        for key in ('saplingTrace', 'actionTrace'):
            expected[0][key] = deepcopy(actual[0][key])
    if name in ('wrong-anchor-namespace', 'candidate-anchor'):
        q = _plain(requests[0])
        proxy = _anchor_proxy(q, name)
        normalized = deepcopy(actual[0])
        normalized['retained'] = deepcopy(proxy['retained'])
        original = dict(proxy['retained']['pools']['sapling']['anchors'])
        root = normalized['pools']['sapling']['root']
        original[root] = root
        normalized['pools']['sapling']['anchors'] = reference._sorted_map(original)
        with tree_reference.Trees(transcript=transcript) as trees:
            reference.verify_observation(proxy, normalized, trees, job=1, transcript=transcript)
        for key in ('saplingTrace', 'actionTrace'):
            expected[0][key] = deepcopy(actual[0][key])
    _require(equal(actual, expected), name + ': mutant outcome differs from independent prediction')


def _sources(root, name, altered):
    path, before, after, witness = PROOFS[name]
    source = (root / 'lean' / path).read_text()
    _require(source.count(before) == 1, 'source predicate mutation anchor')
    if altered:
        source = source.replace(before, after, 1)
    return {path: source + witness}


def _commands(modules, source):
    return {'compileModules': modules,
            'compileArgv': ['<selected-lean>', '-R', '<overlay>', '-o',
                            '<overlay>/<module>.olean', '<overlay>/<module>.lean'],
            'terminalArgv': ['<selected-lean>', '-R', '<overlay>', '<overlay>/' + source],
            'workingDirectory': 'lean'}


def _failure(log, source, path):
    text = log['stdout'] + log['stderr']
    errors = [line for line in text.splitlines() if 'error:' in line]
    return (log['code'] == 1 and len(errors) == 1
            and (Path(path).name + ':' + str(len(source.splitlines())) + ':') in errors[0]
            and 'Type mismatch' in text)


def run(root, output, tools, requests, observed):
    root, output = Path(root).resolve(), Path(output)
    _require(len(requests) == len(observed), 'request/observation cardinality')
    output.mkdir(parents=True, exist_ok=False)
    summary = {}
    with tempfile.TemporaryDirectory(prefix='v7-state-mutations-') as tmp:
        temp = Path(tmp).resolve()
        closure = Closure(root, [TERMINAL, PROBE_MODULE], temp / 'pristine')
        _require(closure.compiler == tools['lean'] and closure.sysroot == tools['sysroot'],
                 'selected toolchain mismatch')
        closure.retain(closure.directory, output / 'module-artifacts', closure.order, closure.inventory)
        transcript = load(output.parent / 'primitives.json')
        positions = {q['id']: i for i, q in enumerate(requests)}
        _require(len(positions) == len(requests), 'duplicate request identity')
        provider = root / 'crates/offline-native/target/release/historical-canopy-reference'
        shielded = root / 'crates/shielded-native/target/release/shielded-native'
        native_probe = root / 'lean/.lake/build/bin/v7_state_probe'
        for name in RUNTIME:
            dst = output / name
            dst.mkdir()
            selected = _selected(requests, name)
            indexes = [positions[q['id']] for q in selected]
            _check_baseline(selected, [observed[i] for i in indexes], transcript,
                            [i + 1 for i in indexes])
            payload = _payload(selected)
            native = _process([str(native_probe), str(provider), str(shielded)], root, closure.env, payload)
            fresh = _process([str(closure.lean), '-R', str(closure.directory), '--run',
                              str(closure.directory / PROBE), str(provider), str(shielded)],
                             root, closure.env, payload)
            baseline = _responses(native)
            _require(equal(_responses(fresh), baseline), name + ': native/fresh mismatch')
            changes = _runtime_changes(root, name)
            overlay = temp / name
            env, artifacts, affected, logs = _compile(root, closure, overlay, changes, PROBE_MODULE)
            mutant = _process([str(closure.lean), '-R', str(overlay), '--run', str(overlay / PROBE),
                               str(provider), str(shielded)], root, env, payload)
            _check_runtime(name, selected, baseline, _responses(mutant), transcript)
            closure.retain(overlay, dst / 'module-artifacts', affected[:-1], artifacts,
                           {Closure.name(p): s for p, s in changes.items()}, source_only=PROBE_MODULE)
            for key, value in {'requests': selected, 'native': native, 'fresh': fresh,
                               'mutant': mutant, 'compile': logs,
                               'commands': _runtime_commands(affected[:-1])}.items():
                _save(dst / (key + '.json'), value)
            shutil.rmtree(overlay)
            summary[name] = 'behavioral-kill'
        for proof, (source, _, _, _) in PROOFS.items():
            terminal = Closure.name(source)
            for altered in (False, True):
                name = proof + ('-rejected' if altered else '-positive')
                dst = output / name
                dst.mkdir()
                changes = _sources(root, proof, altered)
                overlay = temp / name
                env, artifacts, affected, logs = _compile(root, closure, overlay, changes, terminal)
                result = _process([str(closure.lean), '-R', str(overlay), str(overlay / source)],
                                  root / 'lean', env)
                final = {'module': terminal, **result}
                _require(_failure(result, changes[source], source) if altered else
                         _valid_logs([final], [terminal], [0]), name + ': incorrect proof outcome')
                closure.retain(overlay, dst / 'module-artifacts', affected[:-1], artifacts,
                               {Closure.name(p): s for p, s in changes.items()}, source_only=terminal)
                _save(dst / 'compile.json', logs + [final])
                _save(dst / 'commands.json', _commands(affected[:-1], source))
                shutil.rmtree(overlay)
                summary[name] = 'expected-proof-failure' if altered else 'proof-positive'
    return summary


def verify(root, output, tools, requests, observed):
    root, output = Path(root).resolve(), Path(output)
    _require(len(requests) == len(observed), 'request/observation cardinality')
    names = set(RUNTIME) | {'module-artifacts'} | {
        proof + suffix for proof in PROOFS for suffix in ('-positive', '-rejected')}
    _require(output.is_dir() and not output.is_symlink() and
             {p.name for p in output.iterdir()} == names, 'mutation inventory mismatch')
    closure = Closure(root, [TERMINAL, PROBE_MODULE], None)
    closure.verify_retained(output / 'module-artifacts', closure.order,
                            compiler=tools['lean'], sysroot=tools['sysroot'])
    summary = {}
    transcript = load(output.parent / 'primitives.json')
    positions = {q['id']: i for i, q in enumerate(requests)}
    _require(len(positions) == len(requests), 'duplicate request identity')
    for name in RUNTIME:
        dst = output / name
        _require(dst.is_dir() and not dst.is_symlink() and
                 {p.name for p in dst.iterdir()} == {'module-artifacts', 'requests.json', 'native.json',
                     'fresh.json', 'mutant.json', 'compile.json', 'commands.json'},
                 name + ': evidence inventory')
        _regular_evidence(dst)
        selected = _selected(requests, name)
        indexes = [positions[q['id']] for q in selected]
        _check_baseline(selected, [observed[i] for i in indexes], transcript,
                        [i + 1 for i in indexes])
        _require(equal(load(dst / 'requests.json'), selected), name + ': substituted requests')
        baseline = _responses(load(dst / 'native.json'))
        _require(equal(_responses(load(dst / 'fresh.json')), baseline), name + ': native/fresh mismatch')
        _check_runtime(name, selected, baseline, _responses(load(dst / 'mutant.json')), transcript)
        changes = {Closure.name(p): s for p, s in _runtime_changes(root, name).items()}
        affected = closure.affected(changes, [PROBE_MODULE])
        closure.verify_retained(dst / 'module-artifacts', affected[:-1], changes,
                                tools['lean'], tools['sysroot'], source_only=PROBE_MODULE)
        _require(equal(load(dst / 'commands.json'), _runtime_commands(affected[:-1])) and
                 _valid_logs(load(dst / 'compile.json'), affected[:-1], [0] * (len(affected) - 1)),
                 name + ': compilation evidence')
        summary[name] = 'behavioral-kill'
    for proof, (source, _, _, _) in PROOFS.items():
        terminal = Closure.name(source)
        for altered in (False, True):
            name = proof + ('-rejected' if altered else '-positive')
            dst = output / name
            _require(dst.is_dir() and not dst.is_symlink() and
                     {p.name for p in dst.iterdir()} == {'module-artifacts', 'compile.json', 'commands.json'},
                     name + ': evidence inventory')
            _regular_evidence(dst)
            changes = {Closure.name(p): s for p, s in _sources(root, proof, altered).items()}
            affected = closure.affected(changes, [terminal])
            closure.verify_retained(dst / 'module-artifacts', affected[:-1], changes,
                                    tools['lean'], tools['sysroot'], source_only=terminal)
            logs = load(dst / 'compile.json')
            _require(equal(load(dst / 'commands.json'), _commands(affected[:-1], source)) and
                     _valid_logs(logs, affected, [0] * (len(affected) - 1) + [1 if altered else 0]) and
                     (not altered or _failure(logs[-1], changes[terminal], source)), name + ': proof evidence')
            summary[name] = 'expected-proof-failure' if altered else 'proof-positive'
    return summary
