"""Isolated Lean branch mutations and independently fixed supplied-state controls.

The component witness uses supplied states, not accepted block histories.  Every
mutation is source-built with the complete affected reverse closure; a failed
compilation is an error, never a behavioral kill.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import difflib
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

import branch_sessions

from lean_artifacts import module_files
from mutation_module_closure import Closure, _members, _roles
from sapling_recovery_transport import load_pinned_script_frames

WITNESS = 'Tests.BranchMutationWitness'
JOURNAL = 'Zcash.Chain.Historical.BranchJournal'
EXEC = 'Zcash.Chain.Historical.BranchExec'
ACTOR = 'Zcash.Runtime.Historical.BranchMain'
FINISH = 'Zcash.Validation.Historical.MixedBlockValidationExec'
CAPTURE = 'b77442ec93db2bfe8c956cb5fdcf275ae6d7b8166cc175597e3e8b48fa696b6a'
ACTOR_MUTANTS = {
    'finisher-bypass': (FINISH,
        '  if !Sigops.agrees scope.commitments.projection scope.prepared receipts then throw .sigopsProvider\n',
        ''),
    'atomic-prefix': (EXEC,
        '    (blocks : List Candidate) : m Outcome :=\n'
        '  Zcash.Chain.Retained.switchM Controller.generation Controller.active Controller.mk\n'
        '    retire rewind (rebuildM check) settle c keys blocks',
        '    (blocks : List Candidate) : m Outcome := do\n'
        '  match rewind c.generation c.active keys with\n'
        '  | .error reason => return ⟨retire c, some reason, 0⟩\n'
        '  | .ok base =>\n'
        '    let traced : Checker (StateT (Option Controller) m) := fun work input => do\n'
        '      let checked ← liftM (check work input)\n'
        '      if let .ok accepted := checked then set (some (install accepted))\n'
        '      return checked\n'
        '    let (result, saved) ← (rebuildM traced ⟨base, c.generation⟩ 0 blocks).run none\n'
        '    let settled := settle c blocks.length result\n'
        '    if let (.error _, some checked) := (result, saved) then\n'
        '      return { settled with published := ⟨checked.active, settled.published.generation⟩ }\n'
        '    return settled'),
    'old-retirement': (EXEC,
        '  Zcash.Chain.Retained.settle (fun c generation => ⟨c.active, generation⟩) retire original count',
        '  fun result => match result with\n'
        '  | .error stop => ⟨retire original, some stop.reason, stop.progress⟩\n'
        '  | .ok _ => Zcash.Chain.Retained.settle (fun c generation => ⟨c.active, generation⟩) retire original count result'),
}
NAMES = ('positive', 'profile', 'height', 'tip', 'work', 'headers', 'utxo-value',
         'sprout-anchor-value', 'sprout-nullifier', 'sapling-anchor',
         'sapling-nullifier-value', 'orchard-nullifier', 'ironwood-nullifier',
         'active', 'frontier', 'history', 'transparent-balance', 'pool-balance',
         'deferred', 'reserve', 'prefix', 'current-positive', 'current-aba',
         'current-token', 'current-source', 'current-parent', 'settle-failure', 'settle-success',
         'undo-positive', 'undo-headers', 'undo-sprout-anchor', 'undo-nullifier', 'undo-active',
         'undo-reserve', 'undo-prefix', 'undo-wrong-child', 'undo-wrong-generation',
         'rewind-positive', 'rewind-reordered')

# All edits are coupled: the same weakened source predicate defines the
# implementation's sameState. Fixed observations do not use that predicate.
MUTANTS = {
    'header-window': ('a.chainWork = b.chainWork ∧ a.headers = b.headers ∧',
                      'a.chainWork = b.chainWork ∧', ('headers',)),
    'utxo-value': ('a.utxos.toList = b.utxos.toList ∧ SproutEq',
                   'SproutEq', ('utxo-value',)),
    'sprout-anchor': ('a.current = b.current ∧ a.anchors.toList = b.anchors.toList ∧\n  a.nullifiers',
                      'a.current = b.current ∧\n  a.nullifiers', ('sprout-anchor-value',)),
    'anchor-restoration': ('  a.anchors.toList = b.anchors.toList ∧\n  a.nullifiers.toList',
                           '  a.nullifiers.toList', ('sapling-anchor',)),
    'nullifier-values': ('  a.nullifiers.toList = b.nullifiers.toList ∧ a.valueBalance = b.valueBalance\n\ninstance (a b : NotePoolState)',
                         '  a.nullifiers.toList.map Prod.fst = b.nullifiers.toList.map Prod.fst ∧ a.valueBalance = b.valueBalance\n\ninstance (a b : NotePoolState)',
                         ('sapling-nullifier-value',)),
    'fork-nullifiers': ('  a.nullifiers.toList = b.nullifiers.toList ∧ a.valueBalance = b.valueBalance\n\ninstance (a b : NotePoolState)',
                        '  a.valueBalance = b.valueBalance\n\ninstance (a b : NotePoolState)',
                        ('sapling-nullifier-value', 'orchard-nullifier', 'ironwood-nullifier')),
    'pool-omission': ('  NotePoolEq a.ironwood b.ironwood ∧ a.history = b.history ∧',
                      '  a.history = b.history ∧', ('ironwood-nullifier', 'active')),
    'active-flag': ('  a.active = b.active ∧ a.current = b.current ∧',
                    '  a.current = b.current ∧', ('active',)),
    'frontier': ('  a.active = b.active ∧ a.current = b.current ∧',
                 '  a.active = b.active ∧ a.current.root = b.current.root ∧', ('frontier',)),
    'history': ('  NotePoolEq a.ironwood b.ironwood ∧ a.history = b.history ∧',
                '  NotePoolEq a.ironwood b.ironwood ∧', ('history',)),
    'reserve': ('  a.nsmValueBalance = b.nsmValueBalance ∧ a.prefix.toList = b.prefix.toList',
                '  a.prefix.toList = b.prefix.toList', ('reserve',)),
    'prefix': ('  a.nsmValueBalance = b.nsmValueBalance ∧ a.prefix.toList = b.prefix.toList',
               '  a.nsmValueBalance = b.nsmValueBalance', ('prefix',)),
}

EXEC_MUTANTS = {
    'generation-aba': ('plan.generation == c.generation && token == plan.generation &&',
                       'token == plan.generation &&', ('current-aba',)),
    'generation-token': ('plan.generation == c.generation && token == plan.generation &&',
                         'plan.generation == c.generation &&', ('current-token',)),
    'pending-source': ('token == plan.generation && decide (source = plan.source) &&',
                       'token == plan.generation &&', ('current-source',)),
    'restore-headers': ('def restore (edge : Edge) : State := edge.before',
                        'def restore (edge : Edge) : State := { edge.before with headers := edge.after.headers }',
                        ('undo-positive', 'undo-headers', 'rewind-positive')),
    'restore-sprout-anchor': ('def restore (edge : Edge) : State := edge.before',
                              'def restore (edge : Edge) : State := { edge.before with sprout := { edge.before.sprout with anchors := edge.after.sprout.anchors } }',
                              ('undo-positive', 'undo-sprout-anchor', 'rewind-positive')),
    'restore-nullifier': ('def restore (edge : Edge) : State := edge.before',
                          'def restore (edge : Edge) : State := { edge.before with orchard := { edge.before.orchard with nullifiers := edge.after.orchard.nullifiers } }',
                          ('undo-positive', 'undo-nullifier', 'rewind-positive')),
    'restore-active': ('def restore (edge : Edge) : State := edge.before',
                       'def restore (edge : Edge) : State := { edge.before with sapling := { edge.before.sapling with active := edge.after.sapling.active } }',
                       ('undo-positive', 'undo-active', 'rewind-positive')),
    'restore-reserve': ('def restore (edge : Edge) : State := edge.before',
                        'def restore (edge : Edge) : State := { edge.before with nsmValueBalance := edge.after.nsmValueBalance }',
                        ('undo-positive', 'undo-reserve', 'rewind-positive')),
    'restore-prefix': ('def restore (edge : Edge) : State := edge.before',
                       'def restore (edge : Edge) : State := { edge.before with «prefix» := edge.after.prefix }',
                       ('undo-positive', 'undo-prefix', 'rewind-positive')),
    'undo-generation': ('key.generation == generation && key.issued == edge.issued &&',
                        'key.issued == edge.issued &&', ('undo-wrong-generation',)),
    'undo-wrong-child': ('sameState key.parent edge.before && sameState key.child edge.after && sameState child edge.after',
                         'sameState key.parent edge.before && sameState key.child edge.after',
                         ('undo-wrong-child',)),
    'forward-order': ('| key :: keys => match undo generation path key with',
                      '| key :: keys => match undo generation path (keys.getLast?.getD key) with',
                      ('rewind-positive',)),
}


ACTOR_MUTANTS['retained-orchard-nullifier'] = (EXEC, *EXEC_MUTANTS['restore-nullifier'][:2])


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mutate(text, name):
    old, new, _ = (EXEC_MUTANTS if name in EXEC_MUTANTS else MUTANTS)[name]
    require(text.count(old) == 1, name + ': non-unique mutation anchor')
    return text.replace(old, new, 1)


def run_process(argv, cwd, env):
    result = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True, timeout=180)
    return {'code': result.returncode, 'stdout': result.stdout, 'stderr': result.stderr}


def observations(result, failures=()):
    require(result['code'] == 0 and not result['stderr'], 'witness did not execute successfully')
    expected = [name + ':' + ('false' if name in failures else 'true') for name in NAMES]
    require(result['stdout'].splitlines() == expected, 'wrong or incomplete behavioral distinctions')


def _build(root, closure, directory, name):
    module = EXEC if name in EXEC_MUTANTS else JOURNAL
    source = (closure.directory / closure.relative(module)).read_text()
    changed = mutate(source, name)
    changes = {module: changed}
    affected = closure.affected(changes, [WITNESS])
    require(WITNESS in affected and not any(WITNESS in closure.graph[m] for m in affected),
            'witness is not terminal in reverse closure')
    modules = [module for module in affected if module != WITNESS]
    env, inventory = closure.overlay(directory, affected)
    (directory / closure.relative(module)).write_text(changed)
    logs = []
    for module in modules:
        closure.check(directory, inventory, changes)
        path = directory / closure.relative(module)
        result = run_process([str(closure.lean), '-R', str(directory), '-o',
                              str(path.with_suffix('.olean')), str(path)], root / 'lean', env)
        logs.append({'module': module, **result})
        require(result['code'] == 0, name + ': compilation is not a behavioral kill: ' + result['stdout'] + result['stderr'])
        closure.produced(directory, inventory, module)
    closure.check(directory, inventory, changes)
    result = run_process([str(closure.lean), '-R', str(directory), '--run',
                          str(directory / closure.relative(WITNESS))], root / 'lean', env)
    observations(result, (EXEC_MUTANTS if name in EXEC_MUTANTS else MUTANTS)[name][2])
    closure.check(directory, inventory, changes)
    return changes, modules, inventory, logs, result


def actor_edit(closure, name):
    module, old, new = ACTOR_MUTANTS[name]
    source = (closure.directory / closure.relative(module)).read_text()
    require(source.count(old) == 1, name + ': non-unique actor mutation anchor')
    return module, source, source.replace(old, new, 1)


def actor_build(root, closure, directory, name):
    module, source, changed = actor_edit(closure, name)
    changes = {module: changed}
    affected = closure.affected(changes, [ACTOR])
    require(ACTOR in affected and not any(ACTOR in closure.graph[m] for m in affected),
            name + ': actor is not terminal')
    modules = [m for m in affected if m != ACTOR]
    env, inventory = closure.overlay(directory, affected)
    (directory / closure.relative(module)).write_text(changed)
    logs = []
    for m in modules:
        closure.check(directory, inventory, changes)
        path = directory / closure.relative(m)
        result = run_process([str(closure.lean), '-R', str(directory), '-o',
                              str(path.with_suffix('.olean')), str(path)], root / 'lean', env)
        logs.append({'module': m, **result})
        require(result['code'] == 0, name + ': build failure is not a behavioral kill: ' +
                result['stdout'] + result['stderr'])
        closure.produced(directory, inventory, m)
    closure.check(directory, inventory, changes)
    return module, source, changes, modules, env, inventory, logs


def actor_commands(authority, name, *, mutant):
    init = json.loads((authority / 'initialize.jsonl').read_bytes())
    frames = load_pinned_script_frames(authority)
    if name == 'retained-orchard-nullifier':
        commands = []
        for frame in frames:
            height = len(commands) + 1
            if frame['request']['id'] == f'original-{height}':
                commands.append(dict(op='advance', blocks=[frame], generation=height-1, observe=height >= 108))
            if len(commands) == 109:
                break
        require(len(commands) == 109, 'missing original Orchard spend')
        commands.append(dict(op='detach', blocks=[], generation=109, undo=[109], observe=True))
        return 'native', init, commands
    first, second = frames[:2]
    if name == 'old-retirement':
        short = deepcopy(second)
        short['finalize']['receipts'].pop()
        # Fix both traces before execution. Change only the outer CAS to
        # address each publication; the delayed response is identical.
        published = 2 if mutant else 3
        return 'local', init, [
            dict(op='advance', blocks=[first], generation=0, observe=True),
            dict(op='trial', blocks=[first, short], undo=[1], failure='receipt', generation=1, observe=True),
            branch_sessions.live('deliver', published, 2, second),
        ]
    poisoned = deepcopy(first)
    header = poisoned['finalize']['receipts'][0]
    require(header['job']['kind'] == 0 and header['sigops'] == 1, 'wrong H1 sigops witness')
    header['sigops'] += 1
    return 'local', init, [
        dict(op='advance', blocks=[poisoned], generation=0, observe=True),
        dict(op='advance', blocks=[first], generation=1, observe=True),
        dict(op='switch', undo=[], blocks=[second, second], generation=2, observe=True),
        dict(op='advance', blocks=[second], generation=4, observe=True),
    ]


def actor_launch(directory, overlay):
    launch = json.loads((directory / 'launch.json').read_text())
    argv = launch['argv']
    require(len(argv) == 10 and Path(argv[0]).name == 'lean' and argv[1] == '-R' and
            Path(argv[2]).name == overlay and argv[3] == '--run' and
            Path(argv[4]) == Path(argv[2]) / (ACTOR.replace('.', '/') + '.lean'),
            directory.name + ': actor did not run the selected source closure')


def actor_outcomes(name, baseline, mutant=None):
    if name == 'old-retirement':
        first, failed, refused = baseline[1:]
        saved = failed['captured']
        require(failed['issued'] == [1, 2] and saved['owner'] == 2 and saved['current'] is False and
                saved['parent'] == first['state'] and saved['jobs'] and
                first['status'] == 'ok' and failed['code'] == 'receipt' and failed['progress'] == 1 and
                failed['generation'] == 3 and refused['code'] == 'stale' and refused['generation'] == 4 and
                first['state'] == failed['state'] == refused['state'], 'retirement baseline did not refuse delayed work')
        if mutant is not None:
            trial, delivered = mutant[2:]
            require(branch_sessions.same_rows(mutant[:2], baseline[:2]) and
                    trial['code'] == 'receipt' and trial['progress'] == 1 and
                    trial['state'] == first['state'] and trial['issued'] == [1, 2] and trial['generation'] == 2 and
                    trial['captured'] == {**failed['captured'], 'current': True} and
                    delivered['status'] == 'ok' and delivered['height'] == 2 and delivered['progress'] == 1 and
                    delivered['occurrence']['sourceHex'] == saved['sourceHex'] and
                    delivered['occurrence']['receivedAt'] == saved['receivedAt'],
                    'old retirement did not revalidate the abandoned completion')
        return
    if name == 'retained-orchard-nullifier':
        common, child, restored = baseline[108:]
        prior = common['state']['maps']['orchardNullifiers']
        spent = child['state']['maps']['orchardNullifiers']
        require(all(r['status'] == 'ok' for r in baseline[1:]) and restored['height'] == 108 and
                restored['state'] == common['state'] and restored['occurrence'] == common['occurrence'] and
                len(prior) == 1 and len(spent) == 2 and prior[0] in spent, 'wrong Orchard rollback baseline')
        if mutant is not None:
            bad = mutant[-1]
            require(branch_sessions.same_rows(mutant[:-1], baseline[:-1]) and bad['status'] == 'ok' and
                    bad['occurrence'] == common['occurrence'] and bad['tip'] == common['tip'] and
                    bad['state']['maps'] == {**common['state']['maps'], 'orchardNullifiers': spent},
                    'discarded Orchard spend not retained at intended cut')
        return
    require(len(baseline) == 5 and baseline[0]['status'] == 'initialized' and
            baseline[1]['status'] == 'refused' and baseline[1]['code'] == 'finish' and
            baseline[1]['state'] == baseline[0]['state'] and
            baseline[2]['status'] == 'ok' and baseline[3]['status'] == 'refused' and
            baseline[3]['code'] == 'prepare' and baseline[3]['progress'] == 1 and
            baseline[3]['state'] == baseline[2]['state'] and
            baseline[4]['status'] == 'ok', 'original-byte baseline failed its controls')
    if mutant is None:
        return
    if name == 'finisher-bypass':
        require(len(mutant) == 5 and mutant[1]['status'] == 'ok' and
                mutant[1]['state'] == baseline[2]['state'],
                'poisoned receipt did not bypass the finisher as intended')
    elif name == 'atomic-prefix':
        require(len(mutant) == 5, 'wrong atomic-prefix reply count')
        leaked = mutant[3]
        require(branch_sessions.same_rows(mutant[:3], baseline[:3]) and
                leaked['status'] == 'refused' and leaked['code'] == 'prepare' and
                leaked['progress'] == 1 and leaked['publication'] is None and
                leaked['state'] == baseline[4]['state'],
                'accepted speculative prefix did not leak despite the switch refusal')


def run(root: Path, output: Path, authority: Path):
    """Produce self-contained evidence, including pinned original-byte cases."""
    root, output = root.resolve(), output.resolve()
    authority = authority.resolve()
    require(authority.is_dir(), 'missing original-byte authority')
    output.mkdir(parents=True, exist_ok=False)
    capsule = (authority / 'script-vm-capsule.json').read_bytes()
    require(hashlib.sha256(capsule).hexdigest() == CAPTURE, 'wrong original-byte authority')
    (output / 'authority').mkdir()
    (output / 'authority' / 'script-vm-capsule.json').write_bytes(capsule)
    manifest = json.loads(capsule)
    for name in ('initialize.jsonl', 'script-history.input.jsonl'):
        source = authority / 'output' / 'history' / name
        role = manifest['roles']['output/history/' + name]
        content = source.read_bytes()
        require(len(content) == role['bytes'] and hashlib.sha256(content).hexdigest() == role['sha256'],
                'original-byte input changed: ' + name)
        (output / 'authority' / name).write_bytes(content)
    os.environ['LEAN_NUM_THREADS'] = '2'
    closure = Closure(root, [WITNESS], output / 'pristine' / 'lean')
    baseline = run_process([str(closure.lean), '-R', str(closure.directory), '--run',
                            str(closure.directory / closure.relative(WITNESS))], root / 'lean', closure.env)
    observations(baseline)
    closure.check(closure.directory, closure.inventory)
    report = {'schema': 1, 'root': WITNESS, 'compiler': closure.compiler,
              'sysroot': closure.sysroot, 'pristine': closure.inventory,
              'baseline': baseline, 'cases': []}
    def component_case(name):
        overlay = output / ('working-' + name)
        changes, modules, inventory, logs, result = _build(root, closure, overlay, name)
        closure.retain(overlay, output / name, modules, inventory, changes, WITNESS)
        module = EXEC if name in EXEC_MUTANTS else JOURNAL
        source = (closure.directory / closure.relative(module)).read_text()
        patch = ''.join(difflib.unified_diff(source.splitlines(True), changes[module].splitlines(True),
                                              'a/' + closure.relative(module), 'b/' + closure.relative(module)))
        (output / name / 'mutation.diff').write_text(patch)
        shutil.rmtree(overlay)
        return {'id': name, 'status': 'passed', 'executions': 1,
                'outcome': 'behavioral-change' if name in EXEC_MUTANTS else 'source-contract-drift',
                'class': 'behavioral' if name in EXEC_MUTANTS else 'coupled-source-implementation',
                'scope': 'supplied-state equality and records, not original-byte validation',
                'modules': modules, 'build': logs, 'result': result}
    with ThreadPoolExecutor(max_workers=2) as pool:
        report['cases'] = list(pool.map(component_case, (*MUTANTS, *EXEC_MUTANTS)))
    actor = Closure(root, [ACTOR], output / 'actor-pristine' / 'lean')
    actor.check(actor.directory, actor.inventory)
    def execute(name, directory, env, *, mutant):
        folder = output / (('session-' if mutant else 'baseline-') + name)
        args = actor_commands(output / 'authority', name, mutant=mutant)
        return branch_sessions.run(root, [actor.lean, '-R', directory, '--run', directory / actor.relative(ACTOR)],
                                   folder, *args, env=env)
    binary_identities = {}
    for path in branch_sessions.executables(root)[1:]:
        with path.open('rb') as stream:
            binary_identities[path.name] = hashlib.file_digest(stream, 'sha256').hexdigest()
    report['actor'] = {'compiler': actor.compiler, 'sysroot': actor.sysroot,
                       'binaries': binary_identities, 'pristine': actor.inventory, 'cases': []}
    def actor_case(name):
        rows = execute(name, actor.directory, actor.env, mutant=False)
        actor.check(actor.directory, actor.inventory)
        actor_outcomes(name, rows)
        overlay = output / ('working-' + name)
        module, source, changes, modules, env, inventory, logs = actor_build(root, actor, overlay, name)
        mutant_rows = execute(name, overlay, env, mutant=True)
        actor.check(overlay, inventory, changes)
        actor_outcomes(name, rows, mutant_rows)
        actor.retain(overlay, output / name, modules, inventory, changes, ACTOR)
        patch = ''.join(difflib.unified_diff(source.splitlines(True), changes[module].splitlines(True),
                                              'a/' + actor.relative(module), 'b/' + actor.relative(module)))
        (output / name / 'mutation.diff').write_text(patch)
        shutil.rmtree(overlay)
        return {'id': name, 'status': 'passed', 'executions': 1,
                'outcome': 'behavioral-change', 'class': 'original-byte-behavioral',
                'modules': modules, 'build': logs}
    with ThreadPoolExecutor(max_workers=2) as pool:
        report['actor']['cases'] = list(pool.map(actor_case, ACTOR_MUTANTS))
    (output / 'report.json').write_text(json.dumps(report, sort_keys=True, indent=2) + '\n')
    check(output)
    cases = report['cases'] + report['actor']['cases']
    return {'branch-mutations': len(cases)}, cases, []


def check(output: Path):
    """Reconsume captured source, all artifact roles, build logs and observations."""
    output = output.resolve()
    report = json.loads((output / 'report.json').read_text())
    require(report['schema'] == 1 and report['root'] == WITNESS, 'wrong mutation report')
    closure = Closure(output / 'pristine', [WITNESS], None)
    closure.inventory = report['pristine']
    closure.check(output / 'pristine' / 'lean', closure.inventory)
    require(set(closure.inventory) == set(closure.order), 'missing pristine witness module')
    observations(report['baseline'])
    require([row['id'] for row in report['cases']] == [*MUTANTS, *EXEC_MUTANTS], 'mutant inventory mismatch')
    for row in report['cases']:
        name = row['id']
        require(row['status'] == 'passed' and row['executions'] == 1 and
                row['class'] == ('behavioral' if name in EXEC_MUTANTS else 'coupled-source-implementation') and
                row['outcome'] == ('behavioral-change' if name in EXEC_MUTANTS else 'source-contract-drift'),
                name + ': invalid classification')
        module = EXEC if name in EXEC_MUTANTS else JOURNAL
        source = (output / 'pristine' / 'lean' / closure.relative(module)).read_text()
        changes = {module: mutate(source, name)}
        affected = closure.affected(changes, [WITNESS])
        modules = [module for module in affected if module != WITNESS]
        require(row['modules'] == modules and [log['module'] for log in row['build']] == modules and
                all(log['code'] == 0 for log in row['build']), name + ': incomplete rebuild')
        expected_patch = ''.join(difflib.unified_diff(source.splitlines(True), changes[module].splitlines(True),
                                                       'a/' + closure.relative(module), 'b/' + closure.relative(module)))
        require((output / name / 'mutation.diff').read_text() == expected_patch, name + ': patch mismatch')
        # The patch is additional evidence, not part of the sealed artifact directory.
        # verify_retained checks exact membership, so validate the sealed inventory directly
        # while permitting the separately checked patch without mutating retained evidence.
        manifest = json.loads((output / name / 'inventory.json').read_text())
        live = closure._live(modules, changes, WITNESS)
        require(manifest['sources'] == closure._sources(changes) and manifest['live'] == live and
                manifest['compiler'] == report['compiler'] and manifest['sysroot'] == report['sysroot'] and
                manifest['build'] == closure.build_record(modules) and manifest['inputs'] == closure.inputs,
                name + ': retained inventory mismatch')
        require(set(manifest['roles']) == set(modules), name + ': retained module mismatch')
        expected_paths = {Path('inventory.json'), Path('mutation.diff')}
        for module in modules:
            paths = module_files(Path(module.replace('.', '/') + '.olean'))
            expected_paths.update(paths.values())
            require(_roles(output / name, module) == manifest['roles'][module],
                    name + ': artifact hash mismatch')
        _members(output / name, expected_paths)
        observations(row['result'], (EXEC_MUTANTS if name in EXEC_MUTANTS else MUTANTS)[name][2])
    capsule = (output / 'authority' / 'script-vm-capsule.json').read_bytes()
    require(hashlib.sha256(capsule).hexdigest() == CAPTURE, 'authority manifest changed')
    manifest = json.loads(capsule)
    for name in ('initialize.jsonl', 'script-history.input.jsonl'):
        content = (output / 'authority' / name).read_bytes()
        role = manifest['roles']['output/history/' + name]
        require(len(content) == role['bytes'] and hashlib.sha256(content).hexdigest() == role['sha256'],
                'captured original-byte input changed: ' + name)
    binaries = report['actor']['binaries']
    require(set(binaries) == {'sha256-batch', 'blake2b256-batch', 'historical-canopy-reference'} and
            all(isinstance(digest, str) and len(digest) == 64 and
                all(c in '0123456789abcdef' for c in digest) for digest in binaries.values()),
            'missing native executable identities')
    actor = Closure(output / 'actor-pristine', [ACTOR], None)
    actor.inventory = report['actor']['pristine']
    require(set(actor.inventory) == set(actor.order), 'missing pristine actor module')
    actor.check(output / 'actor-pristine' / 'lean', actor.inventory)
    require([row['id'] for row in report['actor']['cases']] == list(ACTOR_MUTANTS),
            'actor mutant inventory mismatch')
    for row in report['actor']['cases']:
        name = row['id']
        require(row['status'] == 'passed' and row['executions'] == 1 and
                row['class'] == 'original-byte-behavioral' and row['outcome'] == 'behavioral-change',
                name + ': invalid actor classification')
        module, old, new = ACTOR_MUTANTS[name]
        source = (output / 'actor-pristine' / 'lean' / actor.relative(module)).read_text()
        require(source.count(old) == 1, name + ': non-unique retained mutation anchor')
        changes = {module: source.replace(old, new, 1)}
        affected = actor.affected(changes, [ACTOR])
        modules = [m for m in affected if m != ACTOR]
        require(row['modules'] == modules and [log['module'] for log in row['build']] == modules and
                all(log['code'] == 0 for log in row['build']), name + ': incomplete actor rebuild')
        patch = ''.join(difflib.unified_diff(source.splitlines(True), changes[module].splitlines(True),
                                             'a/' + actor.relative(module), 'b/' + actor.relative(module)))
        require((output / name / 'mutation.diff').read_text() == patch, name + ': actor patch mismatch')
        retained = json.loads((output / name / 'inventory.json').read_text())
        require(retained['sources'] == actor._sources(changes) and
                retained['live'] == actor._live(modules, changes, ACTOR) and
                retained['compiler'] == report['actor']['compiler'] and
                retained['sysroot'] == report['actor']['sysroot'] and
                retained['build'] == actor.build_record(modules) and retained['inputs'] == actor.inputs and
                set(retained['roles']) == set(modules), name + ': actor inventory mismatch')
        expected_paths = {Path('inventory.json'), Path('mutation.diff')}
        for m in modules:
            expected_paths.update(module_files(Path(m.replace('.', '/') + '.olean')).values())
            require(_roles(output / name, m) == retained['roles'][m], name + ': actor artifacts changed')
        _members(output / name, expected_paths)
        baseline = branch_sessions.consume(output / ('baseline-' + name),
                                           *actor_commands(output / 'authority', name, mutant=False))
        actor_launch(output / ('baseline-' + name), 'lean')
        mutant = branch_sessions.consume(output / ('session-' + name),
                                         *actor_commands(output / 'authority', name, mutant=True))
        actor_launch(output / ('session-' + name), 'working-' + name)
        actor_outcomes(name, baseline, mutant)
    return True
