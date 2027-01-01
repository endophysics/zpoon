"""Short, genuine H1/H2 checked transitions through the interpreted actor.

Recompile every affected importer in an isolated module tree; pin all other
companion groups to the audited Lake build.
"""
from copy import deepcopy
from hashlib import sha256
from itertools import chain
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import branch_sessions as sessions
from lean_artifacts import module_files
from mutation_module_closure import Closure
from report_transport import identical
from review_transport import digest, load, require
from seed_histories import prepare
from work_histories import limits
from work_mutations import module_path, transform

EXEC = 'Zcash.Chain.Historical.SelectionExec'
SPEC = 'Zcash.Chain.Historical.SelectionSpec'
ACTOR = 'Zcash.Runtime.Historical.BranchMain'
FILTER = 's.tips.filter (fun t => assess s.limits s.current.active t.path == .checked)'
SWITCH = '  return finish s t (← switchM check s.current (handles s t) (replacement s t))'
CASES = {
    'drop-heaviest': (FILTER, FILTER[:-1] + ' && t.rank == 0)', 4),
    'require-audit': (FILTER, FILTER[:-1] + ' && (Seed.inspect t.path 0).backed)', 4),
    'trust-old-plan': ('unless key = ticket s t do', 'unless key.rank = t.rank do', 6),
    # Retain the checked prefix of the actual attempt, not a second invocation
    # of the reporting checker (which would corrupt mandatory attempt ordering).
    'partial-switch': (SWITCH,
        '  let traced : Checker (StateT (Option Controller) m) := fun c input => do\n'
        '    let checked ← liftM (check c input)\n'
        '    if let .ok accepted := checked then\n'
        '      modify fun saved => if saved.isSome then saved else some (install accepted)\n'
        '    return checked\n'
        '  let (out, saved) ← (switchM traced s.current (handles s t) (replacement s t)).run none\n'
        '  let result := finish s t out\n'
        '  if result.status == .blocked then\n'
        '    if let some checked := saved then\n'
        '      return { result with book := { result.book with current := checked } }\n'
        '  return result', 9),
}

# These challenges share a separate boundary control, so each comparison uses
# the same original H1, first observation and actual checked actor.
CLOCK_CASES = {
    'freeze-clock': 5,
    'retry-new-rank': 4,
    'clock-as-rejection': 3,
    'shift-attempt-clock': 8,
    'rewrite-accepted-clock': 10,
    'coupled-clock-status': 3,
}
CASES.update({name: (None, None, n) for name, n in CLOCK_CASES.items()})


def _commands(init, frames):
    def command(name, generation, revision, **args):
        return dict(op='work' + name, generation=generation, revision=revision, observe=True, **args)
    def notice(h, g, rev):
        f = frames[h-1]
        return command('Receive', g, rev, parent=h-1, sourceHex=f['request']['sourceHex'], receivedAt=f['receivedAt'])
    return [command('Open', 0, 0, profile=init['profileId'], digest=init['profileSha256'],
                    genesis=init['block']['hash'], policy=limits()), notice(1, 0, 0),
            command('Check', 0, 1, rank=1, block=frames[0], budget=1), command('Plan', 1, 2),
            notice(2, 1, 2), command('Publish', 1, 3, owner=[1, 2], budget=2),
            command('Check', 1, 3, rank=2, block=frames[1], budget=1), command('Plan', 2, 4),
            command('Publish', 2, 4, owner=[2, 4], budget=1)]


def _clock_commands(init, frames):
    frame = frames[0]
    raw = bytes.fromhex(frame['request']['sourceHex'])
    t1 = int.from_bytes(raw[100:104], 'little') - 7200
    require(t1 > 0, 'invalid H1 boundary')
    early, later = deepcopy(frame), deepcopy(frame)
    early['receivedAt'], later['receivedAt'] = t1 - 1, t1

    def command(name, generation, revision, **args):
        return dict(op='work' + name, generation=generation, revision=revision, observe=True, **args)

    def receive(time, generation, revision):
        return command('Receive', generation, revision, parent=0,
                       sourceHex=frame['request']['sourceHex'], receivedAt=time)

    return [
        command('Open', 0, 0, profile=init['profileId'], digest=init['profileSha256'],
                genesis=init['block']['hash'], policy=limits()),
        receive(t1 - 1, 0, 0),
        command('Check', 0, 1, rank=1, block=early, budget=1),
        receive(t1, 1, 2),
        command('Check', 1, 2, rank=1, block=later, budget=1),
        command('Plan', 2, 3),
        command('Publish', 2, 3, owner=[2, 3], budget=1),
        dict(op='seedAudit', checkpoint=1),
        receive(t1 + 1, 3, 3),
        dict(op='seedAudit', checkpoint=1),
    ], t1


def _clock_check(rows, frame, entry, t1):
    positive = rows['clock-positive']
    expected = [('checked', 0), ('pending', 1), ('timeDeferred', 1), ('duplicate', 1),
                ('checked', 1), ('checked', 1), ('published', 1)]
    for row, pair in zip(positive[1:8], expected, strict=True):
        require((row['status'], row['rank']) == pair, 'invalid boundary positive')
    require(positive[3]['failure'] == {'stage': 'prepare', 'reason': 'local-future'},
            'boundary refusal did not reach local-future validation')
    require(all('failure' not in row for row in chain(positive[1:3], positive[4:8])),
            'unexpected failure on boundary positive')
    incumbent = positive[1]['state']
    require([(r['generation'], r['revision']) for r in positive[1:8]] ==
            [(0, 0), (0, 1), (1, 2), (1, 2), (2, 3), (2, 3), (3, 3)] and
            all(r['state'] == incumbent for r in positive[2:7]),
            'boundary retry changed the incumbent or operation scope')
    published = positive[7]
    require(published['height'] == 1 and published['tip'] == entry['tip'] and
            positive[5]['checked'][0]['tip'] == entry['tip'],
            'boundary positive did not publish the original checked child')
    audit = positive[8]
    require(audit['height'] == 1 and audit['tip'] == published['tip'] and
            len(audit['entries']) == 1 and
            audit['entries'][0]['sourceHex'] == frame['request']['sourceHex'] and
            audit['entries'][0]['receivedAt'] == t1,
            'boundary positive lost exact successful timing provenance')
    require(published['checked'][0]['rank'] == published['checked'][0]['cut'] == 1 and
            identical(positive[9], dict(published, status='duplicate', progress=0,
                                        **sessions.empty_report_evidence())) and identical(positive[10], audit),
            'duplicate changed a published occurrence or its first rank')

    for name, n in CLOCK_CASES.items():
        mutant = rows[name]
        expected = positive[:n]
        if name == 'shift-attempt-clock':
            # The changed observation is visible in the mandatory check and
            # publication attempts before the final audit observes it.
            for index in (5, 7):
                row = positive[index]
                attempts = row['attempts']
                attempt = attempts[0]
                require(attempt['kind'] == 'attempt' and attempt['receivedAt'] == t1,
                        'boundary positive lost the accepted attempt time')
                expected = sessions.RowOverlay(
                    expected, index, dict(row, attempts=[dict(attempt, receivedAt=t1 + 1), *attempts[1:]]))
        elif name == 'rewrite-accepted-clock':
            # Rewriting the published edge first shortens its cut against
            # the unmodified checked path. The next audit exposes the time.
            duplicate = expected[-1]
            leaf, root = duplicate['checked']
            expected = sessions.RowOverlay(expected, -1, dict(duplicate, checked=[dict(leaf, cut=0), root]))
        require(sessions.same_rows(mutant[:-1], expected), name + ': unrelated divergence before challenge')
        row = mutant[-1]
        if name == 'freeze-clock':
            require(row['status'] == 'timeDeferred' and row['rank'] == 1 and
                    row['failure'] == {'stage': 'prepare', 'reason': 'local-future'},
                    name + ': did not revalidate at the frozen clock')
        elif name == 'retry-new-rank':
            require((row['status'], row['rank']) == ('pending', 2),
                    name + ': retry did not acquire a fresh rank')
        elif name in ('clock-as-rejection', 'coupled-clock-status'):
            require((row['status'], row['rank']) == ('rejected', 1) and
                    row['failure'] == {'stage': 'prepare', 'reason': 'local-future'},
                    name + ': wrong local-clock classification')
        else:
            require(identical(row, dict(audit, entries=[dict(audit['entries'][0], receivedAt=t1 + 1)])),
                    name + ': accepted clock was not rewritten')


def _check(rows, entries):
    initial = rows['positive'][0]
    expected = [('checked', 0), ('pending', 1), ('checked', 1), ('checked', 1), ('pending', 2),
                ('stale', 1), ('checked', 2), ('checked', 2), ('blocked', 2)]
    for row, (status, rank) in zip(rows['positive'][1:], expected, strict=True):
        require((row['status'], row['rank']) == (status, rank) and row['state'] == initial['state'],
                'invalid unmutated control')
    require(rows['positive'][-1]['progress'] == 1, 'positive failure did not reach second edge')
    diagnoses = {'drop-heaviest': ('checked', 0), 'require-audit': ('empty', None),
                 'trust-old-plan': ('published', 1), 'partial-switch': ('blocked', 2)}
    for name, (_, _, k) in CASES.items():
        if name in CLOCK_CASES:
            continue
        row = rows[name][-1]
        require(sessions.same_rows(rows[name][:-1], rows['positive'][:k]),
                name + ': unrelated divergence before challenge')
        require((row['status'], row['rank']) == diagnoses[name], name + ': wrong diagnostic')
        if name in ('trust-old-plan', 'partial-switch'):
            require(row['height'] == 1 and row['tip'] == entries[0]['tip'] and row['state'] != initial['state'] and
                    row['state']['snapshot'][0]['state']['tip'] == entries[0]['tip'], name + ': wrong exposed child')
        else:
            require(row['state'] == initial['state'], name + ': mutation changed published state')


def exercise(root, output, deps, *, issue):
    init, frames, entries = prepare(output / 'inputs')
    commands = _commands(init, frames)
    clock_commands, t1 = _clock_commands(init, frames)
    directory = output / 'actor-mutants'
    graph = Closure(root, [ACTOR], None)
    sources = {module: (root / 'lean' / module_path(module)).read_bytes() for module in (EXEC, SPEC)}
    mutations = {
        'freeze-clock': {EXEC: [('  return (⟨parent.path, s.current.generation⟩, attempt)',
                                 '  return (⟨parent.path, s.current.generation⟩, { attempt with source := n.source })')]},
        'retry-new-rank': {EXEC: [('  | some rank => (s, rank)',
                                    '  | some _ =>\n'
                                    '    let rank := s.notices.length + 1\n'
                                    '    ({ s with revision := s.revision + 1, notices := (rank,n) :: s.notices }, rank)')]},
        'clock-as-rejection': {EXEC: [('  | .prepare (.prepare .localFuture) => .timeDeferred',
                                       '  | .prepare (.prepare .localFuture) => .rejected')]},
        'shift-attempt-clock': {EXEC: [('  return (⟨parent.path, s.current.generation⟩, attempt)',
                                       '  let candidate := if n.source.receivedAt < attempt.source.receivedAt then\n'
                                       '    { attempt with source := { attempt.source with receivedAt := attempt.source.receivedAt + 1 } }\n'
                                       '    else attempt\n'
                                       '  return (⟨parent.path, s.current.generation⟩, candidate)')]},
        'rewrite-accepted-clock': {EXEC: [('  | some rank => (s, rank)',
                                          '  | some rank =>\n'
                                          '    let records := s.current.active.records.map fun e =>\n'
                                          '      if e.source.raw = n.source.raw then { e with source := n.source } else e\n'
                                          '    let active := { s.current.active with records }\n'
                                          '    ({ s with current := { s.current with active } }, rank)')]},
        'coupled-clock-status': {
            SPEC: [('def RetryableHeader (error : RuleError) : Prop := error = .localFuture',
                    'def RetryableHeader (_error : RuleError) : Prop := False')],
            EXEC: [('  | .prepare (.prepare .localFuture) => .timeDeferred',
                    '  | .prepare (.prepare .localFuture) => .rejected')],
        },
    }
    lean = deps['lean']['path']
    report, rows = {}, {}
    if issue:
        directory.mkdir()
    else:
        saved = load(directory / 'builds.json')
    cases = [('positive', (None, None, len(commands))),
             ('clock-positive', (None, None, len(clock_commands))), *CASES.items()]
    for name, (old, new, n) in cases:
        launch = directory / name
        clock = name == 'clock-positive' or name in CLOCK_CASES
        requests = clock_commands if clock else commands
        changes = mutations.get(name, {})
        if old is not None:
            changes = {EXEC: [(old, new)]}
        changed = {module: transform(sources[module], edits) for module, edits in changes.items()}
        affected = graph.affected(list(changes) or [EXEC], [ACTOR])
        if issue:
            with tempfile.TemporaryDirectory(prefix='work-actor-') as tmp:
                base = Path(tmp).resolve()
                env = {k: v for k, v in os.environ.items() if k not in ('LEAN_SYSROOT', 'LEAN_SRC_PATH')}
                env['LEAN_PATH'] = str(base)
                for module in graph.order:
                    rel = module_path(module)
                    (base / rel).parent.mkdir(parents=True, exist_ok=True)
                    if module in affected:
                        data = changed[module] if module in changed else graph.source_files[module].read_bytes()
                        (base / rel).write_bytes(data)
                    else:
                        for path in module_files(rel.with_suffix('.olean')).values():
                            shutil.copyfile(root / 'lean/.lake/build/lib/lean' / path, base / path)
                            require(digest(base / path) == deps['companions'][str(path)], 'foreign reused module')
                built = {}
                for module in affected[:-1]:
                    src = base / module_path(module)
                    cmd = [lean, '-R', str(base), '-o', str(src.with_suffix('.olean')), str(src)]
                    compiled = subprocess.run(cmd, cwd=root / 'lean', env=env, capture_output=True, timeout=180)
                    log = directory / f'{name}-{module}.log'
                    log.write_bytes(compiled.stdout + compiled.stderr)
                    require(compiled.returncode == 0, 'actor mutant failed compilation: ' + str(log))
                    built[module] = {str(rel): digest(base / rel) for rel in module_files(module_path(module).with_suffix('.olean')).values()}
                rows[name] = sessions.run(root, [lean, '-R', base, '--run', base / module_path(ACTOR)],
                                          launch, 'native', init, requests[:n], env)
        else:
            rows[name] = sessions.consume(launch, 'native', init, requests[:n])
            built = saved[name]['built']
        argv = load(launch / 'launch.json')['argv']
        base = Path(argv[2])
        require(argv == [lean, '-R', str(base), '--run', str(base / module_path(ACTOR)),
                         *(item['path'] for item in deps['programs'][1:4]),
                         str(Path(deps['output']) / 'actor-mutants' / name / 'initialize.jsonl'), 'native'],
                'foreign actor launch')
        require(set(built) == set(affected[:-1]), 'missing rebuilt modules')
        for module, roles in built.items():
            require(set(roles) == set(map(str, module_files(module_path(module).with_suffix('.olean')).values())) and
                    all(len(value) == 64 for value in roles.values()), 'partial actor companion group')
        report[name] = dict(changed=sha256(changed.get(EXEC, sources[EXEC])).hexdigest(),
                            sources={m: sha256(data).hexdigest() for m, data in changed.items()},
                            built=built, steps=n,
                            logs={m: digest(directory / f'{name}-{m}.log') for m in affected[:-1]})
    _check(rows, entries)
    _clock_check(rows, frames[0], entries[0], t1)
    if issue:
        (directory / 'builds.json').write_bytes(sessions.encode(report))
    else:
        require(saved == report, 'changed actor build receipt')
    return report
