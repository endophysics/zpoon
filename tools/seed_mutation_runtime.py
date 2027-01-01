"""Original-byte retained-actor controls for the seed mutation campaign."""
from pathlib import Path

import branch_sessions
from historical_mutants import NU7
import seed_histories
import seed_reference
from review_transport import require

INSTALLATION, = (operator for operator in NU7 if operator.name == 'nu7-seed-double-credit')
INSTALL_EDIT, = INSTALLATION.edits
ACCOUNTING = INSTALL_EDIT.path.removesuffix('.lean').replace('/', '.')
EXEC = 'Zcash.Chain.Historical.SeedExec'
PROBE = 'Zcash.Runtime.Historical.BranchProbe'
ACTOR = 'Zcash.Runtime.Historical.BranchMain'
_ACTOR_STATE = '  incomplete : Option Delivery := none\n'
_AUDIT_REPLY = ('        return ← present svc.sink ref actor (outcome "ok" 0 false) width '
                '(body := pure (auditFields c k (Seed.audit c k).2))\n')
_PRESENT_AUDIT = ('        return ← present svc.sink ref updated (outcome "ok" 0 false) width '
                  '(body := pure (auditFields c k report))\n')
_RESULT_STATUS = '    let status := if result.failure.isNone then "ok" else "refused"\n'
MUTANTS = {
    'unconditional-backing': (EXEC,
        'eligible c k && decide (seed c ≤ checkpointLoss)',
        'eligible c k && (decide (seed c ≤ checkpointLoss) || decide (0 < credit))'),
    'audit-credit-double-report': (EXEC,
        'let credit := storedNsmSeedCredit c s.height',
        'let credit := 2 * storedNsmSeedCredit c s.height'),
    INSTALLATION.name: (ACCOUNTING, INSTALL_EDIT),
    'wrong-parent-at-coincidence': (ACCOUNTING,
        '              (nsmLogicalParentReserve consensus height parentReserve)\n',
        '              (if nsmReissuanceActive rules consensus height then parentReserve\n'
        '               else nsmLogicalParentReserve consensus height parentReserve)\n'),
    'height-only-reuse': (PROBE, (
        (_ACTOR_STATE, _ACTOR_STATE + '  heightCache : List (Nat × Seed.Report) := []\n'),
        (_AUDIT_REPLY,
         '        let report := (Seed.audit c k).2\n'
         '        let height := c.active.state.height\n'
         '        let (updated, report) := match actor.heightCache.find? (fun row => row.1 == height) with\n'
         '          | none => ({actor with heightCache := (height, report) :: actor.heightCache}, report)\n'
         '          | some (_, saved) => (actor, {report with\n'
         '              checkpointLoss := saved.checkpointLoss\n'
         '              backed := saved.backed\n'
         '              exact := saved.exact})\n' + _PRESENT_AUDIT))),
    'global-accumulator': (PROBE, (
        (_ACTOR_STATE, _ACTOR_STATE + '  leakedLoss : Int := 0\n'),
        (_AUDIT_REPLY,
         '        let report := (Seed.audit c k).2\n'
         '        let leakedLoss := max actor.leakedLoss report.lossTotal\n'
         '        let updated := {actor with leakedLoss}\n'
         '        let report := {report with lossTotal := leakedLoss}\n' + _PRESENT_AUDIT))),
    'audit-rejection': (PROBE, _RESULT_STATUS,
        '    let (result, committed) := if committed && result.published.active.state.height > 0 &&\n'
        '        !(Seed.inspect result.published.active (result.published.active.state.height - 1)).backed then\n'
        '      ({result with published := rollback c result.published, failure := some .unavailable}, false)\n'
        '    else (result, committed)\n' + _RESULT_STATUS),
}


def _audit(k):
    return {'op': 'seedAudit', 'checkpoint': k}


def _advance(frame, generation):
    return dict(op='advance', blocks=[frame], generation=generation, observe=False)


def scenarios(inputs, name):
    init, frames, entries = seed_histories.prepare(inputs)
    if name == 'unconditional-backing':
        short, rebound = seed_histories.research(init, frames[:480], 20002)
        return [('history', short, seed_histories.forward(short, rebound, {479: [279], 480: [279]}), entries)]
    if name == 'audit-rejection':
        zero, zero_frames = seed_histories.research(init, frames[:1], 0)
        return [('positive', zero, [_audit(0), _advance(zero_frames[0], 0), _audit(0)], entries),
                ('negative', init, [_audit(0), _advance(frames[0], 0), _audit(0)], entries)]
    if name == 'height-only-reuse':
        from copy import deepcopy
        sibling, alternative = seed_histories.alternate_h279(inputs, init, frames)
        require(entries[278]['loss'] == 1 and alternative[278]['loss'] == 0 and
                alternative[278]['claim'] == entries[278]['totalSubsidy'] == 625000000,
                'wrong same-height changed-loss sibling')
        alternative[278]['issued'] = 280
        restored = deepcopy(entries)
        restored[278]['issued'] = 281
        commands = seed_histories.forward(init, frames[:279], {279: [279]})
        commands += [dict(op='switch', generation=279, blocks=[sibling], undo=[279], observe=False),
                     _audit(279),
                     dict(op='switch', generation=280, blocks=[frames[278]], undo=[280], observe=False),
                     _audit(279)]
        return [('history', init, commands, (entries, alternative, restored))]
    if name == 'audit-credit-double-report':
        return [('history', init, seed_histories.forward(init, frames[:480], {279: [279], 480: [279]}), entries)]
    if name == 'nu7-seed-double-credit':
        commands = seed_histories.forward(init, frames[:479], {479: [279]})
        commands[-2]['observe'] = True
        for height in (480, 481):
            commands += [dict(_advance(frames[height - 1], height - 1), observe=True), _audit(279)]
        return [('history', init, commands, entries)]
    if name == 'wrong-parent-at-coincidence':
        profile, valid, invalid, inventory = seed_histories.coincident(inputs, init, frames)
        require(profile['consensus']['nu7']['nsmReissuanceHeight'] == 480 and
                inventory[479]['totalSubsidy'] - seed_histories._scheduled_for(profile, 480) == 17 and
                inventory[479]['loss'] == 0,
                'coincidence control lacks independently expected reissuance')
        prefix = seed_histories.forward(profile, valid[:479], {479: [279]})
        return [(label, profile, prefix + [_advance(candidate, 479)], inventory)
                for label, candidate in (('old', invalid), ('good', valid[479]))]
    if name == 'global-accumulator':
        zero, zero_frames = seed_histories.research(init, frames[:101], 0)
        commands = seed_histories.forward(zero, zero_frames[:101], {101: [101]})
        commands += [dict(op='detach', generation=101, blocks=[], undo=[101], observe=False),
                     _audit(100), _advance(zero_frames[100], 102), _audit(101)]
        return [('history', zero, commands, entries)]
    raise ValueError('unknown actor mutation')


def _audit_is(actual, expected, **changes):
    seed_reference.compare(actual, {**expected, **changes})


def outcomes(name, session, init, entries, rows, mutant):
    expected = seed_reference.expected
    if name == 'unconditional-backing':
        require(len(rows) == 483 and all(r['status'] == 'ok' for r in rows[1:480]) and
                rows[481]['status'] == 'ok', 'one-short activation refused')
        _audit_is(rows[480], expected(init, entries, 479, 279))
        _audit_is(rows[482], expected(init, entries, 480, 279), backed=mutant)
        return
    if name == 'audit-rejection':
        require(len(rows) == 4, 'wrong genesis session length')
        _audit_is(rows[1], expected(init, entries, 0, 0))
        rejected = session == 'negative' and mutant
        height = 0 if rejected else 1
        result = rows[2]
        require(result['height'] == height and result['generation'] == 1 and result['progress'] == 1,
                'wrong publication result or retired generation')
        if rejected:
            require(result['status'] == 'refused' and result['code'] == 'unavailable' and
                    result['publication'] is None, 'expected audit rejection before publication')
        else:
            require(result['status'] == 'ok' and result['publication'] is not None,
                    'healthy original-byte continuation failed')
        _audit_is(rows[3], expected(init, entries, height, 0, generation=1))
        return
    if name == 'height-only-reuse':
        original, alternative, restored = entries
        require(len(rows) == 285 and all(r['status'] == 'ok' for r in rows[1:280]) and
                rows[281]['status'] == 'ok' and rows[283]['status'] == 'ok',
                'same-height branch switch did not succeed')
        _audit_is(rows[280], expected(init, original, 279, 279))
        value = expected(init, alternative, 279, 279, generation=280)
        if mutant:
            _audit_is(rows[282], value, checkpointLoss=20001, backed=True, exact=True)
        else:
            _audit_is(rows[282], value)
        _audit_is(rows[284], expected(init, restored, 279, 279, generation=281))
        return
    if name == 'audit-credit-double-report':
        require(len(rows) == 483 and all(r['status'] == 'ok' for r in rows[1:280]) and
                all(r['status'] == 'ok' for r in rows[281:482]), 'activation history refused')
        _audit_is(rows[280], expected(init, entries, 279, 279))
        value = expected(init, entries, 480, 279)
        if mutant:
            _audit_is(rows[482], value, credit=40002, storedBound=False, logicalBound=False)
        else:
            _audit_is(rows[482], value)
        return
    if name == 'nu7-seed-double-credit':
        require(len(rows) == 485 and all(r['status'] == 'ok' for r in rows[1:480]) and
                rows[481]['status'] == rows[483]['status'] == 'ok',
                'double-credit activation or continuation refused')
        _audit_is(rows[480], expected(init, entries, 479, 279))
        seed_reference.boundary_ledger(rows[479]['state'], rows[480])
        for index, height in ((482, 480), (484, 481)):
            value = expected(init, entries, height, 279)
            excess = 20001 if mutant else 0
            value.update(stored=value['stored'] + excess, logical=value['logical'] + excess)
            _audit_is(rows[index], value)
            seed_reference.boundary_ledger(rows[index - 1]['state'], rows[index], excess=excess)
        return
    if name == 'wrong-parent-at-coincidence':
        require(len(rows) == 482 and all(r['status'] == 'ok' for r in rows[1:480]),
                'coincidence healthy prefix refused')
        _audit_is(rows[480], expected(init, entries, 479, 279))
        accepted = mutant if session == 'old' else not mutant
        final = rows[481]
        if accepted:
            require(final['status'] == 'ok' and final['height'] == 480 and final['generation'] == 480,
                    'coincidence candidate unexpectedly refused')
        else:
            require(final['status'] == 'refused' and final['code'] == 'prepare' and
                    final['height'] == 479 and final['generation'] == 480,
                    'coincidence candidate did not reach preparation refusal')
        return
    if name == 'global-accumulator':
        require(len(rows) == 107 and all(r['status'] == 'ok' for r in rows[1:102]) and
                rows[103]['status'] == 'ok' and rows[105]['status'] == 'ok',
                'detach/reapply controls refused')
        _audit_is(rows[102], expected(init, entries, 101, 101))
        _audit_is(rows[104], expected(init, entries, 100, 100, generation=102),
                  lossTotal=10000 if mutant else 0)
        last = expected(init, entries, 101, 101, generation=103)
        last['entries'][-1] = {**last['entries'][-1], 'issued': 103}
        _audit_is(rows[106], last)
        return
    raise ValueError('unknown actor mutation')


def compare_installation(baseline, mutant):
    """Compare complete observed states, allowing only the duplicate reserve."""
    require(baseline[479]['state'] == mutant[479]['state'], 'pre-activation state differs')
    for index in (481, 483):
        normal = baseline[index]['state']
        changed = mutant[index]['state']
        begin, *pages = normal['snapshot']
        header = dict(begin, storedNsmValueBalance=40002, state=dict(begin['state'], nsmValueBalance=40002))
        require(normal['nsmRaw'] == 20001 and changed == dict(normal, nsmRaw=40002, snapshot=[header, *pages]),
                'expected only duplicate reserve installation in complete state')


def run_session(root, output, closure, directory, env, mode, init, commands):
    return branch_sessions.run(root, [closure.lean, '-R', directory, '--run',
                                      directory / closure.relative(ACTOR)],
                               output, mode, init, commands, env=env)


def consume_session(output, mode, init, commands, overlay, report):
    rows = branch_sessions.consume(output, mode, init, commands)
    from review_transport import load
    launch = load(output / 'launch.json')
    argv = launch['argv']
    issued = Path(report['issuedOutput'])
    expected_overlay = issued / ('pristine/lean' if overlay == 'lean' else overlay)
    require(len(argv) == 10 and argv[0] == report['compilerPath'] and argv[1] == '-R' and
            Path(argv[2]) == expected_overlay and argv[3] == '--run' and
            Path(argv[4]) == expected_overlay / (ACTOR.replace('.', '/') + '.lean') and
            argv[5:8] == report['providerPaths'] and
            [Path(x).name for x in argv[5:8]] ==
            ['sha256-batch', 'blake2b256-batch', 'historical-canopy-reference'] and
            Path(argv[8]) == issued / output.name / 'initialize.jsonl', 'foreign actor launch')
    return rows
