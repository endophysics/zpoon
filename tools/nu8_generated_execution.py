"""Broader lanes of the generated campaign, using the same live and retained readers."""
from collections import Counter
from functools import partial

from nu8_acceptance_exact import exact
import nu8_acceptance_identity as files
import nu8_acceptance_trees as runtime
import nu8_generated_acceptance as acceptance
import nu8_generated_campaign as campaign
import nu8_generated_curated as curated
import nu8_generated_forks as forks
import nu8_generated_matrix as matrix
import nu8_generated_reduction as reduction
import nu8_generated_reference as reference
import nu8_parallel_history as parallel
import nu8_transition_queries as queries
from nu8_reports import logical_file
from observations import canonical_hash
from review_transport import digest, load, require


def primitives(run, lanes):
    """Obtain only missing Pedersen/Sinsemilla relations, before either endpoint."""
    path = run.out / 'primitives.json'
    prior = runtime.transcript(run.inputs)
    supplement = load(run.inputs / queries.SUPPLEMENT)
    exact(supplement['binding']['retainedSha256'], canonical_hash(prior), 'primitive origin')
    seed = prior + supplement['answers']
    provider = run.ids['native']
    answers = [] if run.programs else load(path)['answers']
    with queries._Compressions(seed, answers, run.programs['native'] if run.programs else None) as oracle:
        plans = {}
        for lane in lanes:
            boot = reference._boot(run.inputs, lane)
            plan = queries.Plan(run.inputs, reference._lane(lane), oracle, boot=boot)
            plans[lane['id']] = canonical_hash(plan.summary)
        exact(list(oracle.used), list(oracle._values), 'unconsumed or reordered primitive')
        answers = oracle.export()[len(seed):]
    receipt = {'provider':provider, 'retained':canonical_hash(seed), 'queries':plans, 'answers':answers}
    if run.programs:
        files.dump(path, receipt)
    else:
        exact(load(path), receipt, 'independent compression inventory')
    return supplement['answers'] + answers


def _modes(mode):
    backend, _, width = mode.partition('-')
    return backend, int(width) if width else None


def _diagnostic(run, side, stage, error):
    if isinstance(error, reduction.ObservationFailure):
        return error.detail
    detail = reduction.diagnostic(side, error)
    reason = detail['reason'].replace(str(run.out), '<output>').replace(str(run.inputs), '<inputs>')
    return dict(detail, stage=stage, reason=reason[:1024])


def capture(run, dest, side, action):
    """A capture cannot be resumed. Replay consumes its stop receipt, never the action."""
    stop = dest / 'interruption.json'
    complete = dest / ('run.json' if side in ('zebra', 'selector') else 'result.json')
    if run.programs is not None:
        try:
            campaign.timed(run.out, str(dest.relative_to(run.out)), run.record['jobs'], action)
        except reduction.OBSERVATION_ERRORS as error:
            if complete.exists():
                raise
            detail = _diagnostic(run, side, 'capture', error)
            files.dump(stop, detail)
            raise reduction.ObservationFailure(detail) from error
    elif stop.is_file():
        require(not complete.exists(), 'both interruption and completion receipts')
        detail = load(stop)
        exact(set(detail), {'side', 'stage', 'classification', 'reason', 'type'}, 'capture interruption fields')
        exact([detail['side'], detail['stage']], [side, 'capture'], 'interrupted side')
        require(detail['classification'] in ('operational', 'unsupported', 'harness')
                and isinstance(detail['reason'], str) and len(detail['reason']) <= 1024, 'interrupted outcome')
        raise reduction.ObservationFailure(detail)


def _pair(folder, lane, key, width):
    if not width:
        return acceptance.compare(folder/'native', folder/key, lane)
    paired = parallel._pair(lane, folder/'native', folder/key, width)
    schedules = [r['schedule'] for row in paired for r in row['attempts'] if 'schedule' in r]
    peak = max((r['maxLive'] for r in schedules), default=0)
    require(peak >= min(width, 2), key + ' missing isolated or concurrent work')
    return {'steps':paired, 'peakOverlappingTasks':peak}


def _session(run, transcript, label, lane, *, serial_only=False):
    folder = run.out / 'sessions' / label
    modes = ('native',) if serial_only else lane['modes']
    sides = ('native', 'zebra', *modes[1:])
    diagnostics, unavailable, results = [], {}, {}
    # All streams are independent fresh processes. No semantic comparison
    # (including the serial baseline) may prevent another process from starting.
    for key in sides:
        dest = folder / key
        mode, width = _modes(key)
        if run.programs is not None:
            dest.mkdir(parents=True)
        if key == 'zebra':
            action = partial(reference.run, run.inputs, lane, run.programs, dest, transcript=transcript)
        else:
            action = partial(acceptance.run, run.inputs, lane, run.programs, mode, dest, workers=width)
        try:
            capture(run, dest, key, action)
        except reduction.ObservationFailure as error:
            diagnostics.append(error.detail)
            unavailable[key] = 'capture interrupted'

    available = reduction.available(folder, lane, sides=sides)
    frame = None

    def at_frame(index):
        nonlocal frame
        frame = index

    for key in sides:
        entry = available[key]
        if key in unavailable:
            entry['status'] = 'partial'
            continue
        required = ('command.json', 'stdout.jsonl', 'stderr.log' if key == 'zebra' else 'stderr')
        if entry['status'] != 'complete' or entry['unobserved'] or not all(p in entry['members'] for p in required):
            if entry['status'] == 'complete':
                entry['status'] = 'partial'
            diagnostics.append(_diagnostic(run, key, 'capture', FileNotFoundError('missing receipt or frames')))
            unavailable[key] = 'incomplete capture'
            continue
        if key == 'zebra' and 'native' not in results:
            unavailable[key] = 'Commit comparison requires a checked native baseline'
            continue
        mode, width = _modes(key)
        frame = None
        try:
            if key == 'zebra':
                results[key] = reference.check(run.inputs, lane, run.ids, folder/key, folder/'native',
                                               transcript=transcript, at_frame=at_frame)
                continue
            compared = acceptance.check(run.inputs, lane, run.ids, mode, folder/key, workers=width,
                                        transcript=transcript, at_frame=at_frame)
            if key == 'native':
                results[key] = compared
            elif 'native' not in results:
                results[key] = {'standalone':compared}
                unavailable[key] = 'pairing requires a checked native baseline'
            else:
                exact(compared, results['native'], key + ' reached semantic trajectory')
                results[key] = _pair(folder, lane, key, width)
        except reduction.OBSERVATION_ERRORS as error:
            detail = _diagnostic(run, key, 'comparison', error)
            if frame is not None:
                detail['frame'] = frame
                if frame:
                    step = lane['steps'][frame - 1]
                    detail.update({k:step[k] for k in ('case', 'rawSha256', 'parent')})
            diagnostics.append(detail)
            unavailable[key] = 'comparison failed'
    if diagnostics:
        sources = [{k:step[k] for k in ('case', 'rawSha256', 'parent')} for step in lane['steps']]
        detail = dict(diagnostics[0], lane=label, profile=lane['profile'], inputs=sources,
                      diagnostics=diagnostics, availability=available, comparisons=results, unavailable=unavailable)
        raise reduction.ObservationFailure(detail)
    return results


def _checked_lane(run, transcript, label, lane):
    try:
        return _session(run, transcript, label, lane)
    except reduction.ObservationFailure as error:
        # A plain value crosses the process boundary, not a worker traceback.
        return error.detail


def _originals(plan):
    result = {}
    for lane in plan['lanes']:
        for s in lane['steps']:
            raw = bytes.fromhex(s['frame']['sourceHex'])
            exact(result.setdefault(s['case'], raw), raw, 'same named original')
    return result


def accepted(folder, lanes):
    states = {}
    for lane in lanes:
        for i, step in enumerate(lane['steps'], 1):
            if step['expect']['status'] == 'ok':
                observed = logical_file(folder / lane['id'] / 'native' / f'{i}.json')['observed']
                exact(states.setdefault(step['case'], observed), observed, 'shared branch predecessor')
    return states


def selection(run, folder, originals, extra, variant, states, programs, ids):
    if run.programs is not None:
        folder.mkdir(parents=True)
    action = partial(forks.run, run.inputs, originals, programs, folder, extra, variant)
    position = {}

    def at_command(mode, command):
        position.update(mode=mode, command=command)

    try:
        capture(run, folder, 'selector', action)
        return forks.check(run.inputs, originals, ids, folder, extra, variant, states, at_command=at_command)
    except reduction.OBSERVATION_ERRORS as error:
        detail = dict(_diagnostic(run, 'selector', 'comparison', error), **position)
        availability = {}
        for mode in forks._modes(variant):
            path = folder / mode
            complete = all((path/name).is_file() for name in ('receipt.json', 'requests.jsonl', 'replies.jsonl'))
            status = 'complete' if complete else 'partial' if path.is_dir() else 'unexecuted'
            availability[mode] = {'status':status}
        raise reduction.ObservationFailure(dict(detail, lane='selection', variant=variant,
                                               diagnostics=[detail], availability=availability, comparisons={},
                                               unavailable={'selector':detail['stage'] + ' failed'})) from error


def distribution(plan, sessions, selector):
    exact(list(sessions), list(matrix.MODES), 'required broader family roster')
    counts, formats, roles = Counter(), Counter(), Counter()
    transparent, bundles, calls = Counter(), Counter(), Counter()
    signatures, interactions = {}, []
    for lane in plan['lanes']:
        name = lane['id']
        session = sessions[name]
        exact(set(session), {*matrix.MODES[name], 'zebra'}, 'unexecuted broader mode')
        steps = session['native']['steps']
        rows = [s for s in steps if s['case'] not in matrix.ANCESTORS]
        exact([s['case'] for s in rows], list(matrix.SUFFIXES[name]), 'equal-count substitution')
        exact([(s['case'],s['rawSha256'],s['status'],s['reason']) for s in steps],
              [(s['case'],s['rawSha256'],s['expect']['status'],s['expect']['reason']) for s in lane['steps']],
              'case ownership or declared outcome')
        exact([s['case'] for s in session['zebra']['steps']], [None, *[s['case'] for s in steps]],
              'missing independent Commit comparison')
        for row in rows:
            case, reached = row['case'], row['reached']
            counts[row['reason'] or row['status']] += 1
            formats.update(str(v) for v in reached['formats'])
            roles.update(f'{p}.{role}.{ok}' for _,p,role,_,ok in reached['shieldedRoles'])
            for tx in reached['transparent']:
                for direction in ('inputs', 'outputs'):
                    transparent.update(f"v{tx['format']}.{kind}.{direction}" for kind in tx[direction])
            for pool, values in reached['bundles'].items():
                bundles.update({pool+'.'+kind: total for kind, total in values.items()})
            for provider, verdicts in reached['counts'].items():
                calls.update({provider+'.'+kind: total for kind, total in verdicts.items()})
            signatures[case] = row['rawSha256']
            interactions.append(dict(case=case, activation=lane['activation'], formats=reached['formats'],
                                     status=row['status'], reason=row['reason'], stages=row['stages'],
                                     installedDeltas=reached['installedDeltas'], funding=reached['funding'],
                                     modes=lane['modes'], state=row['stateSha256']))
    require(len(set(signatures.values())) == len(signatures), 'duplicate family originals')
    require(counts['pqScript'] and counts['sigops'] and roles['orchard.binding.False'] == 2,
            'missing reached negative')
    require(selector['preactivation'] and selector['publication']['healthy']['published'], 'missing replacement')
    return {'distinctGenerated':len(signatures), 'replayedModernAncestors':list(matrix.ANCESTORS),
            'generatedAttemptsByOutcome':dict(counts), 'generatedTransactionsByVersion':dict(formats),
            'generatedShieldedCalls':dict(roles), 'shieldedConstruction':plan['shielded'],
            'decodedTransparent':dict(transparent), 'decodedShielded':dict(bundles),
            'verificationAndScriptSites':dict(calls), 'mixedConstruction':plan['signed'],
            'counting':'one per generated serial attempt, excluding repeated prefix, other modes and selector',
            'interactions':interactions, 'discarded':[], 'unexecuted':[], 'timeouts':[], 'blocked':plan['exclusions']}


def _failed(run, sessions, names, unexecuted):
    name = names[0]
    detail = sessions[name]
    # Only the two separately authenticated interventions have a reduction
    # predicate. A comparator exception alone never establishes a rule defect.
    failure = {'classification':detail['classification'], 'obligation':name,
               'observations':{k:v for k,v in detail.items() if k != 'comparisons'},
               'identity':run.owner, 'reduction':'unsupported', 'artificial':False}
    return {'status':'failed', 'failure':failure, 'failedLanes':names, 'sessions':sessions,
            'unexecuted':unexecuted}


def evaluate(run, plan, operation, budget, initial):
    originals = _originals(plan)
    try:
        extra = primitives(run, plan['lanes'])
    except reduction.OPERATIONAL as error:
        if run.programs is None:
            raise
        # The independent projection never became available. No complete
        # primitive transcript exists from which to reconstruct a lane.
        raise reduction.ObservationFailure(_diagnostic(run, 'native', 'primitives', error)) from error
    transcript = runtime.transcript(run.inputs) + extra
    if run.challenge:
        from nu8_generated_challenges import exercise
        require(run.challenge in matrix.TARGETS, 'not a broader challenge')
        invoke = partial(exercise, run, plan, originals, extra, transcript)
        lane = dict(plan['lanes'][0], variant='fault')
        if operation == 'run':
            try:
                experiment = invoke('original', lane)
            except reduction.OBSERVATION_ERRORS as error:
                detail = _diagnostic(run, run.challenge, 'comparison', error)
                return _failed(run, {run.challenge:detail}, [run.challenge], [])
            if experiment['failure'] is None:
                return _failed(run, {run.challenge:experiment['nonmatching']}, [run.challenge], [])
            return dict(experiment, status='challenge-detected', failedLanes=[run.challenge],
                        scope='controlled provider verdict; genuine validation and clean continuation')
        proposed = (plan['lanes'][1] if run.challenge == 'shielded' else lane)
        proposal = dict(proposed, variant='fault-reduced')
        result = reduction.reduce(dict(plan, lanes=[lane], reduction=[proposal]), initial, invoke, budget,
                                  progress=run.out/'report.json' if run.programs else None)
        result['inputManifest'] = digest(run.out / 'initial/manifest.json')
        return result
    require(operation == 'run', 'missing controlled failure predicate')
    lanes = {lane['id']:lane for lane in plan['lanes']}
    sessions = run._batch(partial(_checked_lane, run, transcript), lanes)
    failed = [name for name, result in sessions.items() if 'diagnostics' in result]
    pending = ['selection', 'distribution', 'controls', 'curated']
    if failed:
        return _failed(run, sessions, failed, pending)
    from nu8_generated_controls import broader
    completed = {}
    try:
        stage = pending.pop(0)
        states = accepted(run.out / 'sessions', (lanes['notes'], lanes['chain']))
        selector = selection(run, run.out/'forks', originals, extra, 'full', states, run.programs, run.ids)
        completed[stage] = selector
        stage = pending.pop(0)
        completed[stage] = distribution(plan, sessions, selector)
        stage = pending.pop(0)
        completed[stage] = broader(run, plan, sessions, selector, transcript)
        stage = pending.pop(0)
        completed[stage] = curated.check(run.inputs)
    except reduction.OBSERVATION_ERRORS as error:
        detail = _diagnostic(run, stage, 'comparison', error)
        if stage == 'selection':
            detail['inputs'] = [{k:s[k] for k in ('case', 'rawSha256', 'parent')}
                                for name in ('notes', 'chain') for s in lanes[name]['steps']]
        sessions[stage] = detail
        return dict(_failed(run, sessions, [stage], pending), **completed)
    return {'status':'passed', 'sessions':sessions, **completed, 'unexpectedDifferences':[],
            'scope':'fresh bounded branch histories and separate reconsumption of the prior transition matrix'}
