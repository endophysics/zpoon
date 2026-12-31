"""One semantic reader for fresh and retained generated NU8 sessions."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
import platform
import resource
import shutil
import time

from nu8_acceptance_exact import exact
import nu8_acceptance_identity as identity
import nu8_generated_acceptance as acceptance
import nu8_generated_controls as controls
import nu8_generated_curated as curated
import nu8_generated_evidence as evidence
import nu8_generated_matrix as matrix
import nu8_generated_recipe as grammar
import nu8_generated_reduction as reduction
import nu8_generated_reference as reference
import nu8_generated_selection as selection
from nu8_reports import canonical_sha, logical_file
from observations import canonical_hash
from review_transport import digest, load, require

MODES = ('native', 'local')


def sample():
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.monotonic(), time.process_time(), children.ru_utime + children.ru_stime


def timed(directory, label, concurrency, action, *args):
    print('executing', label, flush=True)
    before = sample()
    try:
        return action(*args)
    finally:
        elapsed = [a-b for a, b in zip(sample(), before)]
        row = dict(zip(('wallSeconds', 'selfCpuSeconds', 'reapedChildCpuSeconds'), elapsed))
        row.update(sample=label, host=platform.platform(), concurrency=concurrency, cache='fresh process; normal internal caches',
                   tracing='captured duplex streams', scope='session orchestration, not validator-only cost')
        with (directory / 'timing.jsonl').open('a') as log:
            print(json.dumps(row, sort_keys=True), file=log)


def distribution(plan, sessions):
    exact(list(sessions), [x['id'] for x in plan['lanes']], 'required sessions, in order')
    counts, statuses, versions, obligations = Counter(), Counter(), Counter(), Counter()
    generated = set()
    for lane in plan['lanes']:
        name = lane['id']
        data = sessions[name]
        exact(set(data), {'native', 'local', 'comparison', 'reference'}, 'missing backend or positive lane')
        exact(data['native'], data['local'], name + ' backend summaries')
        for step, row in zip(lane['steps'], data['native']['steps'], strict=True):
            exact(step['case'], row['case'], 'same-count substitution')
            statuses[row['status']] += 1
            if step['role'] == 'generated':
                exact(row['rawSha256'], step['rawSha256'], 'generated occurrence')
                generated.add(step['product'])
            if row['status'] == 'ok' and step['frame']:
                obligations[name] += 1
                raw = bytes.fromhex(step['frame']['sourceHex'])
                group = grammar.blocks.base.txs(raw)
                versions[','.join(str(int.from_bytes(tx[:4], 'little') & 0x7fffffff) for tx in group)] += 1
            for pool, outcomes in row['counts'].items():
                for outcome, n in outcomes.items():
                    counts[pool + '.' + outcome] += n
    exact(generated, set(grammar.FEATURES) - {'repair', 'repair-wrong'}, 'all discarded or incomplete generation')
    exact(set(obligations), set(sessions), 'missing positive native session')
    require(counts['pq.success'] > 0 and counts['pq.rejection'] > 0, 'missing native PQ polarity')
    return {'nativeOperations': dict(counts), 'outcomes': dict(statuses), 'installedVersions': dict(versions),
            'positiveBlocks': dict(obligations), 'generated': len(grammar.FEATURES), 'generatedProductsExecuted': sorted(generated),
            'reservedForReduction': ['repair', 'repair-wrong'], 'discarded': [],
            'blocked': {'fully_verified_configured_history': 'selected H0-105 checkpoint',
                        'referenceOperationalFault': 'no corresponding provider fault schedule',
                        'referenceSelection': 'no equivalent ZPOON publication/ticket API; Commit each sibling separately'},
            'pairedHistories': sum(x['control'] is None for x in plan['lanes']),
            'forkCommands': {k: len(v['commands']) for k, v in plan['forks'].items()}}


def events(out, lane, steps, *, source, contract, compiler):
    """Attribute each callback to its consuming attempt, never post-reply generation."""
    for i, (step, summary) in enumerate(zip(lane['steps'], steps, strict=True), 1):
        reply = logical_file(out / 'sessions' / lane['id'] / 'native' / f'{i}.json')
        common = dict(producer='nu8_acceptance', sourceSha256=source, contractDigest=contract,
                      compiler=compiler, backend='native', profile=lane['profile'], origin=lane['origin'],
                      case=step['case'], session=reply['session'], step=i,
                      rawSha256=summary['rawSha256'], parent=step['parent'])
        yield dict(common, stage='publication', publicationGeneration=reply['generation'],
                   site=lane['id'], ordinal=0, outcome=summary['status'])
        for attempt in reply['attempts']:
            if not (attempt.get('transparent') or attempt.get('shielded')):
                continue
            scope = attempt['scope']
            exact([scope['session'], scope['generation'], scope['fingerprint']],
                  [reply['session'], attempt['generation'], summary['rawSha256']], 'primitive attempt scope')
            head = dict(common, attemptGeneration=attempt['generation'])
            for key, sites in attempt.get('transparent', {}).items():
                for site in sites:
                    for ordinal, event in enumerate(site['events']):
                        yield dict(head, stage='transparent', site=[key, site['occurrence'], site['index']],
                                   ordinal=ordinal, outcome=event.get('accepted', event.get('result')))
            for job in attempt.get('shielded', []):
                occ = int(job['request']['scope']['ordinal'])
                pool = job['request']['pool']
                for ordinal, call in enumerate(job['response']['calls']):
                    yield dict(head, stage='shielded', site=[pool, occ, call['role'], call['index']],
                               ordinal=ordinal, outcome=call['accepted'])


class Campaign:
    def __init__(self, inputs, out, record, programs=None, *, generation=None, challenge=None):
        self.inputs, self.out, self.record, self.programs = inputs, out, record, programs
        self.ids = record['programs']
        self.owner = reduction.identity(record, challenge)
        self.generation = generation or load(out / 'products/generation.json')
        self.challenge = challenge

    def collect(self, lane, folder):
        # Never resume a failed stateful stream. An interruption receipt survives
        # transport even when the child produced no output before it died.
        sides = MODES if lane['control'] else (*MODES, 'zebra')
        for side in sides:
            path = folder / side
            path.mkdir(parents=True)
            runner, args = (reference, ()) if side == 'zebra' else (acceptance, (side,))
            try:
                timed(self.out, str(path.relative_to(self.out)), self.record['jobs'],
                      runner.run, self.inputs, lane, self.programs, *args, path)
            except reduction.OBSERVATION_ERRORS as exc:
                identity.dump(folder / 'interruption.json', reduction.diagnostic(side, exc))
                break

    def lane(self, label, lane, *, challenge=None):
        folder = self.out / 'sessions' / label
        if self.programs is not None:
            self.collect(lane, folder)
        stop = folder / 'interruption.json'
        failures = [load(stop)] if stop.is_file() else []
        available = reduction.available(folder, lane, failures[0]['side'] if failures else None)
        probe = reduction.Probe(lane, folder, self.generation, challenge) if lane['id'] == 'mixed' else None
        ordinary = probe if challenge is None else None
        results = {}

        def check(side, action, *args, **kwargs):
            try:
                results[side] = action(*args, **kwargs)
            except reduction.OBSERVATION_ERRORS as exc:
                failures.append(reduction.diagnostic(side, exc))

        for side, capture in available.items():
            if side == 'zebra' and lane['control']:
                results['reference'] = {'unavailable': 'operational injection, not a consensus disposition'}
            elif capture['status'] != 'complete':
                if not stop.is_file():
                    failures.append(reduction.diagnostic(side, FileNotFoundError('missing completion receipt')))
            elif side != 'zebra':
                check(side, acceptance.check, self.inputs, lane, self.ids, side, folder / side, adjudicate=ordinary)
        native = folder / 'native'
        if available['native']['status'] == 'complete':
            if available['local']['status'] == 'complete':
                check('comparison', acceptance.compare, native, folder / 'local', lane, adjudicate=ordinary)
            if not lane['control'] and available['zebra']['status'] == 'complete':
                check('reference', reference.check, self.inputs, lane, self.ids, folder / 'zebra', native,
                      observe=probe, adjudicate=ordinary)

        failure = None
        if probe and probe.violation and not failures:
            try:
                exact(set(results), {'native', 'local', 'comparison', 'reference'}, 'incomplete witness')
                failure = probe.describe(lane, self.owner, results)
            except reduction.OBSERVATION_ERRORS as exc:
                failures.append(reduction.diagnostic('target', exc))
        if failures and failure is None:
            detail = {'availability': available, 'diagnostics': failures}
            if probe and not stop.is_file():
                try:
                    detail['changedStage'] = probe.changed_stage()
                except reduction.OBSERVATION_ERRORS as exc:
                    failures.append(reduction.diagnostic('stage', exc))
            categories = {f['classification'] for f in failures}
            category = next(c for c in ('operational', 'unsupported', 'harness') if c in categories)
            failure = reduction.failure(lane, self.owner, category, detail)
        return {'comparisons': results, 'failure': failure}

    def fork(self, name, spec):
        folder = self.out / 'selection' / name
        recipe = spec['recipe']
        result = {}
        for mode in MODES:
            path = folder / mode
            if self.programs is not None:
                path.mkdir(parents=True)
                try:
                    result[mode] = timed(self.out, str(path.relative_to(self.out)), self.record['jobs'],
                                         selection.run, self.inputs, recipe, self.programs, mode, path)
                except reduction.OBSERVATION_ERRORS as exc:
                    identity.dump(folder / 'interruption.json', reduction.diagnostic(mode, exc))
            if (folder / 'interruption.json').is_file():
                return {'interruption': load(folder / 'interruption.json')}
            if self.programs is None:
                result[mode] = selection.check(self.inputs, recipe, self.ids, mode, path)
            first = logical_file(self.out / 'sessions/first' / mode / '3.json')['observed']
            second = logical_file(self.out / 'sessions/second' / mode / '1.json')['observed']
            result[mode]['acceptance'] = selection.crosscheck(path, recipe, first, second)
            result[mode]['states'] = {k: canonical_sha(v, lf=False) for k, v in result[mode]['states'].items()}
            exact(result[mode].pop('plan'), spec['commands'], name + ' selection recipe')
        result['comparison'] = selection.compare(folder / 'native', folder / 'local', recipe)
        return result

    def _events(self, lane, data):
        return events(self.out, lane, data['native']['steps'], source=self.owner['source'],
                      contract=self.record['contract'], compiler=self.record['lean'])

    def _run_challenge(self, plan):
        lane, = [s for s in plan['lanes'] if s['id'] == 'mixed']
        report = self.lane('mixed', lane, challenge=self.challenge)
        failure = report['failure']
        if failure is None:
            report['failure'] = reduction.failure(lane, self.owner, 'harness',
                {'reason': 'artificial distinction lost', 'challenge': self.challenge})
        detected = failure and failure['artificial'] and failure['obligation'] == self.challenge
        return dict(report, status='challenge-detected' if detected else 'failed', challenge=self.challenge,
                    events=list(self._events(lane, report['comparisons'])) if detected else [],
                    scope='mixed only; one artificial observer challenge, no changed production verdict')

    def _batch(self, run, specs):
        jobs = self.record['jobs'] if self.programs else 1
        if jobs == 1:
            return {k: run(k, v) for k, v in specs.items()}
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            tasks = {k: pool.submit(run, k, v) for k, v in specs.items()}
            return {name: task.result() for name, task in tasks.items()}

    def evaluate(self, plan, operation, budget, *, initial=None):
        if plan.get('grammar') == matrix.REVISION:
            import nu8_generated_execution as execution
            return execution.evaluate(self, plan, operation, budget, initial)
        require(self.challenge not in matrix.TARGETS, 'broader challenge requires broader products')
        if operation == 'reduce':
            result = reduction.reduce(plan, initial, lambda name, lane: self.lane(name, lane, challenge=self.challenge),
                                      budget, progress=self.out / 'report.json' if self.programs else None)
            result['inputManifest'] = digest(self.out / 'initial/manifest.json')
            return result
        if self.challenge is not None:
            return self._run_challenge(plan)
        outcomes = self._batch(self.lane, {s['id']: s for s in plan['lanes']})
        sessions = {name: outcome['comparisons'] for name, outcome in outcomes.items()}
        failures = {name: outcome['failure'] for name, outcome in outcomes.items() if outcome['failure']}
        if failures:
            first = next((f for f in failures.values() if f['classification'] == 'semantic'), next(iter(failures.values())))
            return {'status': 'failed', 'failedLanes': failures, 'failure': first, 'sessions': sessions,
                    'unexecuted': [*plan['forks'], 'controls', 'curated']}
        try:
            forks = self._batch(self.fork, plan['forks'])
            for name, result in forks.items():
                if 'interruption' in result:
                    return self._incomplete(sessions, name, result['interruption'])
            exact(sessions['cold']['native']['steps'][-1]['stateSha256'],
                  sessions['mixed']['native']['steps'][-1]['stateSha256'], 'cold continuation after detach/reapply')
            rows = [row for lane in plan['lanes'] for row in self._events(lane, sessions[lane['id']])]
            stats = distribution(plan, sessions)
            challenges = controls.controls(self.inputs, self.out, self.record, plan, sessions, distribution)
            core = curated.check(self.inputs)
        except reduction.OBSERVATION_ERRORS as exc:
            return self._incomplete(sessions, 'campaign', reduction.diagnostic('campaign', exc))
        coverage = {'generated': {s['id']: [x['case'] for x in s['steps'] if x['role'] == 'generated']
                                  for s in plan['lanes'] if not s['control']},
                    'retainedCurated': {s['lane']: s['origin'] for s in core['lanes']},
                    'componentOnly': core['components'], 'operational': ['late failure, stale and healthy retry'],
                    'unreached': [case for s in core['lanes'] for case in s['unreached']],
                    'blocked': stats['blocked']}
        return {'status': 'passed', 'distribution': stats, 'controls': challenges, 'sessions': sessions,
                'selection': forks, 'events': rows, 'curated': core, 'coverage': coverage, 'unexpectedDifferences': [],
                'scope': 'configured histories; checkpointed production comparison over a finite original-derived footprint'}

    def _incomplete(self, sessions, name, error):
        return {'status': 'failed', 'sessions': sessions, 'failedLanes': [name],
                'failure': {'classification': error['classification'], 'obligation': name,
                            'identity': self.owner, 'observations': error}}


def summary(result, operation, manifest):
    answer = {'manifest': manifest, 'status': result['status']}
    if result['status'] == 'reconsumed':
        answer['retainedChallenges'] = {k: v['last'] for k, v in result['retainedChallenges'].items()}
    elif operation == 'reduce':
        answer.update({k: result[k] for k in ('last', 'attempted', 'accepted', 'rejected', 'blocked', 'unattempted')})
        answer['sizes'] = {k: ((v['failure'] or {}).get('witness') or {}).get('size')
                           for k, v in result['experiments'].items()}
    elif result['status'] in ('failed', 'challenge-detected'):
        answer.update(classification=result['failure']['classification'], obligation=result['failure']['obligation'],
                      failedLanes=list(result.get('failedLanes', ['mixed'])))
    else:
        answer.update(distribution=result['distribution'], curatedLanes=len(result['curated']['lanes']))
    return answer


def _initial(folder, manifest, owner):
    """The original run is external by digest; its sealed report and plan are bound here."""
    require(manifest['operation'] == 'run' and manifest.get('reviewed') is None, 'expected a failed run capsule')
    exact(identity.info(folder / 'report.json'), manifest['files']['report.json'], 'failed report receipt')
    report = load(folder / 'report.json')
    failure = report.get('failure')
    require(report['status'] in ('failed', 'challenge-detected') and failure and
            failure['classification'] == 'semantic', 'no reducible semantic failure')
    exact(failure['identity'], owner, 'reducer changed producer, source or domain')
    exact(manifest['challenge'], failure['obligation'] if failure['artificial'] else None, 'challenge origin')
    return failure


def issue(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    stage = 'inputs'
    try:
        inputs = args.inputs.resolve(strict=True)
        plan, initial, challenge, products = _prepare(args, inputs, out)
        stage = 'build'
        programs, record = evidence.build(args, inputs, out)
        if initial:
            exact(initial, _reduction_input(out, record, challenge), 'failed session changed before reproduction')
        budget = getattr(args, 'budget', 0)
        stage = 'evaluation'
        run = Campaign(inputs, out, record, programs, challenge=challenge)
        result = run.evaluate(plan, args.operation, budget, initial=initial)
        # No outcome, even an already-classified failure, authorizes a seal
        # under changed identities or a different set of supplied originals.
        stage = 'integrity'
        exact(evidence.programs(programs), record['programs'], 'producer changed during campaign')
        exact(load(out / 'producer.json'), record, 'changed producer receipt')
        exact(load(out / 'plan.json'), plan, 'changed issued plan')
        exact(evidence.inventory(out / 'products'), products, 'changed generation inputs')
        evidence.validate(inputs, out, record)
        answer = summary(result, args.operation, None)
        reduction.checkpoint(out / 'report.json', result)
        answer['manifest'] = evidence.seal(out, args.operation, budget, challenge=challenge)
        return answer
    except Exception as error:
        # Preserve internal reducer checkpoints, including the last witness.
        # This boundary records an *unsealed* diagnostic and always propagates
        # the exception; it cannot turn a programming error into a verdict.
        path = out / 'report.json'
        report = load(path) if path.is_file() else {}
        report.pop('running', None)
        if isinstance(error, reduction.ObservationFailure):
            detail = error.detail
        else:
            internal = stage == 'evaluation' and not isinstance(error, evidence.ProducerChanged)
            detail = {'classification':'internal' if internal else 'integrity', 'stage':stage,
                      'type':type(error).__name__, 'reason':str(error)[:1024]}
        report.update(status='failed', sealed=False, failure=dict(detail, reduction='unsupported'))
        reduction.checkpoint(path, report)
        raise


def _prepare(args, inputs, out):
    initial = None
    if args.operation == 'reduce':
        source = args.failure.resolve(strict=True)
        manifest, initial = _load_failure(inputs, source, args.digest)
        folder = out / 'initial'
        folder.mkdir()
        for name in ('manifest.json', 'report.json'):
            shutil.copyfile(source / name, folder / name)
        products = source / 'products'
        challenge = manifest['challenge']
    else:
        products = args.generated.resolve(strict=True)
        challenge = args.challenge
    shutil.copytree(products, out / 'products', symlinks=True)
    inventory = evidence.inventory(out / 'products')
    plan = grammar.plan(inputs, out / 'products')
    identity.dump(out / 'plan.json', plan)
    return plan, initial, challenge, inventory


def _reduction_input(out, record, challenge):
    folder = out / 'initial'
    exact(digest(folder / 'manifest.json'), record['inputManifest'], 'external failed run identity')
    manifest = load(folder / 'manifest.json')
    exact([manifest['challenge'], manifest['reader'], manifest['files']['plan.json']],
          [challenge, canonical_hash(record['source']), identity.info(out / 'plan.json')], 'failure plan and source')
    return _initial(folder, manifest, reduction.identity(record, challenge))


def _reviewed(campaign, plan, pin, original, budget):
    if evidence.REVIEWED[pin] == 'run':
        result = campaign.evaluate(plan, 'run', 0)
        require(result['status'] == 'passed', 'reviewed history failed: ' + str(result.get('failure')))
        for key in ('distribution', 'sessions', 'selection', 'controls', 'curated', 'unexpectedDifferences'):
            exact(canonical_hash(result[key]), canonical_hash(original[key]), 'changed reviewed ' + key)
    else:
        retained = {}
        for family in reduction.TARGETS:
            def consume(label, lane):
                experiment = campaign.lane(label, lane, challenge=family)
                old = original['experiments'][label]
                exact(canonical_hash(experiment['comparisons']), canonical_hash(old['comparisons']),
                      label + ' reviewed clean comparisons')
                failure = experiment['failure']
                require(failure and failure['artificial'] and failure['obligation'] == family,
                        label + ' did not isolate ' + family)
                desc = old['descriptor']
                for key in ('originals', 'lane', 'profile'):
                    exact(failure[key], desc[key], label + ' reviewed ' + key)
                for key in ('prerequisite', 'size', 'bad', 'continuation', 'referenceStage', 'generation', 'alternateMessage'):
                    exact(failure['witness'][key], desc[key], label + ' reviewed ' + key)
                exact(failure['observations']['rawCallback'], desc['callback'], label + ' reviewed callback')
                exact(experiment['comparisons']['reference']['origin'], desc['origin'], label + ' reviewed origin')
                return experiment
            mixed, = [s for s in plan['lanes'] if s['id'] == 'mixed']
            initial = consume('initial', mixed)
            report = reduction.reduce(plan, initial['failure'], consume, budget)
            exact(report['last'], original['last'], 'reviewed witness lost')
            retained[family] = report
        result = {'status': 'reconsumed', 'retainedChallenges': retained}
    result['applicability'] = {
        'manifest': pin, 'producer': campaign.owner['source'], 'reader': canonical_hash(evidence.source()),
        'scope': 'reader-only reconsumption of retained execution; no new native run, signing or mining',
        'unchanged': 'original streams, executables by digest, native inputs, profiles, issuer and reference authority',
        'core': 'retained Lean 4.35.0; generated producer Lean 4.37.1',
        'origin': 'configured candidate replay; reference checkpoint H0-105, full Commit thereafter'}
    return result


def _readback(inputs, out, expected):
    manifest = evidence.verify(out, expected)
    pinned = expected in evidence.PINNED
    pin = expected if pinned else manifest['reviewed']
    prior = out if pinned or not pin else out / evidence.PINNED[pin]
    original = manifest if prior == out else load(prior / 'manifest.json')
    record = load(out / 'producer.json')
    evidence.validate(inputs, out, record, reviewed=pin)
    plan = grammar.plan(inputs, out / 'products')
    exact(load(out / 'plan.json'), plan, 'frozen obligations or original choices')
    campaign = Campaign(inputs, out, record, challenge=original.get('challenge'))
    # Histories and paired witnesses retain their original v1 comparison
    # contract. Later reports document readback, not a new experiment.
    legacy = pin if pin in evidence.REVIEWED else original.get('reviewed')
    if legacy in evidence.REVIEWED_V2:
        legacy = load(out / 'reviewed-v2/manifest.json')['reviewed']
    if legacy:
        folder = out if expected in evidence.REVIEWED else out / 'reviewed'
        result = _reviewed(campaign, plan, legacy, load(folder / 'report.json'), original['budget'])
    else:
        initial = _reduction_input(out, record, original['challenge']) if original['operation'] == 'reduce' else None
        result = campaign.evaluate(plan, original['operation'], original['budget'], initial=initial)
    if pin and pin not in evidence.REVIEWED:
        def semantic(report):
            return canonical_hash({k: v for k, v in report.items() if k not in ('applicability', 'readback')})
        exact(semantic(result), semantic(load(prior / 'report.json')), 'reviewed semantic report')
        result['readback'] = {
            'manifest': pin, 'producer': canonical_hash(record['source']),
            'previousReader': original['reader'], 'reader': canonical_hash(evidence.source()),
            'scope': 'reader-only reconsumption of retained execution; no new native run, signing or mining'}
    if not pinned:
        retained = load(out / 'report.json')
        if result['status'] == 'failed' and retained['status'] != 'failed':
            detail = result['failure']['observations']
            raise ValueError(detail.get('reason', 'retained semantic report'))
        exact(canonical_hash(retained), canonical_hash(result), 'retained semantic report')
    return manifest, result, pin


def _load_failure(inputs, source, pin):
    """Authenticate and semantically read back a current sealed failed run."""
    manifest, _, _ = _readback(inputs, source, pin)
    failure = _initial(source, manifest, reduction.identity(load(source / 'producer.json'), manifest['challenge']))
    return manifest, failure


def replay(inputs, out, expected, archive, reissued=None):
    manifest, result, pin = _readback(inputs, out, expected)
    if reissued:
        require(expected in evidence.PINNED, 'only pinned reviewed observations can be reissued')
        dest = reissued.resolve()
        require(not dest.is_relative_to(out), 'cannot modify reviewed evidence')
        shutil.copytree(out, dest)
        directory = evidence.PINNED[expected]
        (dest / directory).mkdir()
        for name in ('manifest.json', 'report.json'):
            (dest / name).rename(dest / directory / name)
        identity.dump(dest / 'report.json', result)
        expected = evidence.seal(dest, manifest['operation'], manifest['budget'],
                                 challenge=manifest.get('challenge'), reviewed=pin)
        out = dest
    answer = summary(result, manifest['operation'], expected)
    answer.update(mode='detached readback, not native execution', reviewed=pin)
    if 'readback' in result:
        answer['readback'] = result['readback']
    if archive:
        require(expected not in evidence.PINNED, 'reissue corrected report with --output before packing')
        answer['archive'] = evidence.pack(out, archive.resolve(), expected)
    return answer
