"""Fresh acceptance sessions and detached, source-bound generated-lane readback."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from time import monotonic_ns

from bonsai_session import ProtocolError, Session
from bonsai_state import compare as compare_nonce
from bonsai_acceptance_qualification import FIELDS
from nu8_acceptance_campaign import ROOT, Step, wire
from nu8_acceptance_exact import exact
from nu8_reports import canonical_sha, logical_file, report_file
from observations import sha256 as file_digest
import nu8_acceptance_identity as identity
import nu8_acceptance_projection as projection
import nu8_acceptance_stages as stages
import nu8_acceptance_trees as trees
import nu8_transition as transition
import nu8_transition_reader as reader
import v7_pq_observations as pq
from v7_digest_json import load


class ContinuationInventory(ValueError):
    """The independently projected inventory disagreed at the mixed continuation."""


def _command(inputs, lane, ids, mode, *, source_root=ROOT, workers=None):
    if mode not in ('native', 'local'):
        raise ValueError('unknown acceptance mode: ' + str(mode))
    late = lane.get('control') == 'late'
    if late and lane['funded']:
        raise ValueError('late control requires historical basis')
    command = [ids['controls' if late else 'worker']['path']]
    if late:
        command += ['historical', '2:late']
    if workers is not None:
        if type(workers) is not int or not 1 <= workers <= 8:
            raise ValueError('parallel worker capacity')
        command += ['--parallel', str(workers)]
    if mode == 'local':
        command += ['--local-bonsai']
    variable = lane.get('prefix', '').startswith('Deployment/')
    if not lane['funded'] and not variable:
        command += ['--legacy-h600']
    prefix = inputs / (lane['prefix'] if variable else 'LivePrefix' if lane['funded'] else 'Prefix-complete')
    profile = prefix / 'profile.json' if variable else source_root / (
        transition.HISTORY if lane['funded'] else transition.CONFIGURED)
    command += [str(profile), str(prefix / 'initialize.jsonl'), str(prefix / 'advance.jsonl')]
    command += [ids[k]['path'] for k in ('sha', 'blake', 'native', 'pq')]
    command += [ids['pq']['sha256'], identity.info(ROOT / 'crates/bonsai-native/Cargo.lock')['sha256'],
                ids['shielded']['path']]
    return command


def _request(step, previous, detached):
    case = step['case']
    if case == 'stale':
        return Step(case, op='expired').request({}, previous)
    if case == 'invalidate':
        return Step(case, detach=1).request({}, previous)
    frame = detached['frame'] if case == 'reconsider' and detached is not None else step['frame']
    if frame is None:
        raise ValueError(case + ': no frame to submit')
    return Step(case, (case,)).request({case: frame}, previous)


def run(inputs, lane, programs, mode, out, *, workers=None, timing=None):
    inputs, out = Path(inputs).resolve(), Path(out)
    ids = {k: {'path': str(Path(v).resolve()), **identity.info(v)} for k, v in programs.items()}
    command = _command(inputs, lane, ids, mode, workers=workers)
    identity.dump(out / 'command.json', {'argv': command, 'mode': mode, 'programs': ids,
                                         'cwd': str(ROOT), 'inputs': str(inputs)})
    stream = out / 'stdout.jsonl'
    if timing is not None:
        start = monotonic_ns()
    with Session(command, cwd=ROOT, stdout_path=stream, stderr_path=out / 'stderr') as child:
        def capture(result):
            if timing is not None:
                timing.append(monotonic_ns() - start)
            with (out / (str(index) + '.json')).open('xb') as projected:
                child.copy_logical(projected)
            return result
        index = 0
        previous = capture(child.receive())
        chain, detached = [], None
        for index, step in enumerate(lane['steps'], 1):
            request = _request(step, previous, detached)
            if timing is not None:
                start = monotonic_ns()
            with (out / (str(index) + '.request.json')).open('xb') as sent:
                now = capture(child.exchange_json(request, capture=sent))
            if now['status'] == 'operational' and not (lane['control'] == 'late' and
                    previous['generation'] == 2 and now['reason'] == 'late comparison unavailable'):
                raise ProtocolError('unexpected worker operational failure: ' + now['reason'])
            if step['case'] == 'invalidate' and now['status'] == 'ok':
                if not chain:
                    raise ProtocolError('unexpected successful detach without an installed block')
                detached = chain.pop()
            elif now['status'] == 'ok' and step['case'] != 'stale':
                chain.append(detached if step['case'] == 'reconsider' else step)
            previous = now
        child.finish()
    from nu8_generated_evidence import unchanged
    for role, record in ids.items():
        unchanged(identity.info(record['path']), {k: record[k] for k in ('sha256', 'bytes')},
                  'program changed during acceptance: ' + role)
    identity.dump(out / 'result.json', {'exit': 0, 'stdout': identity.info(stream),
                                        'stderr': identity.info(out / 'stderr')})


def _site_counts(attempt):
    counts = Counter()
    for family in ('legacy', 'pq'):
        for site in attempt.get('transparent', {}).get(family, []):
            for event in site['events']:
                if family == 'pq' and event.get('operation') == 'verify':
                    counts[family + ('.success' if event['accepted'] else '.rejection')] += 1
                elif family == 'legacy' and event.get('kind') == 'verify':
                    counts[family + ('.success' if event['result'] else '.rejection')] += 1
    for job in attempt.get('shielded', []):
        for call in job['response']['calls']:
            counts[job['request']['pool'] + ('.success' if call['accepted'] else '.rejection')] += 1
    counts['old.success'] += len(attempt.get('old', []))
    return {family: {'success': counts[family + '.success'], 'rejection': counts[family + '.rejection']}
            for family in ('old', 'legacy', 'pq', 'sapling', 'orchard', 'ironwood')}


def check(inputs, lane, ids, mode, out, *, adjudicate=None, workers=None, transcript=None, at_frame=None):
    inputs, out = Path(inputs), Path(out)
    command = load(out / 'command.json')
    recorded_root, recorded_inputs = Path(command['cwd']), Path(command['inputs'])
    if not recorded_root.is_absolute() or not recorded_inputs.is_absolute():
        raise ValueError('acceptance command roots must be absolute')
    exact(command, {'argv': _command(recorded_inputs, lane, ids, mode, source_root=recorded_root, workers=workers),
                    'mode': mode, 'programs': ids, 'cwd': str(recorded_root), 'inputs': str(recorded_inputs)},
          'acceptance command')
    exact(load(out / 'result.json'), {'exit': 0, 'stdout': identity.info(out / 'stdout.jsonl'),
                                     'stderr': identity.info(out / 'stderr')}, 'acceptance process result')
    for report, index in zip(report_file(out / 'stdout.jsonl'), range(len(lane['steps']) + 1), strict=True):
        if at_frame:
            at_frame(index)
        exact(report.copy_logical(), file_digest(out / (str(index) + '.json')), 'captured stdout report')
    if at_frame:
        at_frame(0)
    previous = logical_file(out / '0.json')
    exact(set(previous) - {'diagnostics', 'monetary'}, FIELDS, 'acceptance boot fields')
    basis = 'funded-history' if lane['funded'] else 'historical'
    cut = lane.get('activation', 600) - 1
    broad = lane.get('broad', False)
    exact([previous[k] for k in ('status', 'reason', 'basis', 'generation', 'height', 'issued',
                                  'phase', 'attempts', 'progress', 'announced')],
          ['initialized', '', basis, 0, cut, [], 'historical', [], 0, None], 'acceptance boot')
    if broad:
        import nu8_generated_state as state
        state.check_boot(inputs, lane, previous['observed'])
    else:
        projection.check_initial(inputs, previous['observed'], 'live-h599' if lane['funded'] else 'h599')
    session = previous['session']
    if type(session) is not int or session < 0:
        raise ValueError('invalid session nonce')
    if transcript is None:
        transcript = trees.transcript(inputs)
    chain, detached, handles, tree_job = [], None, [], 0
    states = {previous['observed']['historical']['snapshot'][0]['state']['tip']: 0}
    summaries, packets = [], []
    for index, step in enumerate(lane['steps'], 1):
        if at_frame:
            at_frame(index)
        case = step['case']
        exact((out / (str(index) + '.request.json')).read_bytes(), wire(_request(step, previous, detached)), case + ' request')
        now = logical_file(out / (str(index) + '.json'))
        exact(set(now) - {'diagnostics', 'monetary'}, FIELDS, case + ' response fields')
        expected_status, reason = ('rejected', transition.REFUSALS[case]) if case in transition.REFUSALS else ('ok', '')
        if broad:
            expected_status, reason = step['expect']['status'], step['expect']['reason']
        if case == 'h600-local-future':
            expected_status, reason = 'timeDeferred', 'local-future'
        if case == 'stale':
            expected_status, reason = 'stale', 'session/generation'
        generation = previous['generation']
        if (lane.get('control') == 'late' and generation == 2
                and case not in ('stale', 'invalidate', 'h602')):
            raise ValueError('late control generation 2 must attempt h602')
        late = lane.get('control') == 'late' and generation == 2 and case == 'h602'
        if late:
            expected_status, reason = 'operational', 'late comparison unavailable'
        install = expected_status == 'ok' and case not in ('invalidate', 'stale')
        if install:
            handles = [generation, *handles]
        if case == 'invalidate':
            if not chain:
                raise ValueError('invalidate with no installed block')
            detached = chain.pop()
            handles = handles[1:]
        exact([now[k] for k in ('status', 'reason', 'session', 'basis', 'generation', 'issued', 'height',
                                'progress', 'phase', 'announced')],
              [expected_status, reason, session, basis, generation + int(case != 'stale'), handles,
               cut + len(handles), int(install), 'modern' if handles else 'historical', None], case + ' lifecycle')
        frame = detached['frame'] if case == 'reconsider' else step['frame']
        name = detached['case'] if case == 'reconsider' else case
        attempts = now['attempts']
        if case in ('invalidate', 'stale'):
            exact(attempts, [], case + ' unexpected attempt')
        else:
            exact(len(attempts), 1, case + ' attempt count')
            attempt = attempts[0]
            if workers is not None and 'scope' in attempt:
                from nu8_parallel_schedule import check_schedule
                check_schedule(attempt, workers)
                attempt = {k: v for k, v in attempt.items() if k != 'parallel'}
                attempts = [attempt]
                now = dict(now, attempts=attempts)
            tree_job += 1
            exact([attempt['status'], attempt.get('reason', ''), attempt['treeJob']],
                  [expected_status, reason, tree_job], case + ' attempt result')
            profile = previous['observed']['historical']['profile']['profileSha256']
            if broad:
                reached = state.check_step(inputs, lane, step, previous, now, transcript, chain)
                candidate = step
                packets.extend(reader.pq_packets(attempt, frame, ids))
            elif case in ('h600-local-future', 'h600-median'):
                reader.early(case, frame, attempt, profile, generation,
                             previous['observed']['historical']['snapshot'][0]['state'])
            else:
                candidate = {'case': name, 'frame': frame, 'role': detached['role'] if case == 'reconsider' else step['role']}
                history = None
                if 'history' in attempt:
                    history = projection._history(inputs, name, lineage_frames=[*chain, candidate])
                stages.operation_check(name, attempt, frame, session, generation, install, root=inputs,
                                       profile=profile, fault='late' if late else '',
                                       parent=previous['observed'], transcript=transcript, history=history)
                if name in (transition.L2, reader.economics.NOTE, reader.economics.BINDING):
                    reader.economics.verify_authorization(name, attempt, bytes.fromhex(frame['sourceHex']),
                                                          load(inputs / 'LiveFixtures/v6/receipts.json'))
                if install:
                    try:
                        projection.check_child(inputs, previous['observed'], now['observed'], name,
                                               bytes.fromhex(frame['sourceHex']), attempt['height'], history,
                                               generated=candidate['role'] == 'generated')
                    except projection.InventoryMismatch as exc:
                        if lane['id'] != 'mixed' or case != 'h602' or previous['reason'] != 'pqScript':
                            raise
                        if adjudicate is None:
                            raise ContinuationInventory(str(exc)) from exc
                        adjudicate.inventory(mode, index, now['observed']['entries'], exc.projected)
                packets.extend(reader.pq_packets(attempt, frame, ids))
            if install:
                chain.append(candidate)
        if expected_status != 'ok':
            exact(now['observed'], previous['observed'], case + ' partial publication')
        tip = now['observed']['historical']['snapshot'][0]['state']['tip']
        if tip in states:
            first = states[tip]
            prior = logical_file(out / (str(first) + '.json'))['observed']
            if adjudicate and first == adjudicate.good and mode in adjudicate.disputed:
                # The reapplication was independently checked above. Compare
                # against the projected outpoints, never the disputed publication.
                projection._check_inventory(case + ' projected inventory', now['observed']['entries'], adjudicate.projected)
                exact({k: v for k, v in now['observed'].items() if k != 'entries'},
                      {k: v for k, v in prior.items() if k != 'entries'}, case + ' same tip')
            else:
                exact(now['observed'], prior, case + ' same tip')
        else:
            states[tip] = index
        summaries.append({'case': case, 'status': now['status'], 'reason': now['reason'], 'height': now['height'],
                          'rawSha256': sha256(bytes.fromhex(frame['sourceHex'])).hexdigest() if frame else None,
                          'stateSha256': canonical_sha(now['observed'], lf=False),
                          'stages': attempts[0]['stages'] if attempts else [],
                          'counts': _site_counts(attempts[0]) if attempts else _site_counts({})})
        if broad:
            summaries[-1]['reached'] = reached
        previous = now
    if at_frame:
        at_frame(None)
    diagnostic = out / 'stderr'
    if mode == 'local':
        exact(diagnostic.read_bytes(), b'', 'local PQ backend diagnostic')
    else:
        actual = pq.read_frames(diagnostic) if diagnostic.stat().st_size else []
        if workers is not None and broad:
            # Concurrent processes can complete in either order. The complete
            # packet binds job, occurrence, input, event ordinal and verdict.
            exact(sorted(map(wire, actual)), sorted(map(wire, packets)), 'parallel native PQ exchanges')
        else:
            exact(actual, packets, 'native PQ exchanges')
    result = {'steps': summaries}
    if adjudicate and mode in adjudicate.disputed:
        result['inventoryDisagreement'] = adjudicate.good
    return result


def compare(native_out, local_out, lane, *, adjudicate=None):
    native_out, local_out = Path(native_out), Path(local_out)
    native = load(native_out / 'command.json')
    local = load(local_out / 'command.json')
    exact([native['mode'], local['mode']], ['native', 'local'], 'backend modes')
    exact(native['programs'], local['programs'], 'paired program identities')
    exact([native['cwd'], native['inputs']], [local['cwd'], local['inputs']], 'paired command roots')
    insertion = 3 if lane.get('control') == 'late' else 1
    exact(local['argv'], native['argv'][:insertion] + ['--local-bonsai'] + native['argv'][insertion:],
          'paired backend command')
    for folder in (native_out, local_out):
        exact(load(folder / 'result.json'), {'exit': 0, 'stdout': identity.info(folder / 'stdout.jsonl'),
                                             'stderr': identity.info(folder / 'stderr')}, 'paired process result')
        for report, i in zip(report_file(folder / 'stdout.jsonl'), range(len(lane['steps']) + 1), strict=True):
            exact(report.copy_logical(), file_digest(folder / (str(i) + '.json')), 'paired raw stdout report')
    n0, l0 = logical_file(native_out / '0.json'), logical_file(local_out / '0.json')
    for i in range(len(lane['steps']) + 1):
        a, b = logical_file(native_out / (str(i) + '.json')), logical_file(local_out / (str(i) + '.json'))
        if adjudicate and i == adjudicate.good and adjudicate.disputed:
            # Remove only this one relation from the nonce-aware comparison,
            # after checking both reports against the original-derived inventory.
            adjudicate.backend_pair(a['observed'].pop('entries'), b['observed'].pop('entries'))
        compare_nonce(a, b, n0['session'], l0['session'])
        if i:
            compare_nonce(load(native_out / (str(i) + '.request.json')),
                          load(local_out / (str(i) + '.request.json')), n0['session'], l0['session'])
    exact((local_out / 'stderr').read_bytes(), b'', 'local backend unexpectedly used native PQ')
    expected = []
    for i in range(1, len(lane['steps']) + 1):
        request = load(native_out / (str(i) + '.request.json'))
        frames = request.get('blocks', [])
        for attempt, frame in zip(logical_file(native_out / (str(i) + '.json'))['attempts'], frames, strict=True):
            expected.extend(reader.pq_packets(attempt, frame, native['programs']))
    path = native_out / 'stderr'
    exact(pq.read_frames(path) if path.stat().st_size else [], expected, 'native backend exchanges')
    result = {'steps': len(lane['steps'])}
    if adjudicate and adjudicate.backend_difference:
        result['inventoryDisagreement'] = adjudicate.good
    return result
