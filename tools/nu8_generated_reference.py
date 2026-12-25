"""Production Zebra session and detached finite-footprint comparison for generated lanes."""
from hashlib import sha256
from pathlib import Path

from bonsai_session import Session
from nu8_acceptance_campaign import wire
from nu8_acceptance_exact import exact
import nu8_acceptance_identity as identity
import nu8_acceptance_trees as runtime
import nu8_transition as t
import nu8_transition_compare as compare
import nu8_transition_operations as operations
import nu8_transition_queries as queries
import nu8_transition_reader as reader
import nu8_transition_state as state
from observations import canonical_hash
from review_transport import load, require


def _lane(lane):
    if lane.get('prefix', '').startswith('Deployment/'):
        selected, = [l for l in t.VARIABLE if l.prefix == lane['prefix']]
        exact([selected.activation, selected.funded], [lane['activation'], lane['funded']], 'reference deployment')
        return selected
    return t.Lane('funded' if lane['funded'] else 'expired', (), funded=lane['funded'])


def _boot(inputs, lane):
    boot = t.configured(inputs, _lane(lane))
    # Freeze the entire query domain, including rejected and detached blocks,
    # before the process receives any request or produces any answer.
    boot['probes'] = sorted({step['frame']['sourceHex'] for step in lane['steps']
                             if step['frame'] is not None})
    return boot


def _request(step):
    case = step['case']
    if case == 'stale':
        return None
    if case in (t.DETACH, t.RESTORE):
        return {'op':case}
    return {'op':'commit', **step['frame']}


def _hash(data):
    return sha256(data).hexdigest()


def run(inputs, lane, programs, out, *, transcript=None):
    inputs, out = Path(inputs), Path(out)
    boot = _boot(inputs, lane)
    plan = _plan(inputs, lane, boot, transcript)
    identity.dump(out/'domain.json', plan.summary)
    requests = [boot, *(_request(s) for s in lane['steps'])]
    command = [str(programs['zebra'])]
    binary = identity.info(command[0])
    identity.dump(out/'command.json', {'argv':command, 'cwd':str(t.ROOT), 'binary':binary,
                                      'path':t.PRODUCTION, 'lane':canonical_hash(lane)})
    for i, request in enumerate(requests):
        if request is not None:
            (out/f'{i}.request.json').write_bytes(wire(request))
    # Raw aggregate streams remain available even if framing, timeout, or exit
    # fails. No process failure is classified as a consensus rejection.
    with Session(command, cwd=t.ROOT, stdout_path=out/'stdout.jsonl', stderr_path=out/'stderr.log') as session:
        for request in requests:
            if request is not None:
                session.exchange(wire(request))
        session.finish()
    from nu8_generated_evidence import unchanged
    unchanged(identity.info(command[0]), binary, 'reference binary changed during execution')
    records = []
    with (out/'stdout.jsonl').open('rb') as stream:
        previous = None
        for i, request in enumerate(requests):
            if request is not None:
                previous = stream.readline()
                require(previous.endswith(b'\n'), 'missing raw reference response '+str(i))
            require(previous is not None, 'missing reference boot')
            (out/f'{i}.json').write_bytes(previous)
            records.append({'request':canonical_hash(request), 'response':_hash(previous)})
        require(not stream.read(1), 'surplus raw reference response')
    identity.dump(out/'run.json', {'records':records, 'exit':0, 'stderr':identity.info(out/'stderr.log'),
                                    'stdout':identity.info(out/'stdout.jsonl')})


def _plan(inputs, lane, boot, transcript=None):
    if transcript is not None:
        with queries.trees.Trees(transcript=transcript) as oracle:
            return queries.Plan(inputs, _lane(lane), oracle, boot=boot)
    transcript = runtime.transcript(inputs)
    # The sealed curated dependencies are checked before any lane. Validate
    # the primitive binding here too, without deriving every unrelated plan.
    supplement = load(inputs/queries.SUPPLEMENT)
    exact(supplement['binding']['retainedSha256'], canonical_hash(transcript), 'retained tree primitives')
    answers = supplement['answers']
    with queries._Compressions(transcript, answers, None) as oracle:
        return queries.Plan(inputs, _lane(lane), oracle, boot=boot)


def check(inputs, lane, ids, out, candidate_out, *, observe=None, adjudicate=None, transcript=None, at_frame=None):
    inputs, out, candidate_out = map(Path, (inputs, out, candidate_out))
    boot = _boot(inputs, lane)
    plan = _plan(inputs, lane, boot, transcript)  # Before reading either side's answers.
    activation = _lane(lane).activation
    exact(canonical_hash(load(out/'domain.json')), canonical_hash(plan.summary), 'precommitted query footprint')
    requests = [boot, *(_request(s) for s in lane['steps'])]
    bad = next((n for n, step in enumerate(lane['steps'], 1)
                if step['case'] == 'h602-bad-pq-signature'), None) if lane['id'] == 'mixed' else None
    command, run = load(out/'command.json'), load(out/'run.json')
    zebra = ids['zebra']
    require(type(command.get('cwd')) is str and Path(command['cwd']).is_absolute(), 'reference working directory')
    exact(command, {'argv':[zebra['path']], 'cwd':command['cwd'],
                    'binary':{'sha256':zebra['sha256'], 'bytes':zebra['bytes']},
                    'path':t.PRODUCTION, 'lane':canonical_hash(lane)}, 'reference command identity')
    exact(run['exit'], 0, 'reference process exit')
    exact(run['stderr'], identity.info(out/'stderr.log'), 'reference stderr identity')
    exact(run['stdout'], identity.info(out/'stdout.jsonl'), 'reference stdout identity')
    require(len(run['records']) == len(requests), 'reference record inventory')
    rows, prior, coins = [], [], {}
    previous_candidate = previous_reference = None
    command_index = 0
    with (out/'stdout.jsonl').open('rb') as stream:
        for i, request in enumerate(requests):
            if at_frame:
                at_frame(i)
            if request is not None:
                exact((out/f'{i}.request.json').read_bytes(), wire(request), 'reference original request '+str(i))
                raw = stream.readline()
                require(raw.endswith(b'\n'), 'missing reference stream frame '+str(i))
            else:
                require(not (out/f'{i}.request.json').exists(), 'unexpected stale reference request')
            exact((out/f'{i}.json').read_bytes(), raw, 'reference raw response '+str(i))
            exact(run['records'][i], {'request':canonical_hash(request), 'response':_hash(raw)},
                  'reference request/response association '+str(i))
        require(not stream.read(1), 'surplus reference stream')
        # Authenticate the whole stream before a semantic failure can stop
        # comparison partway through it (including the healthy continuation).
        for i, request in enumerate(requests):
            if at_frame:
                at_frame(i)
            candidate = load(candidate_out/f'{i}.json')
            reference = load(out/f'{i}.json')
            plan.check(reference['observed'])
            if adjudicate and i == adjudicate.good:
                candidate, reference = adjudicate.continuation(candidate, reference)
            compare_state = lambda obs: state.compare(obs, reference['observed'])
            coverage = (observe('continuation', i, compare_state, candidate['observed'])
                        if observe is not None and bad is not None and i == bad + 1
                        else compare_state(candidate['observed']))
            coverage['exactQueryDomainSha256'] = plan.summary['domainSha256']
            if adjudicate and i == adjudicate.good and adjudicate.disputed:
                coverage['inventoryBasis'] = 'source projection; disputed reports recorded separately'
            row = {'index':i, 'case':None if i == 0 else lane['steps'][i-1]['case'],
                   'candidate':candidate['status'], 'reference':reference['status'], 'coverage':coverage}
            if i == 0:
                compare.prefix(boot, reference)
                exact(candidate['status'], 'initialized', 'candidate boot')
                row['route'] = {'checkpoint':[0,105], 'fullCommit':[106,activation-1], 'trace':True}
            else:
                step = lane['steps'][i-1]
                case, frame = step['case'], step['frame']
                if case == 'stale':
                    exact(candidate['status'], 'stale', 'candidate stale outcome')
                    exact(candidate['observed'], previous_candidate['observed'], 'stale candidate publication')
                    exact(reference, previous_reference, 'stale reference observation')
                elif case in (t.DETACH, t.RESTORE):
                    expected = previous_reference['observed']['tip'] if case == t.DETACH else compare.consensus(candidate['observed'])['tip']
                    exact([candidate['status'],reference['status'],reference['hash']],
                          ['ok','invalidated' if case == t.DETACH else 'reconsidered',expected], case+' outcome')
                    require('operations' not in reference and 'events' not in reference, 'restoration is not verification')
                else:
                    digest = _hash(bytes.fromhex(frame['sourceHex']))
                    exact(reference['requestId'], f'{activation+command_index}:{digest}:{frame["receivedAt"]}', case+' request scope')
                    row.update(rawSha256=digest, receivedAt=frame['receivedAt'])
                    if case in compare.REFUSALS:
                        expected = 'timeDeferred' if case == t.CLOCK else 'rejected'
                        exact(candidate['status'], expected, case+' candidate outcome')
                        row['reached'], decoded = compare.inspect_refusal(case, frame, previous_reference['observed'], reference)
                        attempt, = candidate['attempts']
                        check_refusal = lambda row: operations.refusal_sites(
                            row, decoded, attempt, prior, previous_candidate['observed'], coins)
                        groups = (observe('authorization', i, check_refusal, reference)
                                  if observe is not None and i == bad else check_refusal(reference))
                        reader.prerequisites(inputs, case, reference, prior)
                        operations.target(case, groups)
                        row['consumed'] = [{'site':list(k), 'events':v} for k,v in sorted(groups.items())]
                        row['stage'] = reference['stage']
                    else:
                        exact(candidate['status'], 'ok', case+' candidate outcome')
                        row['projection'] = compare.transition(frame, previous_candidate['observed'], candidate, reference, True, prior)
                    prior.append({k:reference[k] for k in ('requestId','status','identity','operations')})
                if request is not None:
                    command_index += 1
            rows.append(row)
            operations.remember(coins, candidate['observed'])
            previous_candidate, previous_reference = candidate, reference
    return {'origin':reader.origin(_lane(lane), reader.CHECKPOINT), 'query':plan.summary, 'steps':rows}
