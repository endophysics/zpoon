"""One-change omission and substitution controls against a passing native run."""
from copy import deepcopy
import json

from nu8_acceptance_exact import exact
import nu8_generated_acceptance as acceptance
import nu8_generated_blocks as blocks
import nu8_generated_recipe as grammar
import nu8_generated_reduction as reduction
import nu8_generated_reference as reference
import nu8_generated_selection as selection
import nu8_transition_compare as compare
import nu8_transition_state as state
from review_transport import load


def controls(inputs, out, record, plan, sessions, distribution):
    seen = []

    def reject(name, reason, action):
        try:
            action()
        except ValueError as exc:
            if str(exc) != reason:
                raise
            seen.append({'mutation': name, 'diagnostic': reason})
            return
        raise ValueError('false pass: ' + name)

    base = out / 'sessions/mixed'
    lane, = [l for l in plan['lanes'] if l['id'] == 'mixed']
    i, = [n for n, s in enumerate(lane['steps'], 1) if s['case'] == grammar.WRONG]
    actual = load(base / 'native' / f'{i+1}.json')['observed']
    prior = load(base / 'native' / f'{i-1}.json')['observed']
    reference_state = load(base / 'zebra' / f'{i+1}.json')['observed']
    negative = load(base / 'zebra' / f'{i}.json')
    parent = load(base / 'zebra' / f'{i-1}.json')['observed']
    frame = lane['steps'][i-1]['frame']
    pins = record['programs']
    # All clean counterparts have passed the same semantic readers already.
    reject('discard-all', 'required sessions, in order', lambda: distribution(plan, {}))
    omitted = dict(sessions['mixed'])
    del omitted['native']
    reject('missing-native', 'missing backend or positive lane', lambda: distribution(plan, dict(sessions, mixed=omitted)))
    reject('same-count-substitution', 'same-count substitution',
           lambda: distribution(plan, dict(sessions, first=sessions['cold'])))
    reject('ignored-backend', 'backend modes', lambda: acceptance.compare(base / 'native', base / 'native', lane))
    reject('copied-parent-inventory', 'typed UTXOs',
           lambda: state.compare(dict(actual, entries=prior['entries']), reference_state))
    reject('unrelated-early-failure', grammar.WRONG + ' reference attribution',
           lambda: compare.refusal(grammar.WRONG, frame, parent, dict(negative, stage='codec')))
    altered = dict(pins, zebra=dict(pins['zebra'], sha256=pins['worker']['sha256']))
    reject('foreign-oracle', 'reference command identity',
           lambda: reference.check(inputs, lane, altered, base / 'zebra', base / 'native'))
    domain = reference._plan(inputs, lane, reference._boot(inputs, lane))
    footprint = reference_state['footprint']
    missing = dict(reference_state, footprint=dict(footprint, utxos=footprint['utxos'][1:]))
    reject('missing-query', 'transparent query domain', lambda: domain.check(missing))
    reject('no-longer-differs', 'artificial distinction lost: typed UTXOs',
           lambda: reduction.distinguish('typed UTXOs', lambda r: state.compare(r, reference_state), actual, actual))
    generation = load(out / 'products/generation.json')
    rows = generation['signing']
    stale = rows[:4] + [rows[1], rows[5]]
    reject('pre-repair-authorization', 'stale signing transcript',
           lambda: blocks.templates(inputs, plan['seed'], blocks.Signing(rows=stale)))
    # Rebinding the execution and the proposed case together must not rewrite
    # the independently constructed roster, even for an equal-work sibling.
    rebound = deepcopy(plan)
    rebound['lanes'][0]['steps'][-1] = rebound['lanes'][1]['steps'][0]
    reject('coupled-source-and-execution', 'frozen obligations or original choices',
           lambda: exact(rebound, grammar.plan(inputs, out / 'products'), 'frozen obligations or original choices'))
    _arrival(out, plan['forks']['forward']['recipe'])
    reject('reversed-reception', 'receive-h600 command binding',
           lambda: _arrival(out, plan['forks']['reverse']['recipe']))
    return seen


def broader(run, plan, sessions, selector, transcript):
    """Use the ordinary comparators on intact counterparts and one-change adversaries."""
    import tempfile
    from pathlib import Path
    import nu8_generated_execution as execution
    import nu8_generated_state as source
    from nu8_parallel_schedule import check_schedule

    rejected = []

    def reject(name, reason, action):
        try:
            action()
        except ValueError as exc:
            if not str(exc).startswith(reason):
                raise
            rejected.append({'mutation': name, 'diagnostic': reason})
            return
        raise ValueError('false pass: ' + name)

    lanes = {lane['id']: lane for lane in plan['lanes']}
    lane = lanes['notes']
    root = run.out / 'sessions/notes'
    native = root / 'native'
    previous, clean = (load(native / f'{i}.json') for i in (4, 5))
    parent = previous['observed']
    installed = clean['observed']
    last = lane['steps'][-1]
    reference_state = load(root / 'zebra/5.json')['observed']
    duplicate = dict(sessions['notes'], native=sessions['small']['native'])
    reject('duplicated-valid-case', 'equal-count substitution',
           lambda: execution.distribution(plan, dict(sessions, notes=duplicate), selector))
    shortened = dict(sessions['notes']['native'], steps=sessions['notes']['native']['steps'][:-1])
    reject('omitted-post-failure-continuation', 'equal-count substitution',
           lambda: execution.distribution(plan, dict(sessions, notes=dict(sessions['notes'], native=shortened)), selector))
    reject('omitted-branch', 'required broader family roster',
           lambda: execution.distribution(plan, {k:v for k,v in sessions.items() if k != 'chain'}, selector))
    missing = dict(sessions['notes'])
    del missing['zebra']
    reject('missing-native-result', 'unexecuted broader mode',
           lambda: execution.distribution(plan, dict(sessions, notes=missing), selector))
    reject('substituted-parent', 'h603-notes frozen original',
           lambda: source._source(dict(last, parent=lane['steps'][0]['parent'])))
    reject('substituted-original', 'h603-notes frozen original',
           lambda: source._source(dict(last, frame=lanes['small']['steps'][-1]['frame'])))
    reject('wrong-effective-deployment', 'boot deployment profile bytes',
           lambda: source.check_boot(run.inputs, dict(lanes['deployment-a500'], profile=lane['profile']), installed))
    reject('native-labeled-local', 'acceptance command',
           lambda: acceptance.check(run.inputs, lane, run.ids, 'local', native, transcript=transcript))
    reject('serial-labeled-parallel', 'missing collector or invalid capacity',
           lambda: check_schedule(clean['attempts'][0], 2))
    reject('previous-program-identity', 'acceptance command',
           lambda: acceptance.check(run.inputs, lane, dict(run.ids, worker=run.ids['controls']), 'native', native))
    reject('copied-parent-inventory', 'typed UTXOs',
           lambda: state.compare(dict(installed, entries=parent['entries']), reference_state))
    negative = load(root/'zebra/4.json')
    reject('operational-as-rule-failure', 'h603-notes-bad reference attribution',
           lambda: compare.refusal('h603-notes-bad', lane['steps'][-2]['frame'],
                                   load(root/'zebra/3.json')['observed'], dict(negative, status='operational')))
    wrong = deepcopy(clean)
    target = next(j for j in wrong['attempts'][0]['shielded'] if j['request']['pool'] == 'orchard')
    target['request']['scope']['ordinal'] = '0'
    target['response']['request']['scope']['ordinal'] = '0'
    reject('reassociated-binding', 'h603-notes orchard request',
           lambda: source.check_step(run.inputs, lane, last, previous, wrong, transcript, lane['steps'][:3]))
    rebound = deepcopy(plan)
    rebound['lanes'][0]['steps'][-2]['expect'] = dict(last['expect'])
    reject('expectation-from-candidate', 'frozen obligations or original choices',
           lambda: exact(rebound, grammar.plan(run.inputs, run.out/'products'), 'frozen obligations or original choices'))
    # Reissue the constituent process receipt and raw stream: the semantic
    # projector, not a stale file hash, must reject the new installed image.
    with tempfile.TemporaryDirectory() as temp:
        dest = Path(temp)
        for p in native.iterdir():
            if p.name not in ('stdout.jsonl', 'result.json', '5.json'):
                (dest/p.name).write_bytes(p.read_bytes())
        changed = deepcopy(clean)
        changed['observed']['fdldf'] += 1
        (dest/'5.json').write_bytes(acceptance.wire(changed))
        with (dest/'stdout.jsonl').open('wb') as stream:
            for i in range(6):
                stream.write((dest/f'{i}.json').read_bytes())
        receipt = load(native/'result.json')
        receipt['stdout'] = acceptance.identity.info(dest/'stdout.jsonl')
        acceptance.identity.dump(dest/'result.json', receipt)
        reject('reissued-wrong-installed-state', 'FDLDF',
               lambda: acceptance.check(run.inputs, lane, run.ids, 'native', dest, transcript=transcript))
    return rejected


def _arrival(out, recipe):
    with (out / 'selection/forward/native/requests.jsonl').open('rb') as requests:
        next(requests)  # initial retention policy
        received = json.loads(next(requests))
    expected = next(s for s in selection.plan(recipe) if s['label'] == 'receive-h600')
    exact(received['notice'], expected['request']['notice'], 'receive-h600 command binding')
