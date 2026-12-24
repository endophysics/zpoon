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


def _arrival(out, recipe):
    with (out / 'selection/forward/native/requests.jsonl').open('rb') as requests:
        next(requests)  # initial retention policy
        received = json.loads(next(requests))
    expected = next(s for s in selection.plan(recipe) if s['label'] == 'receive-h600')
    exact(received['notice'], expected['request']['notice'], 'receive-h600 command binding')
