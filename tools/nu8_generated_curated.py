"""Reconsume the retained transition core; never launch a producer.

The grouped pins bind named process receipts, whose ordinary readers bind every
request and response. They are not pins for a new build or a fresh campaign.
"""
from pathlib import Path

import nu8_transition as transition
import nu8_transition_review as review
import nu8_transition_selector as selector
import nu8_deployment_capabilities as capabilities
import nu8_economics_cases as economics
import typed_coin_cases
import typed_coin_reference
from nu8_acceptance_exact import exact
from observations import canonical_hash
from review_transport import digest, load, require

PAIRED = ('expired', 'cold', 'untraced', 'anchor', 'isolates', 'modern-spends',
          'coinbase', 'limit', 'competing', 'funded', 'funded-cold',
          'funded-competitor', 'a500', 'a642', 'fork')
CONTROL = ('supplied', 'fault')
GROUP_PINS = {
    'paired': '8c9048d2fd7e32663b569aa01f1912d1a7743a5eaa96de02ca132b16d85619a5',
    'controls': 'bb3af2f7267ec375a974dd09e8e1098d841c8abe37e219f97077bada7af149fd',
}
PINS = {
    'Proofs/Build.json': 'f7754a5e7ebedf42610e4ae2552c8564d7f1a3e07956ec9f338874a3e1774e30',
    'Proofs/Reference/closure.json': '651bca25bfc651229877c973ddb7dd9dfa71790ec9b4f401ad1a2c1c8299f5e6',
    'Proofs/expired.json': '20928fe1ca7563df4bbfc9fd5d05168aec58cc722e84000d4d1bee77a90c841c',
    'Proofs/funded.json': 'eedd0057c1497218b5c77d293d95eecc624fdeddf3638a559b354685889c7e1a',
    'Proofs/QuerySupplement.json': 'd552f3b8d5bc50a415466ec78d8e38ad19e0687c146196ebad202e20aedd9a9e',
    'Proofs/TreeSupplement.json': '15bf1d550f4a6cd063a947f8d9a46ffa1b4421b2fde1caf69faca6022c98d4e0',
    'Proofs/Qualification.json': 'f5de991883becc4a8ad8069ae7a74484011ee0be31d443b492607459cf25b99a',
}


def _groups(root):
    exact(tuple(l.name for l in transition.ALL), PAIRED[:12] + CONTROL + PAIRED[12:],
          'curated named lane inventory')
    exact(transition.UNPAIRED, set(CONTROL), 'curated origin inventory')
    result = {}
    for group, names in (('paired', PAIRED), ('controls', CONTROL)):
        roles = {name: {folder: digest(root / folder / (name + '.run.json'))
                        for folder in (('Campaign', 'Proofs/Zebra') if group == 'paired' else ('Campaign',))}
                 for name in names}
        exact(canonical_hash(roles), GROUP_PINS[group], 'curated named receipt group: ' + group)
        result[group] = {'lanes': list(names), 'sha256': GROUP_PINS[group]}
    for name, pin in PINS.items():
        exact(digest(root / name), pin, 'curated input: ' + name)
    return result


def _components():
    # These are conditional component expectations, not worker authorization.
    names = {'pq-parent-spend': None, 'wrong-kind': 'kind',
             'repeat-in-transaction': 'missing', 'repeat-across-transactions': 'missing',
             'maturity-before': 'immature', 'maturity-at': None,
             'pq-coinbase-maturity-before': 'immature', 'pq-coinbase-maturity-at': None}
    rows = {}
    for family, request in typed_coin_cases.cases():
        name = request['id']
        if name in names:
            require(name not in rows, 'duplicate typed component: ' + name)
            result = typed_coin_reference.expected(request)
            exact(result.get('error'), names[name], 'typed component: ' + name)
            if names[name] is None:
                exact(result.get('scope'), 'conditional-coins', 'typed positive scope: ' + name)
            rows[name] = {'family': family, 'result': names[name] or 'conditional-coins'}
    exact(set(rows), set(names), 'typed component inventory')
    # Both before and at the exclusive endpoint use the same parent reserve.
    before = economics._schedule(635, 1000000000, 'funded')
    at = economics._schedule(636, 1000000000, 'funded')
    require(before[2] > 0 and before[3] > 0 and at[2:] == (0, 0), 'exclusive funding endpoint')
    profile = load(transition.ROOT / transition.HISTORY)
    cases = {name: expected for name, _, _, expected in capabilities.matrix(profile)
             if name in ('before-stop', 'at-stop')}
    exact(set(cases), {'before-stop', 'at-stop'}, 'successor boundary inventory')
    exact([cases['before-stop']['status'], cases['at-stop']['status'], cases['at-stop']['reason']],
          ['modern', 'unsupported', 'successor'], 'successor boundary')
    return {'typedCoins': rows,
            'fundingEndpoint': {'heightBefore': 635, 'heightAt': 636,
                                'beforeDeposits': list(before[2:]), 'atDeposits': list(at[2:])},
            'successorBoundary': cases,
            'scope': 'independent conditional component expectations; no authorization, worker execution or historical origin'}


def check(inputs):
    root = Path(inputs)
    groups = _groups(root)
    # The source closure is the issuer's original maintained tree, not code
    # imported from the evidence. The owner checks its complete recorded identity.
    source = root.parent / 'maintained'
    require(source.is_dir(), 'missing original producer source closure: ' + str(source))
    result = review.report(root, source)
    matrix = result['matrix']
    exact(matrix['status'], 'passed', 'curated transition matrix')
    exact([row['scenario'] for row in matrix['observations']], list(PAIRED[:12] + CONTROL + PAIRED[12:]),
          'curated transition report inventory')
    require(result['challenges'], 'missing standard transition controls')
    branches = selector.join(root)
    rows = []
    for lane in matrix['observations']:
        rows.append({'lane': lane['scenario'], 'origin': lane['historyContract']['observed'],
                     'cases': [{'id': o['id'], 'case': o['case'], 'candidate': o['candidate'],
                                'reference': o.get('reference'), 'stage': o.get('stage'),
                                'reached': o.get('reached')} for o in lane['observations']],
                     'unreached': [x['id'] for x in lane['obligations'] if x['status'] != 'reached']})
    return {'scope': 'retained prior observations reconsumed, not a new build or validation campaign',
            'receiptGroups': groups, 'lanes': rows, 'selection': branches,
            'standardControls': sorted(result['challenges']), 'components': _components(),
            'limits': ['Zebra configured checkpoint H0-105; full Commit from H106',
                       'finite reference query footprint, not global state enumeration',
                       'supplied-state and operational controls are not configured-history origins',
                       'native and local backend evidence retains its original scope; no new backend execution',
                       'component outcomes do not establish full authorization or publication',
                       'no public ancestry or full H1-105 verification claim']}
