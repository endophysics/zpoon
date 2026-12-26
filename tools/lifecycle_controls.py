"""Finite fixture checks, not extraction or consensus rules.

H422 has both old and new values available in the controlled lane. Join by
original coordinates and check the two rows before using the public net.
"""
from copy import deepcopy

from historical_v5_bytes import QualificationError, _strict_equal as equal
from lifecycle_history import LINKS, coordinate
from review_transport import require


def bundle_rows(hints):
    """The two old sides and two new sides come from four different roles."""
    old, = (r for r in hints['notes'] if (r['spendHeight'], r['pool']) == (422, 'orchard'))
    new, = (r for r in hints['notes'] if (r['createHeight'], r['pool']) == (422, 'orchard'))
    dummy, = (r for r in hints['dummySpends'] if (r['height'], r['pool']) == (422, 'orchard'))
    zero, = (r for r in hints['zeroOutputs'] if (r['height'], r['pool']) == (422, 'orchard'))
    equal([dummy['kind'], dummy['tx'], dummy['action'], old['spendTx'], old['spendAction'],
           new['createTx'], new['createAction'], zero['tx'], zero['action'], zero['value']],
          ['fixture-padding', 1, 0, 1, 1, 1, 0, 1, 1, 0], 'H422 controlled roles')
    return [dict(old=0, new=new['value'], nullifier=dummy['nullifier'], rho=new['rho'], cmx=new['cmx']),
            dict(old=old['value'], new=zero['value'], nullifier=old['nullifier'], rho=zero['rho'], cmx=zero['cmx'])]


def installed(rows, observation, original, values):
    """Check both observations against the original wire, not each other alone."""
    actions = observation['actions']
    equal([len(actions), len(rows), len(original)], [len(values)] * 3, 'Action coverage')
    net = 0
    for i, (row, action, wire, amounts) in enumerate(zip(rows, actions, original, values, strict=True)):
        event = action['source']
        equal([action['pool'], *coordinate(event), event['nullifier'], event['commitment']],
              ['orchard', 422, 1, i, *wire], 'original Action')
        equal([row['nullifier'], row['rho'], row['cmx']], [wire[0], *wire], 'opening owner')
        equal([row['old'], row['new']], amounts, 'opening values')
        net += row['old'] - row['new']
    for action in actions:
        equal(action['bundleBalance'], net, 'one bundle total')
    state = observation['monetary']['orchard']
    equal([state['contribution'], state['installed']], [-net, state['parent'] - net], 'installed coordinate')
    return net


def revision(pool, h, upgrades):
    if h >= upgrades['nu6_3']:
        return 'postNu63'
    require(pool == 'orchard' and h >= upgrades['nu5'], 'inactive pool')
    return 'fixedPostNu62' if h >= upgrades['nu6_2'] else 'insecurePreNu62'


def coverage(journal, upgrades):
    result = {}
    for name, link in LINKS.items():
        occurrence = journal[name]
        expected = [revision(link.pool, coords[0], upgrades) for coords in (link.creation, link.spend)]
        equal([occurrence['created']['creatorRevision'], occurrence['selected']['revision']], expected,
              name + ' revision pair')
        result[name] = dict(creator=expected[0], spender=expected[1],
                            creatorEvidence='trusted-only' if expected[0] == 'insecurePreNu62' else 'conditional')
    return result


def challenge(hints, journal, events, upgrades):
    source = events['orchard']
    wire = [[action.nullifier.hex(), action.cmx.hex()] for (height, tx, _), (_, _, action) in source.items()
            if (height, tx) == (422, 1)]
    candidate = journal['candidate-422']
    rows = bundle_rows(hints)
    # In the journal the old value is bound at H413 creation and the new
    # one at H422 creation, independently of this spend's bundle total.
    values = [[0, journal['orchard-funded-fork']['created']['controlledValue']],
              [journal['orchard-post-fix']['created']['controlledValue'], 0]]
    net = installed(rows, candidate, wire, values)
    result = dict(assignedRows=rows, net=net, revisions=coverage(journal, upgrades), refusals={})

    def reject(name, stage, run):
        try:
            run()
        except QualificationError as error:
            require(str(error).startswith(stage), f'{name}: unrelated failure: {error}')
            result['refusals'][name] = stage
        else:
            raise ValueError(f'{name}: accepted a substituted observation')

    reject('same-net-other-row', 'opening owner', lambda: installed(rows[::-1], candidate, wire, values))
    reassigned = [dict(row, old=old, new=new) for row, (old, new) in zip(rows, reversed(values), strict=True)]
    reject('same-net-swapped-values', 'opening values', lambda: installed(reassigned, candidate, wire, values))
    reject('drop-dummy', 'Action coverage', lambda: installed(rows[1:], candidate, wire, values))
    changed = deepcopy(candidate)
    changed['actions'].reverse()
    for i, action in enumerate(changed['actions']):
        action['source']['actionIndex'] = i
    reject('swap-both-source-and-hint', 'original Action', lambda: installed(rows[::-1], changed, wire, values))
    changed = deepcopy(candidate)
    state = changed['monetary']['orchard']
    state.update(contribution=-2 * net, installed=state['parent'] - 2 * net)
    reject('charge-bundle-twice', 'installed coordinate', lambda: installed(rows, changed, wire, values))
    earlier = deepcopy(journal['orchard-older'])
    earlier['created']['creatorRevision'] = earlier['selected']['revision']
    reject('retroactive-creator-upgrade', 'orchard-older revision pair',
           lambda: coverage({**journal, 'orchard-older': earlier}, upgrades))
    return result
