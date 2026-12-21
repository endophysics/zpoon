"""Selected legacy-check boundary, not entrance to an interpreter or a transaction.

Source and observed contracts differ on a *reached* prohibited demand. The rows
supply decoded events; there is no assertion that a particular script reaches one.
"""
from modern_transaction import BRANCHES


def source(event):
    # ZIP 244 S.2a, inherited by V6. ZIP 248's separate format rule precedes demand.
    if event['version'] == 7 and event['mode'] != 'ordinary':
        return 'terminal-all-only'
    if not event['demand']:
        return 'unreached'
    if event['mode'] in ('undefined', 'missing'):
        return 'terminal-demand'
    return 'success' if event['primitive'] else 'local-invalid'


def cases(root):
    # Explicit, independently reviewed implementation outcomes. All events assume
    # a nonempty signature; no-demand here is an earlier key-check short circuit.
    legacy = [('ordinary', True, True, 'success'), ('ordinary', True, False, 'local-invalid'),
              ('undefined', True, True, 'local-no-digest'), ('missing', True, True, 'local-no-digest'),
              ('undefined', False, True, 'unreached'), ('single', True, True, 'success')]
    contexts = [(5, 'nu5'), (5, 'nu7'), (6, 'nu63'), (6, 'nu7')]
    if 'nu8' in BRANCHES:
        contexts += [(5, 'nu8'), (6, 'nu8'), (7, 'nu8')]
    for version, epoch in contexts:
        for mode, demand, primitive, outcome in legacy:
            if version == 7 and mode != 'ordinary':
                outcome = 'terminal-all-only'
            request = dict(version=version, epoch=epoch, mode=mode, demand=demand, primitive=primitive)
            if source(request) != ('terminal-demand' if outcome == 'local-no-digest' else outcome):
                raise ValueError('incorrect source/implementation callback distinction')
            suffix = 'unreached' if not demand else ('invalid' if not primitive else mode)
            yield f'v{version}-{epoch}-{suffix}', request, dict(
                status='ok', callback=outcome not in ('unreached', 'terminal-all-only'),
                primitive=outcome in ('success', 'local-invalid'), outcome=outcome)
    for version, epoch in [(5, 'canopy'), (6, 'nu62'), (7, 'nu7')]:
        yield f'v{version}-{epoch}-inactive', dict(version=version, epoch=epoch, mode='ordinary',
            demand=True, primitive=True), dict(status='precondition', stage='format-era')
