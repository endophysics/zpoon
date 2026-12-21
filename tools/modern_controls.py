"""Faults in retained component observations, not mutations of a third-party node."""
from copy import deepcopy

from modern_conformance import compare, replies, require_equal, selection


def challenge(rows, observations):
    frozen = list(replies(rows))
    sent = [r for r, _ in rows]
    compare(rows, sent, frozen, observations)
    indices = {r['id']: i for i, r in enumerate(sent)}
    cells = selection(rows)
    killed = {}

    def expect(name, action):
        try:
            action()
        except ValueError as exc:
            killed[name] = str(exc)
        else:
            raise ValueError(f'undetected evidence fault: {name}')

    def fault(name, case, path, replacement, *, request=False, coupled=False):
        i = indices[case]
        # Only the targeted row changes. In a coupled fault the reporter's
        # expected row changes too; it is not the independent selection.
        changed = list(sent if request else observations)
        changed[i] = deepcopy(changed[i])
        item = changed[i]['input' if request else 'result']
        for key in path[:-1]:
            item = item[key]
        key = path[-1]
        item[key] = replacement(item[key]) if callable(replacement) else replacement
        expect(name, lambda: compare(rows, changed if request else sent, changed if coupled else frozen,
                                     observations if request else changed))

    fault('wrong-revision', 'capabilities', ['revision'], '0' * 40)
    fault('terminal-as-local', 'callback/v5-nu5-undefined', ['outcome'], 'terminal-demand')
    fault('absent-as-invalid', 'callback/v6-nu63-missing', ['outcome'], 'local-invalid')
    fault('premature-demand', 'callback/v6-nu7-unreached', ['callback'], True)
    fault('ordinary-fail-closed', 'callback/v5-nu7-ordinary', ['outcome'], 'local-invalid')
    fault('historical-fallback', 'capabilities', ['revision'], '534549fe6b4c851b4785515fd03380cbea9e1a23')
    fault('missing-operation', 'capabilities', ['operations'], lambda ops: ops[:-1])
    fault('ignored-activation-override', 'difficulty/window-activation', ['nu7Activation'], 1001, request=True)
    fault('source-and-reporter-coupled', 'difficulty/short-window-h102-discrepancy', ['bits'], 0x03040000,
          coupled=True)
    fault('timeout-as-refusal', 'transaction/v5-truncated', ['status'], 'timeout')
    fault('unsupported-as-refusal', 'transaction/v5-truncated', ['status'], 'unsupported')
    stale = deepcopy(cells)
    stale['cases']['transaction/v6-continuation']['expected'] = '0' * 64
    expect('stale-vectors', lambda: require_equal(stale, cells, 'selection'))
    changed = list(observations)
    changed[-1] = changed[1]
    expect('same-count-replacement', lambda: compare(rows, sent, frozen, changed))
    if 'shielded/sapling-positive' in indices:
        calls = observations[indices['shielded/sapling-positive']]['result']['calls']
        signature = next(i for i, row in enumerate(calls) if row['role'] == 'spendSignature')
        fault('unused-reconstructed-message', 'shielded/sapling-positive',
              ['calls', signature, 'args', 'message'], '00' * 32)
        fault('swapped-spent-coins', 'transparent/legacy_second_site', ['legacy'], lambda coins: coins[::-1])
        for k, coordinate in [(6, 'nsm'), (7, 'fdldf')]:
            fault('ignored-' + coordinate, 'economics/mainnet-fdldf-valid',
                  ['transaction', 'coinbase_checks', 'effects', 'installed', k], 0)
        fault('omitted-residual-coin', 'state/mixed-typed-spends-and-creations', ['coins'], lambda coins: coins[:-1])
        fault('installed-after-refusal', 'history/unlinked-then-mixed-continuation',
              ['steps', 1, 'history', 'peaks'], [])
        fault('changed-parent-frontier', 'state/ironwood-nonempty-parent', ['ironwood_leaves'], lambda leaves: leaves[1:])
        fault('wrong-in-block-creator', 'cut/mixed-601', ['rows', 2, 'spent', 0, 'creator'], 0)
        fault('dropped-ironwood-nullifier', 'cut/mixed-601', ['nullifiers'], lambda rows: rows[:-1])
        fault('ignored-pq-spend', 'cut/mixed-602', ['rows', 1, 'spent'], [])
        fault('unsupported-reported-rejected', 'shielded/unselected-revision', ['status'], 'refused')
    return killed
