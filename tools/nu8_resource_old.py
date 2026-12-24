"""Independent original-byte V5/V6 Script trials for the resource reader.

This is the measured SIGHASH_ALL domain of the legacy VM reference, not a
replacement consensus interpreter.  Previous outputs must already have been
independently resolved against the parent inventory by the caller.
"""
import typed_coin_reference as coins
import v7_legacy_reference as legacy
import zip229_reference as v6
import zip244_reference as v5


def _frontiers(tree):
    """BLAKE input nodes in the maintained staged frontier order.

    Staged.runM submits all currently ready nodes in left-to-right tree order,
    then advances to the next frontier. Each tree node is hashed exactly once.
    """
    done = set()

    def ready(node, frontier):
        if id(node) in done:
            return
        children = node['children']
        if all(id(child) in done for child in children):
            frontier.append(node)
        else:
            for child in children:
                ready(child, frontier)

    while id(tree) not in done:
        frontier = []
        ready(tree, frontier)
        if not frontier:
            raise ValueError('old Script digest tree has no ready frontier')
        yield frontier
        done.update(map(id, frontier))


def jobs(occurrences, frames, rows):
    """Reconstruct all reached old jobs and single-pass digest work.

    `events` are the complete VM transcript including failed candidate attempts;
    `messages` contains one staged full-tree schedule per reached verify event,
    including false signature trials. A failure ends the old collector's walk.
    """
    result = []
    for ordinal, (occ, frame, row) in enumerate(zip(occurrences, frames, rows, strict=True)):
        version, txid, coinbase, points, outputs, detail = frame
        if version not in (5, 6) or coinbase:
            continue
        raw = bytes.fromhex(occ['rawHex'])
        q = {'id': 'resource-old', 'epoch': str(int.from_bytes(raw[8:12], 'little')),
             'job': '1', 'budget': '2000000'}
        original = {'source': {'bytes': raw.hex(), 'start': '0', 'limit': str(len(raw))},
                    'ordinal': str(ordinal), 'selection': None}
        if coins._frame(q, original) != frame:
            raise ValueError('old Script frame does not match original occurrence')
        if (row['ordinal'], row['version'], row['txid'], row['coinbase']) != (
                str(ordinal), str(version), txid, coinbase):
            raise ValueError('old Script resolution does not match occurrence')
        inputs = detail['transparent']['inputs']
        spent = row['spent']
        if len(points) != len(inputs) or len(inputs) != len(spent):
            raise ValueError('old Script previous-output cardinality')
        for (digest, index, kind), coin in zip(points, spent, strict=True):
            if (kind, coin['kind'], coin['hash'], int(coin['index'])) != ('legacy', 'legacy', digest, index):
                raise ValueError('old Script previous-output association')
        previous = [{'value': int(coin['value']), 'scriptPubKey': coin['script']} for coin in spent]
        ref = v5 if version == 5 else v6
        parsed = ref.parse(raw)
        for index, (source, coin) in enumerate(zip(inputs, spent, strict=True)):
            context = {'target': 'transparent', 'inputIndex': index, 'hashType': 1,
                       'previousOutputs': previous}
            tree = ref.signature_tree(parsed, context)
            unlock, lock = source['scriptSig']['wireHex'], coin['script']
            execution = legacy.execute({'unlock': unlock, 'lock': lock,
                'lockTime': detail['lockTime']['value'], 'sequence': source['sequence']['value'],
                'inputIndex': index, 'outputCount': len(outputs), 'message': tree['digest']})
            outcome = execution['status']
            if outcome not in ('ok', 'falseTop'):
                raise ValueError('old Script outside measured domain: ' + outcome)
            trials = [event for event in execution['events'] if event['kind'] == 'verify']
            if any(event['tag'] != 1 for event in trials):
                raise ValueError('old Script outside measured SIGHASH_ALL domain')
            verifies = len(trials)
            # The old collector invokes messageM again for every candidate,
            # including failed candidates; no root is shared across trials.
            layers = list(_frontiers(tree)) if verifies else []
            messages = [len(node['input']) // 2 for layer in layers for node in layer] * verifies
            result.append({'transaction': ordinal, 'input': index, 'version': version,
                           'unlock': unlock, 'lock': lock, 'events': execution['events'],
                           'outcome': outcome, 'messages': messages, 'layers': layers})
            if outcome != 'ok':
                return result
    return result
