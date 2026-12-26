"""Independent staged Sapling signing readback for successful mixed frames."""

from itertools import groupby
from operator import itemgetter

from mixed_plan import receipts, require, same
from mixed_block_reference import _zip_layers
import v6_reference
import zip229_reference
import zip244_reference


def _layers(tree, job, ordinal, version):
    # Use the independent mixed-block ready frontier, not the observed batches.
    events = []
    _zip_layers(tree, ordinal, 'sapling', events, version=6 if version == 6 else None)
    for _, batch in groupby(events, itemgetter('batch')):
        requests, replies = [], []
        for event in batch:
            request = {k: event[k] for k in ('occurrence', 'index', 'stage', 'personalization', 'input')}
            if 'version' in event:
                request['version'] = event['version']
            request.update(job=job, request=3)  # common shielded signing context
            requests.append(request)
            replies.append(dict(request, digest=event['digest']))
        yield dict(requests=requests, replies=replies)


def check(row, item, expected_checks):
    """The caller authenticates the scheduled frame and computes checks from source.

    Use its assigned job number, not the job from an earlier capture of the same
    block. Legacy batches (including the second batch at H281) have no such work.
    """
    request = item['request']
    same(row['request']['job'], request['job'], 'Sapling signing job')
    same(row['redJubjub'], expected_checks, 'Sapling signing local checks')
    native = [r for r in receipts(item) if r['job']['kind'] == 6 and 'saplingAuthorization' in r]
    same([r['job'] for r in native], [c['job'] for c in expected_checks], 'Sapling signing job order')
    expected = []
    if expected_checks:
        raw = bytes.fromhex(request['sourceHex'])
        block, _ = v6_reference._block(raw, request['start'], request['limit'])
        for site, receipt in zip(expected_checks, native, strict=True):
            job = site['job']
            ordinal = job['txIndex']
            require(type(ordinal) is int and 0 <= ordinal < len(block['transactions']), 'Sapling signing ordinal')
            record = block['transactions'][ordinal]
            kind = record['classification']
            require(kind in ('v5', 'v6'), 'Sapling signing format')
            version, reader = (5, zip244_reference) if kind == 'v5' else (6, zip229_reference)
            tx = reader.parse(raw, *record['location'])
            require(tx.sapling_spends or tx.sapling_outputs, 'Sapling signing absent bundle')
            tree = reader.signature_tree(tx, dict(target='shielded', inputIndex=None, hashType=None,
                                                  previousOutputs=job['previousOutputs']))
            batch = receipt['saplingAuthorization']
            same([batch['format'], batch['sighash'], site['sighash']],
                 [version, tree['digest'], tree['digest']], 'Sapling signing source digest')
            expected.extend(_layers(tree, request['job'], ordinal, version))
    same(row.get('saplingTrace'), expected, 'Sapling signing transcript')
