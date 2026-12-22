"""Check deployment empty-append traces against independent primitive responses.

The frozen inputs are selected from the independently recorded campaign
compression inventories, not from replies in the deployment traces.  Their
provider answers are a primitive-meaning boundary, not a proof of Pedersen or
Sinsemilla correctness.  This reader is limited to the no-shielded-change
family of the deployment campaign.
"""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

import nu8_acceptance_trees as acceptance_trees
import v7_state_tree_reference as trees


_FIXTURE = (Path(__file__).resolve().parent.parent / 'fixtures' / 'nu8-acceptance' /
            'deployment-tree-primitives.json')
_FIXTURE_SHA256 = 'facbeb39f218b01d1d3b862f1205b95c15ec235a3bd3366ff325c87adf30b811'
_SOURCES = {
    'regressions/Campaign/compressions.json': 'e08816c83ddefc56bebb7fdec8b7379705c65d932871de8ac83b849118894311',
    'deployments/supplement/Campaign/compressions.json': '2dabb79905a0476dca95baa9ba194de9ab54ae80e7cef7d3864fed86dbde12fd',
}


@lru_cache(maxsize=1)
def _transcript():
    try:
        raw = _FIXTURE.read_bytes()
        if sha256(raw).hexdigest() != _FIXTURE_SHA256:
            raise ValueError('fixture digest')
        fixture = json.loads(raw)
        if (type(fixture) is not dict or set(fixture) != {'format', 'sources', 'records'} or
                fixture['format'] != 'nu8-deployment-tree-primitives-v1' or
                fixture['sources'] != _SOURCES):
            raise ValueError('fixture provenance')
        records = fixture['records']
        with trees.Trees(transcript=records):
            pass
        return records
    except (OSError, ValueError, TypeError, KeyError) as exc:
        raise ValueError('deployment tree primitive inventory: ' + str(exc)) from exc


def check(attempt, *, before, effects, candidate, fingerprint):
    """Consume both complete tree schedules, tied to the source and parent."""
    try:
        for pool in trees.POOLS:
            if type(effects[pool]['leaves']) is not list or effects[pool]['leaves']:
                raise ValueError('nonempty ' + pool + ' append outside deployment scope')
        acceptance_trees.check(attempt, before, effects, candidate, fingerprint, _transcript())
    except (KeyError, TypeError, IndexError, ValueError) as exc:
        raise ValueError('deployment tree trace: ' + str(exc)) from exc
