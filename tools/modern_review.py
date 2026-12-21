"""Join dated decisions to the existing discrepancy/claim graph; no second status list."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path


DECISION = 'decisions/modern-conformance.json'
SELECTED = '43811e7e1f1f7e15e06109b7dae1daf7ae3f24e5ee573a75b26ef5c8873310c7'


def decision(root: Path) -> dict:
    raw = (root / DECISION).read_bytes()
    if sha256(raw).hexdigest() != SELECTED:
        raise ValueError('modern selection is not the reviewed handoff')
    value = json.loads(raw)
    configured = value['deployment']['configured']
    if sha256((root / configured['base']).read_bytes()).hexdigest() != configured['sha256']:
        raise ValueError('configured comparison profile differs from selection')
    return value


def attach(root: Path, discrepancies: list, rules: list) -> None:
    selected = decision(root)
    review = json.loads((root / 'decisions/modern-review.json').read_bytes())
    rows = review.pop('records')
    if (review['decision'] != selected['id'] or review['checked'] != selected['observationDate']
            or {'discrepancy:' + key for key in rows} != {d['id'] for d in discrepancies}):
        raise ValueError('review must cover exactly the current discrepancy inventory at the selected revision')
    for entry in discrepancies:
        row = rows[entry['id'].removeprefix('discrepancy:')]
        if set(row) != {'authority', 'implementation', 'classification', 'condition'} or not all(row.values()):
            raise ValueError(f"missing authority, comparison or conditions for {entry['id']}")
        affected = {rule['id']: [claim['id'] for claim in rule.get('claims', [])]
                    for rule in rules if entry['id'] in rule.get('discrepancies', [])}
        entry['review'] = {**review, **row, 'selectionSha256': SELECTED,
                           'zips': selected['zips']['revision'], 'zebra': selected['zebra']['revision'],
                           'affected': affected}
