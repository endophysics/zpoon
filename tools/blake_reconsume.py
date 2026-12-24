#!/usr/bin/env python3
"""Copy this file verbatim as evidence/reconsume.py. No code or executable from evidence is selected.

Run with -IB and an independently trusted NU8 checkout. --original is only for the
December pre-repair observations; it never upgrades a summary to raw probe evidence.
"""
import argparse
from pathlib import Path
import sys


def recovery(root):
    """The recovery records are unchanged originals in both deliveries, not new worker runs."""
    from observations import sha256
    from v7_digest_json import equal, load

    rows = []
    for case, digest, outcome in (
        ('check-h601', '9bc6a5661ba7ee4c7e9c79b09ae2d980b32e5801665055f376021fbeda9e6eb6',
         ['ok', '', 601, 1, 2]),
        ('poison-h602', '267187de1474a2188e7c08eb18ff41bc7fe1a674c5e3b01aa67751e9d22d737a',
         ['provider', 'recovery', 601, 0, 3]),
        ('healthy-h602', 'e1712245d7d2e51df5a91dc0d760a4eb4f20061f977cb72afbc1b4a50882b4a5',
         ['ok', '', 602, 1, 4]),
    ):
        path = root / 'recovery/nu8-selected/Campaign' / (case + '.json')
        row = load(path)
        if not isinstance(row, dict) or not equal([row.get(k) for k in
                ('status', 'reason', 'height', 'progress', 'generation')], outcome):
            raise ValueError('recovery outcome: ' + case)
        if sha256(path) != digest:
            raise ValueError('retained recovery observation: ' + case)
        rows.append(row)
    if not equal(rows[0]['observed'], rows[1]['observed']):
        raise ValueError('recovery publication on provider failure')


def measurement(path):
    from v7_digest_json import equal, load, loads

    rows = load(path / 'differential.json')['signatures']
    [row] = [r for r in rows if r['name'] == 'kat-second-counter-in-layer-0']
    for name, expected in (('request', dict(row['request'], operation='verify')), ('output', row['actual'])):
        raw = (path / f'memory-{name}.jsonl').read_bytes()
        if (not raw.endswith(b'\n') or raw.count(b'\n') != 1 or b'\r' in raw
                or not equal(loads(raw.decode('utf-8')), expected)):
            raise ValueError('recorded memory probe ' + name)


def verify(root, *, legacy):
    import blake_mutations
    import bonsai_acceptance_qualification as acceptance
    import bonsai_concrete_qualification as concrete
    import bonsai_selection_qualification as selection
    import bonsai_vm_qualification as vm
    from bonsai_programs import check_prefix, validate_ids
    from v7_digest_json import load

    blake_mutations.verify_retained(root, legacy=legacy)
    signed = root / 'bonsai'
    ids = load(signed / 'identities.json')
    validate_ids(ids)
    concrete.verify_retained(signed, ids, legacy=legacy)
    if legacy:
        measurement(signed)
    vm.verify_retained(signed, ids, legacy=legacy)
    check_prefix(signed / 'worker/Prefix-complete')
    acceptance.verify_retained(signed, ids, legacy=legacy)
    selection.verify_retained(signed, ids, legacy=legacy)
    recovery(root)
    if legacy:
        print('Original: BLAKE2s per-mutant stdout unavailable; acceptance JSONL reconstructed; no selection wire capture.')
    print('Retained: primitive witnesses, 45 hashes, 56 signatures, 11 VM cases, acceptance and selection through H602.')
    print('Original Ironwood observations: provider refusal preserved H601; retry advanced to H602.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('nu8', type=Path, help='trusted NU8 source directory')
    parser.add_argument('--evidence', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--original', action='store_true')
    args = parser.parse_args()
    sys.path.insert(0, str((args.nu8 / 'tools').resolve(strict=True)))
    verify(args.evidence.resolve(strict=True), legacy=args.original)


if __name__ == '__main__':
    main()
