#!/usr/bin/env python3
"""Reconsume the qualified H600 lanes and typed transport controls, without binaries.

Use after verifying the external selection and the individual regression and
live inventories. The temporary combined view is for cross-lane semantic
challenges only: it is not an original six-session production campaign.
"""
import argparse
import json
from pathlib import Path
import tempfile

import nu8_acceptance_campaign as campaign
from nu8_acceptance_campaign import digest, require
from nu8_acceptance_exact import exact
from nu8_reports import logical_file
import nu8_deployment_live as live
import nu8_deployment_regressions as regression
from nu8_transport_integration import continued, unpublished


def load(path):
    return json.loads(path.read_bytes())


def transport(folder, blocks, read):
    def response(name):
        return logical_file(folder / (name + '.json'))

    def exchange(name, before, block, detach=0):
        raw = load(folder / (name + '.request.json'))
        exact(raw, dict(op='switch', session=before['session'], generation=before['generation'],
                        blocks=[block], detach=before['issued'][:detach]), name + ': request scope')
        return response(name)

    before = exchange('h600', response('initial'), blocks['h600'])
    exact(before['observed'], read('h600')['observed'], 'transport predecessor')
    control = read('h601')
    provider = ('process', 'malformed', 'cardinality', 'unknown', 'unknown-code', 'provider', 'outside',
                'wrong-site', 'empty', 'extra', 'legacy', 'contradictory', 'duplicate', 'truncated', 'surplus')
    faults = [(name, 'provider', 'shielded: provider') for name in provider] + [
        ('capability', 'operational', 'shielded capability'), ('foreign', 'stale', 'shielded association'),
        ('operational', 'operational', 'shielded provider'), ('unsupported', 'unsupported', 'shielded request'),
        ('rejected', 'rejected', 'shielded input'), ('false-receipt', 'rejected', 'shielded authorization')]
    for name, status, reason in faults:
        failed = exchange(name, before, blocks['h601'], int(before['height'] == 601))
        exact([failed['status'], failed['reason']], [status, reason], name + ': refusal')
        unpublished(name, before, failed)
        if name == 'false-receipt':
            require(any(call['accepted'] is False for row in failed['attempts'][0]['shielded']
                        for call in row['response']['calls']), 'missing negative verification receipt')
        before = exchange('healthy-' + name, failed, blocks['h601'], int(failed['height'] == 601))
        continued(name, failed, before, control)
    bad = exchange('bad-legacy-auth', before, blocks['h601-bad-legacy-auth'], 1)
    unpublished('legacy', before, bad)
    require(bad['status'] == 'rejected' and not any('shielded' in a or 'recovery' in a for a in bad['attempts']),
            'bad legacy prerequisite')
    continued('legacy', bad, exchange('healthy-after-legacy', bad, blocks['h601'], 1), control)
    for bound, status, reason in [('request', 'operational', 'shielded representation'),
                                  ('output', 'operational', 'shielded representation'),
                                  ('timeout', 'operational', 'shielded timeout'),
                                  ('unsupported', 'unsupported', 'shielded request')]:
        prefix = 'bounded-' + bound + '-'
        start = exchange(prefix + 'h600', response(prefix + 'initial'), blocks['h600'])
        exact(start['observed'], read('h600')['observed'], prefix + 'predecessor')
        failed = exchange(prefix + 'failure', start, blocks['h601'])
        unpublished(bound, start, failed)
        exact([failed['status'], failed['reason']], [status, reason], prefix + 'classification')
        continued(bound, failed, exchange(prefix + 'healthy', failed, blocks['h601']), control)
    initial = response('header-initial')
    raw = bytearray.fromhex(blocks['h600']['sourceHex'])
    raw[100:104] = bytes(4)
    cheap = exchange('header-cheap', initial, dict(blocks['h600'], sourceHex=raw.hex()))
    unpublished('cheap', initial, cheap)
    exact([cheap['status'], cheap['reason']], ['rejected', 'header context'], 'permanent header fault')
    late = exchange('header-timeout', cheap, blocks['h600'])
    unpublished('timeout', cheap, late)
    exact([late['status'], late['reason']], ['operational', 'Equihash timeout'], 'header timeout')
    healed = exchange('header-healthy', late, blocks['h600'])
    exact([healed['status'], healed['generation'], healed['observed']],
          ['ok', late['generation'] + 1, read('h600')['observed']], 'header continuation')
    sample = response('native-invalid')
    request = response('healthy-process')['attempts'][0]['shielded'][0]['request']
    request['bundle']['actions'][0]['nf'] = 'ff' * 32
    exact(sample['request'], request, 'native input')
    exact(sample['response']['request'], request, 'native association')
    failure = sample['response']['failure']
    exact([failure[k] for k in ('kind', 'code', 'site', 'index')],
          ['invalid', 'field-encoding', 'actions.nf', 0], 'native refusal source')
    return {name: status for name, status, _ in faults}


def review(evidence, suffix, worker, *, legacy_reports=False):
    primary, secondary = evidence / 'regressions', evidence / 'deployments/supplement'
    groups = regression.sessions()
    extra = {k: v for k, v in campaign.sessions().items() if k.startswith('live-')}
    blocks = regression.originals(primary) | live.originals(secondary, suffix, extra)
    programs = load(primary / 'Campaign/identity.json')['programs']
    exact(programs['worker'], worker, 'unexpected mixed worker')
    records = {}
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / 'Campaign').mkdir()
        for scope, sessions in ((primary, groups), (secondary, extra)):
            folder = scope / 'Campaign'
            identity = load(folder / 'identity.json')
            wanted = programs if scope == primary else {k: v for k, v in programs.items() if k != 'controls'}
            exact(identity['programs'], wanted, 'inconsistent program identities')
            names = campaign.expected_files(sessions, legacy_reports=legacy_reports) - {'identity.json'}
            if legacy_reports:
                require(not any((folder / campaign.reply_capture(name)).exists() for name in sessions),
                        'legacy mode cannot discard framed evidence')
            exact(identity['files'], {f: digest(folder / f) for f in names | {'compressions.json'}}, 'inventory')
            for name in names:
                (root / 'Campaign' / name).symlink_to(folder / name)
            for family in ('LivePrefix', 'ShieldedFixtures', 'MixedFixtures', 'Prefix-complete'):
                (root / family).mkdir(exist_ok=True)
                for src in (scope / family).glob('*'):
                    if not src.is_file():
                        continue
                    dest = root / family / src.name
                    if dest.exists():
                        exact(digest(src), digest(dest), 'contradictory campaign source')
                    else:
                        dest.symlink_to(src)
            for row in load(folder / 'compressions.json'):
                exact(row, records.setdefault(campaign.runtime._key(row), row), 'contradictory primitive response')

        def read(name):
            return logical_file(root / 'Campaign' / (name + '.json'))

        transcript = list(records.values())
        known, jobs, rounds = campaign.verify_sessions(root, blocks, groups | extra, read, transcript,
                                                       legacy_reports=legacy_reports)
        exact(set(known), set(campaign.VERSIONS) | {'h599', 'live-h599', 'funded-h599'}, 'required positive')
        controls = campaign.challenges.controls(root, blocks, read, known, transcript)
        outcomes = transport(evidence / 'run/transport', blocks, read)
    return dict(qualified='recorded-observations', boots=len(groups | extra),
                cases=sum(map(len, (groups | extra).values())), attempts=jobs, tree_rounds=rounds,
                projections=sorted(known), primitive_inputs=len(records), reader_controls=controls,
                transport=outcomes, workerSha256=worker, consumer=digest(Path(__file__)),
                native_reexecuted_by_verifier=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--evidence', type=Path, required=True)
    parser.add_argument('--suffix-sha256', required=True)
    parser.add_argument('--worker-sha256', required=True)
    parser.add_argument('--legacy-reports', action='store_true', help='verify older logical-only campaigns')
    args = parser.parse_args()
    print(json.dumps(review(args.evidence.resolve(strict=True), args.suffix_sha256, args.worker_sha256,
                            legacy_reports=args.legacy_reports), sort_keys=True))
