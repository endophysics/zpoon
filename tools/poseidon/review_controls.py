"""Run the archive's reader in an empty Darwin sandbox and reseal semantic counterexamples."""

import argparse
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from poseidon.review import CONSUMER, CONSUMER_LOG, MANIFEST, identity
from review_transport import archive_files, load, pack, require, unpack


def changed_json(out, original, path, mutate):
    value = load(original / path)
    mutate(value)
    out.write_text(json.dumps(value, sort_keys=True, indent=2) + '\n')


def wrong_occurrence(doc, index):
    routes = doc['healthy-continuation']['routes']
    routes[0]['interval'] = routes[index]['interval']


def bad_insertion(doc):
    doc['candidate-424']['actions'][0]['insertion']['start'] = 424
    doc['orchard-funded-fork']['selected']['insertion']['start'] = 424


def bad_tip(doc):
    doc['healthy-continuation']['scope']['tip'] = doc['funded-restored']['scope']['tip']


def bad_publication(doc):
    doc['funded-restored']['owner'] = doc['funded-canonical']['owner']


def bad_signature(doc):
    doc[0]['spends'][0] = False


def remove_runtime(out, original, path):
    prefix = 'IRONWOOD-AUDIT ["runtime",'
    lines = (original / path).read_text().splitlines(keepends=True)
    surviving = [line for line in lines if not line.startswith(prefix)]
    require(len(surviving) < len(lines), 'test did not remove runtime rows')
    out.write_text(''.join(surviving))


def missing_outcome(out, original, path):
    out.write_text(''.join((original / path).read_text().splitlines(keepends=True)[:-1]))


def changed_source(out, original, path):
    out.write_text((original / path).read_text() + '\n-- independently resealed, different audited source\n')


def wrong_action_span(doc, field):
    rows = doc['candidate-424']['actions']
    for row in (rows[0], doc['orchard-funded-fork']['selected']):
        row['sourceSpans'][field] = rows[1]['sourceSpans'][field]


def reference_substitution(out, original, path):
    control = load(original / 'controls.json')['28-partial-rows']['observed']
    value = load(original / path)
    if path == CHECKED:
        scope = value['implementation']
        scope['28-partial-rows'] = scope.pop('scalar-modulus-first') | {'altered': control}
    else:
        del value['scalar-modulus-first']
        value['28-partial-rows'] = control
    out.write_text(json.dumps(value, sort_keys=True, indent=2) + '\n')


def unrelated_diagnostic(doc):
    doc[0]['data'] = 'Type mismatch\n  0\nhas type\n  Nat\nbut is expected to have type\n  Bool'


def strip_producer(doc):
    for k in set(doc) - {'profile'}:
        del doc[k]


def changed_artifact(doc, *, all_edges=False):
    target = 'Ironwood.Circuits.Specs.Pallas'
    alias = next(row for row in doc['bindings'] if row['module'] == 'Zcash.Primitives.Poseidon')
    rows = [row for row in doc['bindings'] if row['module'] == target and
            (all_edges or row['phase'] == 'ordinary')]
    require(len(rows) > 1, 'test needs repeated resolved Pallas imports')
    for row in rows if all_edges else rows[:1]:
        row['artifact_sha256'] = alias['artifact_sha256']


def remove_companion(doc):
    row = next(row for row in doc['bindings'] if row['module'] == 'Init' and row['phase'] == 'ordinary')
    del row['regions']['.sig']


LIFECYCLE = 'lifecycle-slice.json'
CHECKED = 'controls-checked/controls.json'
VARIANTS = 'controls-checked/altered-arithmetic.json'
CASES = (
    ('same-status-other-action', LIFECYCLE, lambda d: wrong_occurrence(d, 1), 'exact fork interval occurrence'),
    ('same-status-other-pool', LIFECYCLE, lambda d: wrong_occurrence(d, 2), 'exact fork interval occurrence'),
    ('wrong-exact-insertion-bounds', LIFECYCLE, bad_insertion, 'exact insertion interval'),
    ('missing-ordered-predecessor', LIFECYCLE, lambda d: d['candidate-424']['actions'][1]['precedingCandidate']['events'].clear(),
     'exact ordered pool predecessors'),
    ('wrong-healthy-tip', LIFECYCLE, bad_tip, 'exact funded fork scope'),
    ('reused-publication', LIFECYCLE, bad_publication, 'exact funded fork scope'),
    ('wrong-installed-balance', LIFECYCLE, lambda d: d['candidate-424']['monetary']['orchard'].__setitem__('installed', 0),
     'installed signed pool contribution'),
    ('wrong-sdk-authorization', 'sdk-verified.json', bad_signature, 'proof, exact public nullifiers or authorization'),
    ('empty-audit-sources', 'audit/Poseidon.sources.json', dict.clear, 'exact audit source map differs'),
    ('arithmetic-runtime-rows-removed', 'audit/Poseidon.log', remove_runtime, 'missing executable body'),
    ('bridge-runtime-rows-removed', 'audit/PoseidonBridge.log', remove_runtime, 'incomplete runtime lowering'),
    ('changed-audited-source', 'source/lean/Zcash/Primitives/Poseidon.lean', changed_source, 'full audit inventory differs'),
    ('missing-consumer', CONSUMER, None, 'missing or unexpected review member'),
    ('consumer-compiled-failure', CONSUMER, lambda d: d.__setitem__('compiled', 'failed'), 'detached consumer outcome'),
    ('consumer-missing-linked-result', CONSUMER_LOG, missing_outcome, 'detached consumer diagnostics or paired outcomes'),
    ('consumer-incomplete-source-graph', CONSUMER, lambda d: d['sources'].pop('PoseidonClient'), 'exact source graph'),
    ('reference-only-profile-substitution', (CHECKED, VARIANTS), reference_substitution,
     'executed altered profile inventory'),
    ('wrong-unchanged-profile-case', CHECKED, lambda d: d['implementation']['scalar-modulus-first'].__setitem__(
        'original', d['implementation']['constants-shifted']['original']),
     'executed behavior controls and their unchanged cases'),
    ('unrelated-type-mismatch', 'controls-checked/poseidonCompatible.diagnostics.json', unrelated_diagnostic,
     'missing-compatibility premise diagnostic'),
    ('remove-excluded-executables', MANIFEST, lambda d: d.pop('executablesExcluded'),
     'complete original execution provenance'),
    ('remove-lean-module-identities', MANIFEST, lambda d: d.pop('moduleArtifactsExcluded'),
     'complete original execution provenance'),
    ('rebind-excluded-sdk-identity', MANIFEST, lambda d: d['executablesExcluded']['sdkObserver'].__setitem__(
        'sha256', d['executablesExcluded']['arithmeticProbe']['sha256']), 'complete original execution provenance'),
    ('profile-only-lifecycle-producer', 'producer.json', strip_producer, 'complete original lifecycle producer provenance'),
    ('remove-lifecycle-log-identity', 'lifecycle-state.json', lambda d: d['originalSha256'].pop('branchOutput'),
     'immutable retained member identity: lifecycle-state.json'),
    ('consumer-one-artifact-rebound', CONSUMER, changed_artifact,
     'inconsistent resolved artifact and companions: Ironwood.Circuits.Specs.Pallas'),
    ('consumer-one-companion-removed', CONSUMER, remove_companion,
     'inconsistent resolved artifact and companions: Init'),
    ('consumer-all-artifact-edges-rebound', CONSUMER, lambda d: changed_artifact(d, all_edges=True),
     'immutable retained member identity: consumer-observation.json'),
    ('wrong-enclosing-action-span', LIFECYCLE, lambda d: wrong_action_span(d, 'action'),
     'exact original Action span, fields and separate authorization signature'),
    ('wrong-action-field-span', LIFECYCLE, lambda d: wrong_action_span(d, 'nullifier'),
     'exact original Action span, fields and separate authorization signature'),
    ('wrong-separate-signature-span', LIFECYCLE, lambda d: wrong_action_span(d, 'signature'),
     'exact original Action span, fields and separate authorization signature'),
)


def challenge(archive, manifest_sha, scratch, denied):
    with tempfile.TemporaryDirectory(dir=scratch) as name:
        workspace = Path(name)
        root, empty = workspace / 'authentic-reader', workspace / 'empty'
        unpack(archive, root, MANIFEST, manifest_sha)
        empty.mkdir()
        original = load(root / MANIFEST)
        require(archive_files(root) == original['members'].keys() | {MANIFEST} and
                all(identity(root / k) == v for k, v in original['members'].items()),
                'authentic reader bootstrap inventory')
        tools = root / 'source/tools'
        policy = '(version 1)(allow default)(deny network*)' + ''.join(
            '(deny file-read* (subpath ' + json.dumps(str(d)) + '))' for d in denied)
        invoke = ['/usr/bin/sandbox-exec', '-p', policy, '/usr/bin/env', '-i',
                  f'PYTHONPATH={tools}', sys.executable, '-BSs']
        probe = ('from pathlib import Path\nfrom sys import argv\n'
                 'for path in argv[1:]:\n try: (Path(path)/"lean/Zcash.lean").read_bytes()\n'
                 ' except PermissionError: pass\n else: raise SystemExit("source checkout was readable")\n')
        subprocess.run([*invoke, '-c', probe, *map(str, denied)], cwd=empty, check=True, timeout=10)
        def run(path, sha):
            result = subprocess.run([*invoke, '-m', 'poseidon.review', 'verify', str(path),
                                     '--manifest-sha256', sha, '--scratch', str(workspace)],
                                    cwd=empty, text=True, capture_output=True, timeout=30)
            return result
        baseline = run(archive, manifest_sha)
        require(baseline.returncode == 0, 'authentic isolated reader: ' + baseline.stderr)
        cases = {}
        for case, target, mutate, reason in CASES:
            files = {k: root / k for k in original['members']}
            updated = copy.deepcopy(original)
            if target == MANIFEST:
                mutate(updated)
            else:
                paths = (target,) if isinstance(target, str) else target
                for index, path in enumerate(paths):
                    member = workspace / f'{case}-{index}'
                    if mutate is None:
                        del files[path], updated['members'][path]
                    else:
                        if len(paths) == 1 and path.endswith('.json'):
                            changed_json(member, root, path, mutate)
                        else:
                            mutate(member, root, path)
                        files[path], updated['members'][path] = member, identity(member)
            encoded = (json.dumps(updated, sort_keys=True, indent=2) + '\n').encode()
            variant = workspace / (case + '.tar.xz')
            sha = pack(variant, files, MANIFEST, encoded)
            require(sha != manifest_sha, f'{case}: control made no change')
            result = run(variant, sha)
            require(result.returncode != 0 and not result.stdout and reason in result.stderr,
                    f'{case}: expected {reason!r}: {result.stdout} {result.stderr}')
            cases[case] = {'rejected': reason, 'manifestSha256': sha, 'archiveSha256': identity(variant)['sha256']}
            variant.unlink()
        return {'detached': json.loads(baseline.stdout), 'resealedControls': cases,
                'isolation': 'archive-owned Python code; empty working directory and environment except PYTHONPATH; '
                             'network and named source checkout reads denied'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--manifest-sha256', required=True)
    parser.add_argument('--scratch', type=Path, required=True)
    parser.add_argument('--deny-checkout', type=Path, required=True, action='append')
    args = parser.parse_args()
    result = challenge(args.archive.resolve(), args.manifest_sha256, args.scratch.resolve(),
                       [p.resolve() for p in args.deny_checkout])
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
