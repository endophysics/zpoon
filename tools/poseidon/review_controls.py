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


LIFECYCLE = 'lifecycle-slice.json'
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
        for case, path, mutate, reason in CASES:
            member = workspace / case
            files = {k: root / k for k in original['members']}
            updated = copy.deepcopy(original)
            if mutate is None:
                del files[path], updated['members'][path]
            else:
                if path.endswith('.json'):
                    changed_json(member, root, path, mutate)
                else:
                    mutate(member, root, path)
                files[path], updated['members'][path] = member, identity(member)
            encoded = (json.dumps(updated, sort_keys=True, indent=2) + '\n').encode()
            variant = workspace / (case + '.tar.xz')
            sha = pack(variant, files, MANIFEST, encoded)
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
