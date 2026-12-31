"""Issue or reconsume retained resource observations, never rebuild or launch an actor."""
import argparse
from contextlib import closing
from pathlib import Path

import nu8_resource_readback as reader
import nu8_resource_script as scripts
import nu8_resource_wire as framing
import review_transport as transport
from bonsai_session import MAX_FRAME
from nu8_reports import report_file
from nu8_selection_scenarios import wire
from observations import sha256, source_digest
from v7_digest_json import load

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'manifest.json'
GROUPS = {'mixed': ('native-r', 'local-r'), 'current': ('current-native', 'current-local'),
          'branches': ('selection-r', 'funded-r', 'shared-r', 'unshared-r', 'debug-native'),
          'components': ('script-final', 'wire-cost'),
          'timeouts': ('native', 'local', 'funded', 'retained', 'shared', 'unshared')}
READERS = ['nu8_resource_' + s + '.py' for s in ('review', 'readback', 'counts', 'campaign', 'instrument',
                                                'audit', 'script', 'wire', 'old', 'schedule', 'frames')]
READERS += ['bonsai_session.py', 'nu8_reports.py']


def readers():
    return {f: sha256(ROOT / 'tools' / f) for f in READERS}


def members(root, scope):
    files = {}
    def add(name):
        path = root / name
        if path.is_dir():
            for item in transport.archive_files(path):
                add(name + '/' + item)
        else:
            files[name] = path
    for name in ('audit1', 'pins/earlier-providers.json', 'pins/SigningExec.lean', 'pins/build.json'):
        add(name)
    if scope == 'components':
        add('pins/legacy-requests.jsonl')
        add('script-final-summary.json')
    else:
        add('probes1/sites.json')
        add('original-probes/sites.json')
        add('inputs/cases.json')
        for origin in ('Prefix-complete', 'LivePrefix'):
            for name in ('initialize.jsonl', 'advance.jsonl', 'h599.json'):
                add(f'inputs/{origin}/{name}')
        for key in load(root / 'inputs/cases.json'):
            if key.startswith('new-'):
                add(f'inputs/Generated/{key[4:]}.json')
            elif key != 'h600-local-future':
                add(f'inputs/MixedFixtures/{key}.raw')
    if scope == 'timeouts':
        add('pins/timeout-producer.py')
    for key in GROUPS[scope]:
        add(key)
        if scope == 'timeouts':
            add(key + '.log')
        elif scope != 'components':
            add(f'summaries/{key}.json')
    return files


def issue(root, archive, scope):
    files = members(root, scope)
    manifest = dict(scope=scope, readers=readers(), producer='retained NU8 observations; excluded worker and provider binaries',
                    contract=load(ROOT / 'requirements/current-contract.json')['digest'],
                    inputs=list(GROUPS[scope]), files={k: sha256(p) for k, p in files.items()})
    anchor = transport.pack(archive, files, MANIFEST, wire(manifest))
    transport.require(archive.stat().st_size <= 200_000_000, 'archive too large')
    print(anchor)


def check_members(folder, manifest):
    expected = manifest['files']
    reader.same(transport.archive_files(folder), set(expected) | {MANIFEST}, 'archive membership')
    for name, value in expected.items():
        reader.same(sha256(folder / name), value, 'member ' + name)


def provenance(folder, key, timeout):
    run = load(folder / key / 'run.json')
    rows = load(folder / key / 'producer.json')
    reader.same(source_digest(rows), run['sourceSha256'], 'producer source inventory')
    sources = dict(rows)
    build = load(folder / 'pins/build.json')
    reader.same(run['contractDigest'], build['executionContract'], 'campaign-era selected contract')
    reader.same(sources['requirements/current-contract.json'], build['executionContractFile'], 'campaign contract file')
    earlier = load(folder / 'pins/earlier-providers.json')
    reader.same(sources['vendor/zebra'], earlier['vendor']['contentSha256'], 'pinned Zebra')
    reader.same(run['compiler'], build['lean'], 'compiler')
    reader.same(run['cases'], sha256(folder / 'inputs/cases.json'), 'original cases')
    for path, digest in rows:
        # The source capsule can include subsequent test registration, reporting,
        # and a selected contract. None is a worker or production dependency.
        if (path.startswith(('lean/', 'crates/', 'profiles/', 'fixtures/nu8-')) or
                path in ('Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml', 'toolchains.lock.toml',
                         'tools/nu8_header_provider.py', 'tools/nu8_transport_exchange.py',
                         'tools/nu8_selection_tree.py', 'tools/nu8_resource_instrument.py')):
            reader.same(sha256(ROOT / path), digest, 'changed producer input ' + path)
    campaign = folder / 'pins/timeout-producer.py' if timeout else ROOT / 'tools/nu8_resource_campaign.py'
    reader.same(sha256(campaign), sources['tools/nu8_resource_campaign.py'], 'campaign source')
    signing = folder / 'pins/SigningExec.lean' if run['baseline'] else ROOT / 'lean/Zcash/Experimental/NU8/Coins/SigningExec.lean'
    reader.same(sha256(signing), run['signing'], 'signing executable source')
    for role, actor in run['providers'].items():
        if role in ('sha', 'blake', 'native') and not key.startswith('current-'):
            value = earlier['programs'][role]['sha256']
        else:
            tag = 'shielded-debug' if role == 'shielded' and ('/debug/' in actor['path']) else role
            value = build['providers'][tag]['sha256']
        reader.same(actor['sha256'], value, 'original provider ' + role)
    return run


def failures(folder, key, run):
    # Aborted samples deliberately have no final success receipt or clean exit.
    raw = folder / key / '0-probed'
    reader.need(not (raw / 'sample.json').exists(), 'unexpected success receipt')
    commands = list(reader.samples(raw / 'requests.jsonl'))
    replies = list(report_file(raw / 'responses.jsonl'))
    reader.same(len(replies), len(commands) + 1, 'last complete failure')
    last = replies[-1].body
    reader.same(last['status'], 'blocked' if key == 'retained' else 'operational', 'operational class')
    a = last['attempts'][-1]
    reader.same((a['status'], a['reason']), ('operational', 'shielded timeout'), 'shielded deadline')
    reader.same(a['stages'], ['admitted', 'prepared', 'planned'], 'interrupted stage')
    reader.same(run['sitesSha256'], sha256(folder / ('original-probes' if run['baseline'] else 'probes1') / 'sites.json'), 'overlay')
    planned = [r for r, _ in reader.samples(raw / 'counters.jsonl') if r['stage'] == 'planned'][-1]
    reader.same(planned['counts']['shieldedProcesses'], 1, 'entered provider')
    return planned['wallNs']


def supplied_state_volume(folder):
    # Serialization-only witness, NOT a reachable ledger. Change only a
    # fixed-width hash to make 2^18 distinct outpoints; all character widths
    # are invariant. Count one comma per row instead of materializing 64 MiB.
    path = folder / 'current-native/0-plain/responses.jsonl'
    with closing(report_file(path)) as reports:
        entry = next(reports).body['observed']['entries'][0]
    width = len(wire(entry))
    n = 1 << 18
    for i in (1, n):
        reader.same(len(wire(dict(entry, hash=f'{i:064x}'))), width, 'fixed-size outpoint')
    size = 1 + width*n
    reader.need(size > MAX_FRAME, 'supplied observation no longer exceeds harness capacity')
    print('Supplied serialization only:', n, 'entries,', size, 'array bytes before surrounding response')


def reconsume(folder, scope):
    manifest = load(folder / MANIFEST)
    check_members(folder, manifest)
    reader.same(manifest['readers'], readers(), 'detached readers')
    reader.same(manifest['contract'], load(ROOT / 'requirements/current-contract.json')['digest'], 'reader contract')
    reader.same(manifest['scope'], scope, 'archive scope')
    reader.same(manifest['inputs'], list(GROUPS[scope]), 'archive runs')
    if scope == 'current':
        supplied_state_volume(folder)
    if scope == 'components':
        for name in ('script-final/metadata.json', 'wire-cost/manifest.json'):
            metadata = load(folder / name)
            for path, digest in {**metadata['sources'], **metadata.get('pins', {})}.items():
                reader.same(sha256(ROOT / path), digest, 'component source ' + path)
        reader.same(sha256(folder / 'pins/legacy-requests.jsonl'), scripts.LEGACY_SOURCE, 'original legacy jobs')
        reader.same(scripts.verify(folder / 'script-final'), load(folder / 'script-final-summary.json'), 'script samples')
        framing.verify(folder / 'wire-cost')
        return
    signatures = {}
    for key in GROUPS[scope]:
        run = provenance(folder, key, scope == 'timeouts')
        if scope == 'timeouts':
            print('interrupted; not a completed performance sample:', key, failures(folder, key, run))
            continue
        sites = folder / ('original-probes' if run['baseline'] else 'probes1') / 'sites.json'
        report = reader.verify(folder / key, folder / 'inputs', sites, key in ('native-r', 'current-native'))
        reader.same(wire(report), (folder / 'summaries' / (key + '.json')).read_bytes(), 'retained cost report ' + key)
        actor = report['actors'][0]
        results = [f['semantics'] for f in actor['frames']]
        reader.same(signatures.setdefault(actor['origin'], results), results, 'same-input cross-actor semantics')
        print(key, len(results)-1, 'commands per sample;', len(report['actors']), 'actors;', report['wallSpread'])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action', choices=('issue', 'read'))
    p.add_argument('scope', choices=GROUPS)
    p.add_argument('directory', type=Path, help='producer folder for issue; fresh extraction path for read')
    p.add_argument('archive', type=Path)
    p.add_argument('--manifest', help='independently selected manifest SHA-256, required for read')
    args = p.parse_args()
    root = args.directory.resolve()
    if args.action == 'issue':
        issue(root, args.archive, args.scope)
    else:
        if not args.manifest:
            p.error('read requires --manifest')
        transport.unpack(args.archive, root, MANIFEST, args.manifest)
        reconsume(root, args.scope)
        print('Retained only. No compiler, prover, worker or provider was invoked.')


if __name__ == '__main__':
    main()
