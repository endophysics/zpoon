"""Reconsume a selection capsule with a trusted installation, never an archived program."""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import re
import tomllib
import v6_reference

import qualification
import nu8_selection_audit as audit
import nu8_selection_campaign as producer
from nu8_selection_capsule import BASE, file_info, load, require
import nu8_selection_mutations as mutants
import nu8_selection_observations as observed
import nu8_selection_reference as reference
import nu8_selection_scenarios as cases
from nu8_acceptance_exact import exact

ROOT = Path(__file__).resolve().parents[1]
DEPLOYMENT = '740c0985ab6a39595d4a6c329f9274daeaf03d72'
HISTORICAL = '5cd63adfac7609ea7643d0cd50ac42a74d0ba1d7'
TARGET = 'aarch64-apple-darwin'
SCOPE = 'fresh genesis replay and combined selection; excluded programs identified, not embedded'
FORMAT = 'nu8-retained-selection-review-v3'
REVIEWED = 'a4f64b5add202e826b6b913f45fc2adf4ae44349'
SHARED = {'common-source-receipt.json': '7a269a441df37b43d0461ea75b536464db8aed15903f384f02e6f9f879f69083',
          'selector-producer-final.json': '7bcf40b71fc2428d4ddc0b6513158088582ac1e3a774151479f5b38a809cc3de',
          'worker-modules.json': 'dbb3cec1d62f881c5ccef6131499ad059619b7bf478fff506722d1fa89648444',
          'reviewed-producer.json': '2af00f3b698982e04d3cef9b3f881ba5bb2b7fb5d1131ab4c1f193541dda5c30'}
PINS = ['tests/nu8_selection_process.py',
        'requirements/current-contract.json', 'requirements/model.json', 'requirements/historical-primitives.json',
        'requirements/vendor-zebra.json', 'decisions/modern-conformance.json', 'toolchains.lock.toml',
        'lean/lean-toolchain', 'lean/lakefile.toml', 'Cargo.toml', 'Cargo.lock',
        'fixtures/nu8-acceptance/configured-regtest-nu8-history.json', 'fixtures/nu8-acceptance/suffix.json',
        'fixtures/nu8-acceptance/live-suffix.json', 'profiles/configured-regtest-nu7.json']
REQUIRED_LOGS = ['contract-diff.log', 'qualified.log', 'main-regression.log', 'mutations.log', 'controls.log',
                 'mining.file', 'mining.sha256', 'downstream.log', 'contract-update.log', 'providers-check.log',
                 'providers.file', 'providers.sha256', 'toolchain.log', 'lean.log', 'solver.log',
                 *(f'cargo-{i}.log' for i in range(1, 5))]


def read(path):
    return load(path.read_bytes())


def pins(source):
    roles = list(PINS)
    from lean_artifacts import dependency_selected
    if dependency_selected(source / 'lean'):
        from ethlib_dependency import verify
        verify(source / 'lean')
        roles.extend(('requirements/ethlib-pin.json', 'lean/lake-manifest.json', 'lean/ethlib/source.json',
                      'lean/ethlib/LICENSE', 'lean/ethlib/lakefile.toml', 'lean/ethlib/lake-manifest.json'))
    for pattern in ('tools/*.py', 'tests/test_nu8_selection_*.py', 'crates/**/Cargo.toml',
                    'crates/**/Cargo.lock', 'crates/**/*.rs'):
        roles.extend(str(p.relative_to(source)) for p in source.glob(pattern) if 'target' not in p.parts)
    return {f: file_info(source / f) for f in sorted(roles)}


def lifecycle_controls(transcript):
    total, skipped = qualification.parse_unittest_count(transcript, 'selection controls')
    require(not skipped, 'selection controls skipped')
    passed = set(qualification.unittest_identities(transcript, 'selection controls', total))
    for module in ('test_nu8_selection_tree', 'test_nu8_selection_lifecycle'):
        needed = {module + '.' + name for name in qualification.MANDATORY_CASES[module + '.py']}
        require(needed and not needed - passed, 'missing lifecycle controls: ' + str(sorted(needed - passed)))


def inventory(root):
    return {str(p.relative_to(root)): file_info(p) for p in sorted(root.rglob('*'))
            if p.is_file() and p != root / 'review.json'}


def required(files):
    required_paths = {'producer.json', 'reference.json', 'work-comparison.json', 'commands.json',
                      'audit/manifest.json', 'mutations/receipt.json', 'mining/fork.log',
                      'mining/native.requests.jsonl', 'mining/native.responses.jsonl',
                      'mining/prefix.index.jsonl', 'mining/native.stderr', 'mining/probe.stderr',
                      'mining/live-suffix.command.json', 'mining/live-suffix.log', 'worker-companions.json',
                      'originals/LivePrefix/applicability.jsonl', 'originals/LivePrefix/report.json',
                      'originals/LivePrefix/reprocessed.json',
                      'mining/probe.requests.jsonl', 'mining/probe.responses.jsonl',
                      'mining/solver/Cargo.toml', 'mining/solver/Cargo.lock', 'mining/solver/src/main.rs',
                      'originals/Prefix-complete/bounded-native.stderr', 'originals/LivePrefix/suffix.json',
                      'originals/CrossFork/mining.json', 'originals/CrossFork/h505-common.json'}
    required_paths.update('logs/' + name for name in REQUIRED_LOGS)
    required_paths.update('shared/' + name for name in (*SHARED, 'reconciliation.json'))
    required_paths.update(('mutations/ignore-fdldf-check.log', 'mutations/positive-boundary-check.log',
                           'mutations/positive-fdldf-check.log'))
    required_paths.update(f'sessions/{name}/{file}' for name in cases.ROOTS for file in
                          ('requests.jsonl', 'replies.jsonl', 'stderr.log', 'receipt.json', 'trees.json'))
    require(required_paths <= files.keys(), 'missing review roles: ' + ', '.join(sorted(required_paths - files.keys())))
    expected_sessions = {p for p in required_paths if p.startswith('sessions/')}
    require({p for p in files if p.startswith('sessions/')} == expected_sessions, 'extra execution case')


def source_binding(actual, expected):
    require(actual == expected, 'source, contract, toolchain or native input mismatch')


def program_binding(identity, logs):
    programs = identity['programs']
    require(set(programs) == set(producer.EXE) | set(producer.PROVIDERS), 'program roster')
    labels = dict(reversed(line.split()) for line in (logs / 'providers.sha256').read_text().splitlines())
    formats = dict(line.split(': ', 1) for line in (logs / 'providers.file').read_text().splitlines())
    for k, item in programs.items():
        path = producer.EXE[k] if k in producer.EXE else producer.PROGRAMS[k]
        require(item['file'] == Path(path).name and item['features'] == producer.FEATURES[k] and
                item['target'] == TARGET and 'Mach-O' in item['format'] and 'arm64' in item['format'] and
                re.fullmatch('[a-f0-9]{64}', item['sha256']) and item['bytes'] > 0, 'producer target: ' + k)
        if k in producer.PROVIDERS:
            require(labels[path] == item['sha256'] and formats[path].strip() == item['format'], 'provider identity: ' + k)
    exact(identity['build'], [['lake', 'build', 'nu8_selection', 'nu8_selection_controls'], *producer.COMMANDS[1:]],
          'executable build plan')
    require(identity['scope'] == SCOPE and identity['deployment'] == DEPLOYMENT and
            identity['mainSelector'] == HISTORICAL, 'producer claim boundary')
    return labels['solver/target/release/nu8-suffix-miner']


def companions(root, identity, mutation):
    audited = read(root / 'audit/inventory.json')
    workers = read(root / 'worker-companions.json')
    require(set(workers) == set(identity['sources']['lean']), 'caller companion coverage')
    roles = set(audit.module_files(Path('X.olean')))
    for name, row in workers.items():
        require(set(row) == roles and all(re.fullmatch('[a-f0-9]{64}', v) for v in row.values()),
                'worker artifact family: ' + name)
        if name in audited:
            exact(row, audited[name]['artifacts'], 'worker vs audited companions: ' + name)
    expected = {name.replace('.', '/') + suffix: value for name in mutation['sources'] if name not in mutants.ROOTS
                for suffix, value in audited[name]['artifacts'].items()}
    require(mutation['companions'] == expected, 'mutation overlay versus audited companions')
    require(mutation['compiler']['version'] == (root / 'logs/lean.log').read_text().splitlines()[0],
            'mutation compiler')


def reconcile(root, identity):
    shared = root / 'shared'
    for name, pin in SHARED.items():
        require(file_info(shared / name)['sha256'] == pin, 'changed original handoff: ' + name)
    old = read(shared / 'selector-producer-final.json')
    deployed = read(shared / 'worker-modules.json')
    prior = read(shared / 'common-source-receipt.json')
    current = identity['sources']['lean']
    overlap = set(deployed) & current.keys()
    same, changed = {}, {}
    for name in sorted(overlap):
        original = deployed[name]['source']
        require(original == prior['identicalLean'][name] == old['sources']['lean'][name], 'prior overlap: ' + name)
        if original == current[name]:
            same[name] = original
        else:
            changed[name] = {'deployment': original, 'selector': current[name]}
    require(len(overlap) == prior['overlap'] and set(changed) == {
        'Zcash.Runtime.Historical.NoteTree', 'Zcash.Runtime.NU8Prefix'}, 'unexpected shared dependency change')
    reviewed = read(shared / 'reviewed-producer.json')
    for name in producer.PROVIDERS:
        exact(identity['programs'][name], old['programs'][name], 'reused provider ' + name)
        exact(identity['programs'][name], reviewed['programs'][name], 'provider since review ' + name)
    delta = {}
    for family, expected in {
        'lean': {'Zcash.Runtime.Historical.NoteTree', 'Zcash.Runtime.NU8Selection', 'Tests.NU8SelectionControls'},
        'scripts': {'tools/nu8_selection_campaign.py', 'tools/nu8_selection_scenarios.py',
                    'tools/nu8_selection_tree_fault.py'},
    }.items():
        before, after = reviewed['sources'][family], identity['sources'][family]
        require(before.keys() == after.keys(), 'worker dependency roster: ' + family)
        delta[family] = {k: [before[k], after[k]] for k in before if before[k] != after[k]}
        require(set(delta[family]) == expected, 'worker dependency delta: ' + family)
    for name in producer.EXE:
        require(reviewed['programs'][name]['sha256'] != identity['programs'][name]['sha256'], 'old worker ' + name)
    return {'reviewed': REVIEWED, 'changesSinceReview': delta,
            'deployment': DEPLOYMENT, 'previousWorker': prior['selectorCode'],
            'identicalLean': same, 'different': changed, 'producer': file_info(root / 'producer.json'),
            'boundary': 'Only selector tree supervision and prefix opt-in differ in the common closure. '
                        'Rebuilt selector and fresh sessions; no campaign equivalence or new deployment execution.'}


def check_producer(source, root, identity):
    logs = root / 'logs'
    commands = read(root / 'commands.json')
    exact([commands[k] for k in ('format', 'reviewed', 'deploymentCheckpoint', 'historicalSelector',
                                 'experimentalBase', 'platform')],
          ['nu8-selection-commands-v3', REVIEWED, DEPLOYMENT, HISTORICAL, BASE, TARGET], 'source and command identity')
    require(re.fullmatch('[a-f0-9]{40}', commands['workerSource']) and commands['workerSource'] != REVIEWED,
            'fresh worker checkpoint')
    exact(read(root / 'shared/reconciliation.json'), reconcile(root, identity), 'shared handoff applicability')
    source_binding(identity['sources'], producer.sources(source))
    solver = program_binding(identity, logs)
    lock = tomllib.loads((source / 'toolchains.lock.toml').read_text())
    require(lock['lean']['source_commit'] in (logs / 'lean.log').read_text(), 'Lean compiler identity')
    require(lock['project']['rust'] + '-' + TARGET in (logs / 'toolchain.log').read_text(), 'Rust target')
    for i in range(1, 5):
        require('Finished ' in (logs / f'cargo-{i}.log').read_text(), 'provider build completion')
    for name in ('qualified', 'downstream'):
        require('Build completed successfully' in (logs / (name + '.log')).read_text(), name + ' build')
    exact((logs / 'providers-check.log').read_text().splitlines(),
          [line.split()[1] + ': OK' for line in (logs / 'providers.sha256').read_text().splitlines()],
          'reused native artifacts')
    controls = (logs / 'controls.log').read_text()
    lifecycle_controls(controls)
    for name in ('test_certified_prefix_and_competing_originals', 'test_capacity_is_not_selection',
                 'test_descriptor_digest_is_required'):
        require(re.search('^' + name + r' .* \.\.\. ok$', controls, re.M), 'missing required control: ' + name)
    for family in ('controls', 'main-regression'):
        text = (logs / (family + '.log')).read_text()
        require(re.search(r'^Ran [1-9]\d* tests? in ', text, re.M) and text.rstrip().endswith('OK'), family + ' checks')
    contract = read(source / 'requirements/current-contract.json')
    diff = (logs / 'contract-diff.log').read_text().splitlines()
    require(diff[-1] == 'proposed ' + contract['digest'], 'contract observation')
    require('rule:validation:experimental-nu8-selection' in (source / 'requirements/model.json').read_text(),
            'missing experimental operation')
    audit.verify(source, root / 'audit')
    mutation = mutants.verify(source, root / 'mutations')
    companions(root, identity, mutation)
    return solver, [r['id'] for r in mutation['cases']]


def inherited_receipts(inputs):
    """Distinguish mapped observations through H107 from new native runs."""
    folder = inputs / cases.FUNDED
    old = inputs / cases.LEGACY
    outputs = read(folder / 'report.json')['outputs']
    for role, name in (('initialize', 'initialize.jsonl'), ('advance', 'advance.jsonl'), ('h505', 'h505.json'),
                       ('h599', 'h599.json'), ('applicability', 'applicability.jsonl')):
        exact(outputs[role], {'file': name, 'sha256': file_info(folder / name)['sha256']}, 'historical role ' + role)
    old_init, new_init = [read(d / 'initialize.jsonl') for d in (old, folder)]
    with (folder / 'applicability.jsonl').open('rb') as mapped, (old / 'advance.jsonl').open('rb') as left, \
            (folder / 'advance.jsonl').open('rb') as right:
        for h in range(108):
            record = load(mapped.readline())
            exact([record['height'], record['oldProfileSha256'], record['newProfileSha256']],
                  [h, old_init['profileSha256'], new_init['profileSha256']], 'receipt authority')
            if h == 0:
                before, after = [old_init['receipt']], [new_init['receipt']]
                original, jobs = [record['oldReceipt']], [record['mappedJob']]
            else:
                a, b = [load(s.readline())['blocks'][0] for s in (left, right)]
                require(cases.raw(a) == cases.raw(b), 'inherited block mismatch')
                before, after = a['finalize']['receipts'], b['finalize']['receipts']
                original, jobs = record['oldReceipts'], record['mappedJobs']
            exact(before, original, 'old historical observations')
            expected = [dict(r, job=dict(r['job'], profileSha256=new_init['profileSha256'])) for r in before]
            exact(jobs, [r['job'] for r in expected], 'mapped job identity')
            exact(after, expected, 'mapped result bytes')
        require(not mapped.read(), 'unexpected reuse after H107')
    report = read(folder / 'reprocessed.json')
    exact([report[k] for k in ('freshBlocksReprocessed', 'reusedPreNu5Blocks', 'h599Sha256', 'profileSha256')],
          [492, 107, outputs['h599']['sha256'], new_init['profileSha256']], 'producer reprocessing scope')


def historical_payments(cross, branch):
    """The direct 8% pre-activation outputs become FDLDF credits at H600."""
    recipient = cross.base['profile']['consensus']['subsidy']['fundingStreams'][5]['recipients'][-1]
    initial = cross.base['snapshot'][0]['state']
    reserve, deferred = initial['nsmValueBalance'], initial['deferredValueBalance']
    tip = cross.states[branch + '599']
    coins = {}
    for coin in tip['entries']:
        if coin['created'] > 505:
            coins.setdefault(coin['created'], []).append(coin)
    paid = 0
    for h in range(506, 600):
        raw = cases.raw(cross.blocks[branch + str(h)])
        require(raw[1487] == 1, 'one historical coinbase')
        parsed = v6_reference.parse_v6(raw, 1488, len(raw))
        tx = parsed['nativeProjection']
        exact([parsed['classification'], tx['expiryHeight'], tx['branchId']],
              ['exact', h, initial['history']['branchId']], 'V6 historical coinbase')
        release = (reserve * (6_931_680_000 // 864) + 9_999_999_999) // 10_000_000_000
        amount = 104166666 + release
        direct, locked = amount * 8 // 100, amount * 12 // 100
        expected = [{'scriptPubKey': '51', 'value': amount-direct-locked},
                    {'scriptPubKey': recipient['scriptPubKey'], 'value': direct}]
        exact(tx['outputs'], expected, 'direct payment H' + str(h))
        rows = sorted(coins[h], key=lambda c: c['index'])
        exact([[c['coinbase'], c['version'], c['index'], c['payload']] for c in rows],
              [[True, 6, i, dict(output, kind='legacy')] for i, output in enumerate(expected)], 'retained historical outputs')
        paid += direct
        reserve -= release
        deferred += locked
    exact([observed.meta(tip)['nsmValueBalance'], observed.meta(tip)['deferredValueBalance'], tip['fdldf']],
          [reserve, deferred, 0], 'H599 historical ledger')
    return paid


def mining_exchange(root, cross):
    """Rebind immutable native jobs to the actual alternative, not to the light competitor."""
    with (root / 'mining/native.requests.jsonl').open('rb') as qs, \
            (root / 'mining/native.responses.jsonl').open('rb') as rs:
        def exchange(request):
            exact(load(qs.readline()), dict(request, schemaVersion=2), 'native mining request')
            return load(rs.readline())
        hello = exchange({'command': 'hello'})
        require(hello['outcome'] == 'ok' and hello['profileSha256'] == cross.profile, 'native mining deployment')
        for h in range(506, 600):
            frame = cross.blocks['heavy' + str(h)]
            raw = cases.raw(frame)
            project = exchange({'command': 'project', 'rawBlock': raw.hex()})
            exact([project['outcome'], project['block']['rawSha256'], project['block']['hash']],
                  ['ok', sha256(raw).hexdigest(), cases.header_hash(raw)], 'projected mining header')
            receipts = frame['finalize']['receipts']
            jobs = [r['job'] for r in receipts]
            require(jobs and all(j['height'] == h and j['profileSha256'] == cross.profile and
                                 j['rawSha256'] == project['block']['rawSha256'] for j in jobs), 'mined job context')
            answer = exchange({'command': 'execute', 'jobs': jobs})
            exact([answer['outcome'], answer['receipts']], ['ok', receipts], 'mining exchange')
        require(exchange({'command': 'close'})['outcome'] == 'closed' and not qs.read() and not rs.read(),
                'native mining extent')


def comparison(root, cross, solver):
    inputs = root / 'originals'
    m = read(inputs / cases.FORK / 'mining.json')
    require(m['cut'] == 505 and m['machine'] == 'arm64' and m['profileSha256'] == cross.profile and
            m['programs']['miner']['sha256'] == solver, 'mined path or producer')
    inherited_receipts(inputs)
    mining_hashes = {Path(p).name: h for h, p in (line.split() for line in
                     (root / 'logs/mining.sha256').read_text().splitlines())}
    exact(mining_hashes, {p['name']: p['sha256'] for p in m['programs'].values()}, 'mining binaries')
    labels = (root / 'logs/mining.file').read_text().splitlines()
    require(len(labels) == len(mining_hashes) and all('Mach-O' in l and 'arm64' in l for l in labels),
            'mining native platform')
    require(m['corpusIndexSha256'] == file_info(root / 'mining/prefix.index.jsonl')['sha256'], 'mining prefix index')
    mining_exchange(root, cross)
    paid = historical_payments(cross, 'heavy')
    require(paid == historical_payments(cross, 'light') and paid > 0, 'funded direct payments on both forks')
    for k, pin in m['sourceSha256'].items():
        require(k in ('nu8_selection_mine.py', 'nu8_funded_prefix_mine.py', 'nu8_live_suffix.py', 'nu8_suffix.py') and
                file_info(ROOT / 'tools' / k)['sha256'] == pin, 'mining source')
    exact(m['prefixBlockSha256'], [b['rawSha256'] for h, b in cross.base['maps']['prefix'] if h], 'shared prefix')
    exact(read(inputs / cases.FORK / 'h505-common.json')['state'], cross.base, 'replayed common ancestor')
    require(m['prefixInitializeSha256'] == file_info(inputs / cases.FUNDED / 'initialize.jsonl')['sha256'],
            'mining genesis')
    def chain(leaf):
        rows = []
        for n in cross.paths[leaf]:
            block = cases.raw(cross.blocks[n])
            bits = cases.word(block, 104)
            rows.append({'bits': bits, 'headerHash': cases.header_hash(block), 'sha256': sha256(block).hexdigest(),
                         'work': str(reference.compact_work(bits))})
        return {'height': 505 + len(rows), 'workAfterCut': str(sum(int(r['work']) for r in rows)), 'blocks': rows}
    light, heavy = chain(cases.L1), chain('heavy600')
    for i, (mined, actual) in enumerate(zip(m['records'], heavy['blocks'], strict=True), 506):
        exact([mined[k] for k in ('height', 'bits', 'work', 'sha256')],
              [i, actual['bits'], actual['work'], actual['sha256']], 'mined original H' + str(i))
    require(light['blocks'][0]['headerHash'] != heavy['blocks'][0]['headerHash'] and
            int(heavy['workAfterCut']) > int(light['workAfterCut']), 'distinct, shorter, heavier original suffix')
    expected = {'scope': 'original-byte compact-work comparison; not block or Equihash validation',
                'cut': 505, 'cutHeaderHash': cross.tip('root'), 'profileSha256': cross.profile,
                'original': light, 'alternative': heavy, 'heavierShorter': True}
    exact(read(root / 'work-comparison.json'), expected, 'independent comparison')
    return {'commonHeight': 505, 'directPerSuffix': paid, 'baseWork': str(cross.work), 'longer601': str(cross.totals[cases.L1]),
            'shorter600': str(cross.totals['heavy600'])}


def trees(root, name, identity):
    folder = root / 'sessions' / name
    collected = read(folder / 'trees.json')
    exact([collected['session'], collected['provider'], collected['stream']],
          [name, identity['programs']['native'], file_info(folder / 'replies.jsonl')], name + ' tree collection')
    return collected['observations']


def state_agreement(a, b, label):
    exact(a, b, label + ' complete state')
    return observed.digest(a)


def joined(o):
    f, cross, cold = o['funded'], o['cross'], o['cold']
    require(len({s.session for s in o.values()}) == len(o), 'reused worker session')
    require(cross.plans['heaviest-shorter'][0] == 'heavy600' and
            'heavy600' not in cross.plans['shorter-pruned'] and 'heavy600' not in cross.plans['shorter-too-deep'],
            'unrestricted versus pruned winner')
    require(f.plans['funded-tie'][0] == cases.Y and o['legacy'].plans['tie-first-reception'][0] == cases.A,
            'first reception despite reverse validation')
    require(f.states[cases.Y]['fdldf'] and f.states[cases.Y]['historical']['nsmRaw'] !=
            f.states[cases.L0]['historical']['nsmRaw'], 'nontrivial reserve on abandoned path')
    def pq(n):
        return [v for v in f.states[n]['entries'] if observed.projection._coin(v)['kind'] == 'pq']
    require(pq(cases.Y) and pq(cases.L1) and not pq(cases.L2) and pq(cases.Y) != pq(cases.L1),
            'PQ creator metadata or spend')
    before, after = observed.meta(f.states[cases.Y]), observed.meta(f.states[cases.L2])
    require(after['ironwoodLeafCount'] > before['ironwoodLeafCount'] and after['ironwoodRoot'] != before['ironwoodRoot']
            and after['deferredValueBalance'] > before['deferredValueBalance']
            and f.states[cases.L2]['fdldf'] > f.states[cases.Y]['fdldf'], 'funded shielded comparison')
    digests = {key: state_agreement(cross.states[key], f.states[key], key) for key in (cases.L0, cases.L1, cases.L2)}
    digests['heavy600'] = state_agreement(cross.states['heavy600'], cold.states['heavy600'], 'cold alternative')
    digests['light599'] = state_agreement(cross.states['light599'], f.states['root'], 'from H505 vs genesis')
    for s, label, key in [(cross, 'cross-activation', 'heavy600'), (cross, 'reapplied-heavy', 'heavy600'),
                          (cold, 'cold-heavy', 'heavy600'), (cross, 'cold-funded-shielded', cases.L2),
                          (f, 'funded-shielded', cases.L2)]:
        exact(s.publications[label][3], digests[key], label + ' full published image')
    for h in cases.LEGACY_ANCHORS:
        exact(o['legacy'].plans[f'certified-anchor-{h}'], ['root'], 'settled certified prefix')
    for session, label, parent in [(o['legacy'], 'extension-over-capacity', 'root'),
                                   (cross, 'cross-over-capacity', cases.L1)]:
        exact(session.publications[label], [parent, 'blocked', 0, observed.digest(session.states[parent])],
              label + ' no attempted edge')
    faults = o['faults']
    for stage, parent, progress, replay in [('historical', 'root', 1, 97), ('activation', 'root', 94, 97),
                                            ('modern', 'light599', 2, 3)]:
        exact(faults.publications[stage + '-entered'], [parent, 'blocked', progress,
              observed.digest(faults.states[parent])], stage + ' entered abort')
        exact(faults.publications[stage + '-healthy'], [cases.L2, 'published', replay, digests[cases.L2]],
              stage + ' healthy complete image')
        for suffix in ('-stale-owner', '-aba'):
            exact(faults.publications[stage + suffix][1:3], ['stale', 0], stage + suffix)
    idle = o['idle']
    for label, key, status, progress in (
            ('idle-parent', cases.L1, 'published', 2), ('idle-refusal', cases.L1, 'blocked', 0),
            ('idle-stale-owner', cases.L1, 'stale', 0), ('idle-healthy', cases.L2, 'published', 1),
            ('idle-aba', cases.L2, 'stale', 0)):
        exact(idle.publications.get(label), [key, status, progress, digests[key]], label + ' full published image')
    exact(idle.plans['idle-retry'], idle.plans['idle-ready'], 'idle candidate ordering')
    exact(idle.plans['idle-ready'][0], cases.L2, 'idle winner')
    return digests


def evaluate(root, source):
    identity = read(root / 'producer.json')
    solver, rows = check_producer(source, root, identity)
    model = reference.run()
    exact(read(root / 'reference.json'), model, 'independent finite reference')
    sessions = {k: observed.session(root, source, k, identity, trees(root, k, identity)) for k in cases.ROOTS}
    return {'classification': 'detached reconsumption of recorded configured runs; not a new execution',
            'target': TARGET, 'work': comparison(root, sessions['cross'], solver), 'stateEquality': joined(sessions),
            'runtime': {k: {'commands': len(o.script.steps), 'oldAttempts': o.old_jobs, 'modernAttempts': o.jobs,
                            'pq': len(o.pq), 'plans': {n: (r[0] if r else None) for n, r in o.plans.items()},
                            'publications': o.publications} for k, o in sessions.items()},
            'modelCases': model['exhaustive_cases'], 'countermodels': list(model['countermodels']),
            'leanControls': rows, 'kernelRoots': len(audit.ROOTS)}


def verify(root: Path, source: Path):
    manifest = read(root / 'review.json')
    require(manifest['format'] == FORMAT, 'review format')
    files = inventory(root)
    required(files)
    require(manifest['files'] == files, 'review membership or identity')
    trusted = pins(ROOT)
    source_binding(manifest['sources'], trusted)
    source_binding(pins(source), trusted)
    report = evaluate(root, source)
    exact(report, manifest['review'], 'recorded outcomes')
    return report


def challenges(root: Path, source: Path):
    """Independent post-extraction corruptions. No transport digests are tested here."""
    rejected = []
    def reject(name, reason, check, *args):
        try:
            check(*args)
        except ValueError as exc:
            require(reason in str(exc), name + ' rejected at unrelated check: ' + str(exc))
            rejected.append(name)
            return
        raise ValueError('accepted substitution: ' + name)
    original = read(root / 'review.json')
    for key in ('sessions/cold/replies.jsonl', 'sessions/funded/receipt.json', 'audit/manifest.json', 'mutations/receipt.json',
                'sessions/frames/requests.jsonl', 'sessions/faults/stderr.log', 'sessions/faults/replies.jsonl',
                'sessions/idle/replies.jsonl', 'sessions/idle/stderr.log',
                'mutations/ignore-fdldf-check.log', 'mutations/positive-boundary-check.log', 'shared/reconciliation.json'):
        incomplete = dict(original['files'])
        del incomplete[key]
        reject('omit ' + key, 'missing review roles', required, incomplete)
    for key in ('requirements/current-contract.json', 'tools/nu8_selection_reference.py', 'decisions/modern-conformance.json'):
        stale = dict(original['sources'])
        stale[key] = {'sha256': '0'*64, 'bytes': 1}
        reject('stale ' + key, 'source, contract', source_binding, stale, original['sources'])
    identity = read(root / 'producer.json')
    for kind in producer.PROVIDERS:
        changed = deepcopy(identity)
        changed['programs'][kind]['sha256'] = '0'*64
        reject('stale ' + kind, 'provider identity', program_binding, changed, root / 'logs')
    changed = dict(identity, scope='public prefix freshly executed on x86_64')
    reject('false execution', 'claim boundary', program_binding, changed, root / 'logs')
    # Mutate actual reply objects *after* input/receipt verification. Exercise
    # the same controller checks at the corresponding command, not the hash seal.
    name = 'funded'
    folder = root / 'sessions' / name
    receipt = read(folder / 'receipt.json')
    reject('relabel reconsumption as execution', 'execution class', observed.check_receipt,
           dict(receipt, classification='supplied snapshot'), name, receipt['command'], identity)
    with (folder / 'replies.jsonl').open('rb') as stream:
        first = stream.readline()
        session = observed.Observation(source, root / 'originals', name, load(first), trees(root, name, identity))
        reject('swapped case identity', 'case binding', observed.association, receipt['rows'][0], 'funded-rival', b'', first)
        reject('wrong original request', 'case binding', observed.association, receipt['rows'][0], 'genesis-replay',
               cases.wire(session.script.steps[0].request), first)
        for step, line in zip(session.script.steps, stream, strict=True):
            row = load(line)
            session.step(step, row)
            if step.label == 'funded-tie':
                def envelope():
                    session.envelope(broken, step.label, True, step.status, row['rank'], step.progress)
                broken = dict(row, checked=row['checked'][1:])
                reject('omitted checked path', 'known contender inventory', envelope)
                broken = dict(row, ticket=dict(row['ticket'], rank=session.script.ranks[cases.L1]))
                reject('swapped equal-work winner', 'outcome, ownership or ticket', envelope)
                broken = dict(row, owner=[session.session, session.g-1, session.r])
                reject('stale generation', 'outcome, ownership or ticket', envelope)
            if step.label == 'funded-abort':
                previous = row['state']
                broken = dict(previous, entries=[c for c in previous['entries'] if observed.projection._coin(c)['kind'] != 'pq'])
                reject('drop PQ after abort', 'published complete state', session.capture, cases.Y, broken)
                reject('substitute rival original', 'published complete state', session.capture, cases.Y, session.states[cases.L1])
                reject('drop FDLDF after abort', 'published complete state', session.capture, cases.Y, dict(previous, fdldf=0))
            if step.label == 'funded-shielded':
                for field in ('ironwoodAnchors', 'ironwoodNullifiers'):
                    broken = deepcopy(row['state'])
                    broken['historical']['maps'][field] = session.states[cases.Y]['historical']['maps'][field]
                    reject('abandoned ' + field, 'published complete state', session.capture, cases.L2, broken)
                broken = deepcopy(row['state'])
                observed.meta(broken)['nsmValueBalance'] += observed.meta(session.states['root'])['nsmValueBalance']
                reject('second reserve seed', 'published complete state', session.capture, cases.L2, broken)
    # Use a checked initial image, not a second selector, to disrupt the new
    # settled-policy cases and the preflight with the live ticket still saved.
    with (root / 'sessions/legacy/replies.jsonl').open('rb') as stream:
        legacy = observed.Observation(source, root / 'originals', 'legacy', load(stream.readline()),
                                      trees(root, 'legacy', identity))
        for step in legacy.script.steps:
            row = load(stream.readline())
            legacy.step(step, row)
            if step.label == 'certified-anchor-599':
                changed_tip = dict(row['checked'][0], status='outsideAnchor')
                reject('false root exclusion', 'known contender inventory', legacy.envelope,
                       dict(row, checked=[changed_tip]), step.label, True, 'checked', 0, 0)
            if step.label == 'extension-over-capacity':
                reject('understate replacement cost', 'side data', legacy.step, step,
                       dict(row, detail=dict(row['detail'], required=0)))
                reject('consume ticket on preflight', 'outcome, ownership or ticket', legacy.step, step,
                       dict(row, ticket=None))
                break
    with (root / 'sessions/faults/replies.jsonl').open('rb') as stream:
        labels = read(root / 'sessions/faults/receipt.json')['rows']
        for (label, _, _), line in zip(labels, stream, strict=True):
            if label == 'modern-entered':
                trace = load(line)['attempts'][-1]
                event = trace['treeFault']
                block = (root / 'originals/MixedFixtures' / (cases.L2 + '.raw')).read_bytes()
                reject('unretired stream', 'deadline or retirement', observed.tree_fault,
                       dict(event, retired=False), 'refusal', block, trace['treeJob'])
                reject('unrelated compression', 'attempted compression', observed.tree_fault,
                       dict(event, request='[]\n'), 'refusal', block, trace['treeJob'])
    folder = root / 'sessions/idle'
    record = read(folder / 'receipt.json')
    for label in ('idle-refusal', 'idle-healthy'):
        missing = [row for row in record['rows'] if row[0] != label]
        reject('omit ' + label, 'idle lifecycle inventory', observed.check_receipt,
               dict(record, rows=missing), 'idle', record['command'], identity)
    with (folder / 'replies.jsonl').open('rb') as stream:
        for (label, _, _), line in zip(record['rows'], stream, strict=True):
            if label == 'idle-refusal':
                trace, = load(line)['attempts']
                event = trace['treeFault']
                block = (root / 'originals/MixedFixtures' / (cases.L2 + '.raw')).read_bytes()
                reject('omit idle retirement', 'idle deadline or retirement', observed.tree_fault,
                       {k: v for k, v in event.items() if k != 'retired'}, 'idle', block, trace['treeJob'])
                reject('pretend idle dispatch', 'idle deadline or retirement', observed.tree_fault,
                       dict(event, writeFailed=False), 'idle', block, trace['treeJob'])
                reject('stale idle reply', 'idle supervisor outcome', observed.tree_fault,
                       dict(event, reply='[]'), 'idle', block, trace['treeJob'])
    require({'unretired stream', 'understate replacement cost', 'false root exclusion',
             'omit idle-refusal', 'omit idle retirement', 'omit idle-healthy'} <= set(rejected),
            'missing challenge cases')
    return {'scope': 'trusted reader, post-transport negative controls', 'rejected': rejected}
