"""Operation-scoped ZIP 273/274 gate and executable-free evidence readback."""
from collections import Counter
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import integrity
from observations import canonical_hash
from review_transport import archive_files, digest, require
import typed_coin_review as review
from v7_digest_json import encoded, equal, load
from v7_digest_qualification import toolchain
import v7_pq_bonsai as bonsai
import v7_pq_bonsai_instrument as instrument
import v7_pq_faults as faults
import v7_pq_mutations as mutations
import v7_pq_observations as obs
import v7_pq_vector_controls as vector_controls

GATE = 'v7-pq'
RULE = 'rule:transaction:experimental-v7-pq'
ROOT = Path(__file__).resolve().parents[1]
BIN = 'lean/.lake/build/bin/'
PROBE = BIN + 'v7_pq_probe'
VECTORS = BIN + 'v7_pq_vectors'
NATIVE = 'crates/bonsai-native'
UPSTREAM = 'b28c0427048ea88568525aec2d0a3dbe4a942d4762f41dbc75de8cb4103bc4a8'
ZIPS = {'zips/zip-0274.md': '5a75c81eade1c9c4b911debcbb70f113f081b634a33ef0dc79bf7cdc7fd92560',
        'zips/zip-0280.md': '34d8406e65845979a2ceb5a0562f49b109e227a8a9b326ed9e9d1381d4a92db5'}
COMMANDS = {
    'build': ('lean', ['lake', 'build', 'v7_pq_probe', 'v7_pq_vectors', '+Tests.V7PQVM',
                       '+Tests.V7PQDependencies', '+Tests.V7PQSeparation']),
    'downstream': ('examples/downstream', ['lake', 'build', 'V7PQ']),
    'vm': ('lean', ['lake', 'env', 'lean', 'Tests/V7PQVM.lean']),
    'proofs': ('lean', ['lake', 'env', 'lean', 'Tests/V7PQDependencies.lean']),
    'contract': ('.', ['python3', '-B', 'tools/zpoon.py', '--expected-contract-digest', '<contract>', 'check']),
    'worker': (NATIVE, ['cargo', '+1.98.1', 'build', '--locked', '--offline', '--release', '--target-dir', '<target>']),
    'features': (NATIVE, ['cargo', '+1.98.1', 'tree', '--offline', '--locked', '-e', 'features']),
    'probe': ('lean', ['.lake/build/bin/v7_pq_probe', '<native>', '<binary>', '<lock>', '--trace']),
    'vectors': ('.', [VECTORS])}
COMMANDS['continuations'] = COMMANDS['probe']


def upstream_files(upstream):
    files = {}
    for name in ('src', 'examples', 'vectors', 'README.md', 'LICENSE', 'Cargo.toml', 'Cargo.lock'):
        item = upstream / name
        for path in ([item] if item.is_file() else item.rglob('*')):
            if path.is_file():
                files[path.relative_to(upstream).as_posix()] = review.content(path)['sha256']
    require(canonical_hash(sorted(files.items())) == UPSTREAM, 'unselected Bonsai source or vectors')
    return files


def inputs(root, probe, native, vectors, upstream):
    contract = integrity.read_contract(root / 'requirements/current-contract.json')
    sources = review.sources(root, root / 'vendor/zebra')
    require(dict(sources)['vendor/zebra'] == load(root / 'requirements/vendor-zebra.json')['contentSha256'],
            'different Zebra content')
    for name, identity in ZIPS.items():
        require(digest(root / review.PREFIX / name) == identity, 'wrong protocol: ' + name)
    files = upstream_files(upstream)
    vendor = root / NATIVE / 'vendor/bonsai'
    selected = {k: v for k, v in files.items() if not k.startswith('vectors/') and k != 'Cargo.lock'}
    require({k: digest(vendor / k) for k in archive_files(vendor)} == selected, 'different vendored verifier')
    claims = [c for c in contract['claims'] if c['rule'] == RULE]
    rule = next(r for r in load(root / 'requirements/model.json')['rules'] if r['id'] == RULE)
    require(claims and {c['declaration'] for c in claims} == {c['declaration'] for c in rule['claims']} and
            all(set(c['axioms']) <= {'Classical.choice', 'propext', 'Quot.sound'} for c in claims), 'PQ claims')
    return {'sourceSha256': canonical_hash(sources), 'contractDigest': contract['digest'],
            'probe': review.content(probe), 'native': review.content(native), 'vectors': review.content(vectors),
            'lock': digest(root / obs.LOCK), 'revision': bonsai.REVISION, 'upstream': UPSTREAM,
            'zipRevision': review.PIN, 'parameterHash': obs.PARAMETERS, 'commands': COMMANDS,
            'rule': RULE, 'premises': rule['native_premises'], 'claims': claims}


def invoke(root, output, name, substitutions=None, data=None):
    cwd, argv = COMMANDS[name]
    command = [(substitutions or {}).get(token, token) for token in argv]
    p = subprocess.run(command, cwd=root / cwd, input=data, capture_output=True, timeout=600,
                       env=dict(os.environ, LEAN_ABORT_ON_PANIC='1'))
    for stream in ('stdout', 'stderr'):
        (output / (name + '.' + stream)).write_bytes(getattr(p, stream))
    require(p.returncode == 0, f'{name} exited {p.returncode}; see retained stdout and stderr')


def command_evidence(output, selected):
    for name in COMMANDS:
        require((output / (name + '.stdout')).is_file() and (output / (name + '.stderr')).is_file(), name)
    for name in ('vectors', 'proofs', 'vm'):
        require(not (output / (name + '.stderr')).read_bytes(), name + ' diagnostics')
    require('integrity contract ' + selected['contractDigest'] + ' (external expectation checked)' in
            (output / 'contract.stdout').read_text(), 'missing current, independently selected contract')
    text = (output / 'proofs.stdout').read_text()
    audited = [line.removeprefix('pq: audited ') for line in text.splitlines() if line.startswith('pq: audited ')]
    require(sorted(audited) == sorted(c['declaration'] for c in selected['claims']), 'different axiom inventory')
    require('Bonsai.Valid independent of Zcash.Experimental.NU8.Authorization.PQ.Bonsai.verify' in text,
            'missing independent verifier relation audit')
    for anchor in ('pq: audited', 'pq: Zcash.Runtime.V7PQ.evaluate uses', 'Bonsai.verify_iff',
                   'VM.BodyRun.mk independent of Zcash.Experimental.NU8.Authorization.PQ.VM.execute',
                   'VM.Effect.check uses', 'VM.local_preserved uses', 'input_execution uses',
                   'OriginalJob.signing', 'Refines', 'VM.checks_eq_countP', 'check_refusal', 'interval_cost',
                   'VM.dispatch', 'Zcash.Runtime.V7PQ.drive', 'Bonsai.Valid', 'Bound.accounting'):
        require(anchor in text, 'missing private or public audit: ' + anchor)
    tree = (output / 'features.stdout').read_text()
    require('zpq-blake2-160 v0.4.0-rc.1' in tree and 'feature "sign"' not in tree and 'zeroize' not in tree,
            'signer in production closure')
    return [(name, 'pq-proof', 'passed') for name in ('vm', 'proofs', 'downstream', 'contract')]


def mutation_digest(root, directory):
    scripts = {f: digest(root / 'tools' / f) for f in ('v7_pq_mutations.py', 'mutation_module_closure.py',
               'v7_pq_reference.py', 'v7_pq_bonsai.py', 'v7_pq_cases.py')}
    return canonical_hash({'scripts': scripts, 'artifacts': {p: digest(directory / p) for p in archive_files(directory)}})


def continuations(root, output, rows, expected, actual, binary, lock, run):
    """Repeat each refusal followed by an independent valid request on one probe."""
    targets = obs.cases.refusal_inventory(rows, expected)
    require(targets and equal(targets, obs.cases.refusal_inventory(rows, actual)), 'wrong VM refusal inventory')
    index = {ident: n for n, (ident, _, _) in enumerate(rows)}
    order = [index[t[key]] for t in targets for key in ('id', 'followingValid')]
    repeated = [rows[n] for n in order]
    payload = obs.frames(q for _, _, q in repeated)
    if run:
        _, native = run
        (output / 'refusals.json').write_bytes(encoded(targets))
        (output / 'continuations.jsonl').write_bytes(payload)
        invoke(root, output, 'continuations', {'<native>': native, '<binary>': binary, '<lock>': lock}, payload)
    require(equal(load(output / 'refusals.json'), targets) and
            (output / 'continuations.jsonl').read_bytes() == payload, 'substituted refusal or recovery sequence')
    wanted = [expected[n] for n in order]
    seen = obs.read_frames(output / 'continuations.stdout')
    for n, response in enumerate(wanted):
        require((response.get('error') == 'script' if n % 2 == 0 else response.get('scope') == 'conditional-pq'),
                'wrong recovery pair')
    # Full result equality includes the request's original parent, not an installed proposal.
    require(equal(seen, wanted) and equal(obs.read_frames(output / 'continuations.stderr'),
            obs.exchanges(repeated, wanted, binary, lock)), 'changed parent, prefix, outcome or continuation')
    return [('continued-' + t['id'], 'pq-continuation', 'retained') for t in targets]


def observations(root, output, selected, upstream, selection, *, run=None):
    scenario, rows, expected = selection
    payload = obs.frames(q for _, _, q in rows)
    binary, lock = selected['native']['sha256'], selected['lock']
    wanted = obs.exchanges(rows, expected, binary, lock)
    single = next((q, e) for (_, _, q), e in zip(rows, expected) if q['id'] == 'pq-signed-single')
    if run:
        probe, native = run
        (output / 'requests.jsonl').write_bytes(payload)
        (output / 'expected.jsonl').write_bytes(obs.frames(expected))
        invoke(root, output, 'probe', {'<native>': native, '<binary>': binary, '<lock>': lock}, payload)
    require((output / 'requests.jsonl').read_bytes() == payload and
            (output / 'expected.jsonl').read_bytes() == obs.frames(expected), 'original execution inputs')
    actual = obs.read_frames(output / 'probe.stdout')
    replies = obs.read_frames(output / 'probe.stderr')
    entries = obs.compare(rows, expected, actual, wanted, replies)
    entries += obs.challenge(root, rows, expected, actual, wanted, replies, selected)
    entries += continuations(root, output, rows, expected, actual, binary, lock, run)
    if run:
        faults.run(root, output, probe, lock, *single)
        bonsai.qualify(root, output, native, upstream)
    entries += faults.verify(output, *single)
    evidence = output / 'bonsai-vectors.json'
    bonsai.verify_evidence(evidence, upstream)
    record = load(evidence)
    require(record['native_sha256'] == binary and record['lock_sha256'] == lock, 'different KAT worker')
    with tempfile.TemporaryDirectory() as temp:
        require(equal(record['instrumentation']['overlay_sha256'], instrument.prepare(root, Path(temp) / 'overlay')),
                'different observer sources')
    sums = {name.lstrip('*'): value for value, name in
            (line.split(maxsplit=1) for line in (upstream / 'vectors/SHA256SUMS').read_text().splitlines())}
    require(equal(sums, record['vector_sha256']), 'different upstream vector index')
    entries += bonsai.evidence_rows(record)
    vectors, roots = obs.vectors(record, replies)
    vector_input = obs.frames(vectors)
    if run:
        (output / 'vectors.jsonl').write_bytes(vector_input)
        invoke(root, output, 'vectors', data=vector_input)
    entries += command_evidence(output, selected)
    require((output / 'vectors.jsonl').read_bytes() == vector_input and
            equal(obs.read_frames(output / 'vectors.stdout'), roots), 'Lean hash domains, digest indices or roots')
    entries += [('lean-' + r['id'], 'pq-reconstruction', 'accepted' if r['accepted'] else 'rejected-' + r['stage'])
                for r in roots]
    entries += vector_controls.qualify(root, output, root / VECTORS, vectors, roots, run=bool(run))
    tools = load(output / 'toolchain.json')
    entries += mutations.construction(root, output / 'digit-prefix', vectors, roots, tools, run=bool(run))
    directory = output / 'mutations'
    if run and not directory.exists():
        experiments = mutations.run(root, directory, rows, expected, actual, probe, native)
    else:
        experiments = mutations.verify(root, directory, rows, expected, actual)
    for group in ('runtime', 'coupled'):
        pristine = load(directory / 'pristine' / group / 'inventory.json')
        require(pristine['compiler'] == tools['lean'] and pristine['sysroot'] == tools['sysroot'],
                'mutation toolchain mismatch')
    seal = mutation_digest(root, directory)
    if run:
        (output / 'mutation-sha256').write_text(seal + '\n')
    require((output / 'mutation-sha256').read_text() == seal + '\n', 'different mutation seal')
    require(equal(load(directory / 'identities.json'), dict(probe=selected['probe']['sha256'], native=binary,
                                                           lock=lock)), 'different mutation executables')
    entries += [('mutation-' + ident, 'pq-mutation', kind) for ident, _, kind in experiments]
    cases = [dict(id=i, family=f, outcome=status) for i, f, status in entries]
    families = dict(Counter(r['family'] for r in cases))
    require(len({i for i, _, _ in entries}) == len(entries), 'duplicate execution')
    require(sorted(families) == sorted(scenario['required_families']), 'different execution families: ' + str(families))
    return families, cases


def artifacts(output):
    return [dict(path=k, **review.content(output / k)) for k in sorted(archive_files(output) - {'receipt.json'})]


def verify(root, output, probe, native, vectors, upstream, contract):
    selected = inputs(root, probe, native, vectors, upstream)
    require(selected['contractDigest'] == contract, 'different selected contract')
    obs.check_selection(selected, load(output / 'inputs.json'))
    families, cases = observations(root, output, selected, upstream, obs.selection(root))
    receipt = dict(schemaVersion=1, gate=GATE, status='passed', families=families, executions=len(cases),
                   cases=cases, artifacts=artifacts(output), failure=None)
    require(equal(receipt, load(output / 'receipt.json')), 'wrong PQ receipt')
    return receipt


def run(root, output, arguments):
    require(root == ROOT and not output.is_relative_to(root), 'use this checkout and external output')
    probe, native = arguments.probe.resolve(strict=True), arguments.native.resolve(strict=True)
    upstream, vectors = arguments.upstream.resolve(strict=True), root / VECTORS
    require(probe == root / PROBE and os.access(native, os.X_OK), 'wrong executable selection')
    selected = inputs(root, probe, native, vectors, upstream)
    require(selected['contractDigest'] == arguments.expected_contract_digest, 'unexpected contract')
    (output / 'inputs.json').write_bytes(encoded(selected))
    tools = toolchain(root)
    tools['rustc'] = subprocess.check_output(['rustc', '+1.98.1', '-Vv'], text=True)
    tools['cargo'] = subprocess.check_output(['cargo', '+1.98.1', '-V'], text=True)
    (output / 'toolchain.json').write_bytes(encoded(tools))
    selection = obs.selection(root)
    require((arguments.mutation_output is None) == (arguments.expected_mutation_digest is None),
            'select mutation directory and digest together')
    if arguments.mutation_output is not None:
        source = arguments.mutation_output.resolve(strict=True)
        require(not source.is_relative_to(root) and not output.is_relative_to(source) and
                mutation_digest(root, source) == arguments.expected_mutation_digest, 'wrong external mutation seal')
        shutil.copytree(source, output / 'mutations')
        require(mutation_digest(root, output / 'mutations') == arguments.expected_mutation_digest,
                'mutation artifacts changed during ingestion')
    with tempfile.TemporaryDirectory() as target:
        invoke(root, output, 'worker', {'<target>': target})
        require(digest(Path(target) / 'release/bonsai-native') == digest(native), 'different locked worker build')
    for name in ('features', 'build', 'downstream', 'vm', 'proofs'):
        invoke(root, output, name)
    invoke(root, output, 'contract', {'<contract>': selected['contractDigest']})
    obs.check_selection(selected, inputs(root, probe, native, vectors, upstream))
    families, cases = observations(root, output, selected, upstream, selection, run=(probe, native))
    obs.check_selection(selected, inputs(root, probe, native, vectors, upstream))
    return families, cases, artifacts(output)
