"""Opt-in V7 shielded authorization; never a Zebra transaction verdict."""
from collections import Counter
from copy import deepcopy
from hashlib import blake2b, sha256 as digest
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

import integrity
from observations import canonical_hash, sha256
from review_transport import require
import typed_coin_review as review
from typed_coin_qualification import artifacts
import v7_action_observer as observer
import v7_authorization_cases as corpus
import v7_authorization_evidence as evidence
import v7_authorization_faults as faults
import v7_authorization_mutations as mutations
from v7_digest_json import encoded, equal, load, loads
from v7_digest_qualification import toolchain
import v7_native_mutations as native_mutations

GATE = 'v7-shielded-authorization'
ROOT = Path(__file__).resolve().parents[1]
CONTROLS = 'fixtures/' + GATE + '/controls.json'
PROBE = 'lean/.lake/build/bin/v7_authorization_probe'
CRATE = 'crates/shielded-native'
NATIVE = CRATE + '/target/release/shielded-native'
CARGO = ['cargo', 'build', '--offline', '--locked', '--release']
AUDIT = ['lake', 'env', 'lean', 'Tests/V7AuthorizationDependencies.lean']
POOL = {'sapling': 2, 'orchard': 3, 'ironwood': 4}
AUDIT_SHA256 = 'a6c524ee6ff2d10b557383f8325788baa1f573ffaea40d600d4693965e9bcd2d'


def authorities(root):
    selected = ['protocol/protocol.tex'] + ['zips/zip-' + name for name in (
        '0219.md', '0224.rst', '0248.rst', '0256.md', '0257.md', '0258.md', '0280.md', '2006.md')]
    manifest = load(root / review.ZIP_MANIFEST)
    expected = {p['path']: p['sha256'] for p in manifest['files'] if p['path'] in selected}
    identities = {name: sha256(root / (review.PREFIX + name)) for name in selected}
    require(manifest['commit'] == review.PIN and identities == expected, 'wrong selected protocol or ZIP')
    return identities


def inventory():
    controls = [*native_mutations.FAULTS, *((name, w, p) for name, _, w, p, _ in mutations.FAULTS)]
    return [dict(fault=name, kind='behavioral-kill', witness=w, preserved=p) for name, w, p in controls]


def generate(factory, transcript):
    with subprocess.Popen([factory], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as worker:
        def fixture(name, messages):
            request = dict(fixture=name, messages=messages)
            worker.stdin.write(encoded(request))
            worker.stdin.flush()
            result = loads(worker.stdout.readline())
            require(set(result) == {'effect', 'auth', 'balance'}, 'fixture failed: ' + name)
            transcript.write(encoded(dict(request=request, result=result)))
            return result
        rows = corpus.cases(fixture)
        worker.stdin.close()
        require(worker.wait(timeout=30) == 0, 'fixture factory failed')
    return rows


def raw_controls(rows):
    """Change the actual original field; no observer-supplied curve points."""
    by_id = {row['id']: row for row in rows}
    for pool, field, index, value in (
        ('sapling', 'spends', 0, '01' + '00' * 31), ('sapling', 'outputs', 1, 'ff' * 32),
        ('sapling', 'outputs', 2, '01' + '00' * 31), ('orchard', 'actions', 2, '00' * 32),
        ('ironwood', 'actions', 4, '00' * 32), ('ironwood', 'actions', 1, 'ff' * 32),
    ):
        q = deepcopy(by_id[pool]['request'])
        q['id'] = f'raw-{pool}-{field}-{index}'
        parsed = corpus._read_pool(q, 1, POOL[pool])
        corpus._replace(q, 1, parsed[field][0][1][index], bytes.fromhex(value))
        expected = corpus.coinref.expected(q)
        require('error' not in expected, 'raw field rejected before native decoding')
        yield dict(id=q['id'], request=q, classification='representation', error='representation',
                   native=[], expected=expected)


def scope(q, signing, pool):
    typ = POOL[pool]
    source = corpus._read_pool(q, int(signing['occurrence']), typ)
    delta = source['delta']
    proofs = source['spendProofs'] + source['outputProofs'] if typ == 2 else [source['proof']]
    return dict(cut=q['context'], job=q['job'], ordinal=str(signing['occurrence']), epoch=str(signing['branch']),
                txid=signing['txid'], auth=signing['auth'], source=[str(signing['start']), str(signing['limit'])],
                key=[str(typ), '0'], effect=[source['effect'][0], source['effect'][3]],
                authorization=[source['auth'][0], source['auth'][3]],
                delta=[delta[0], delta[1][0], source['balance']] if delta else None,
                proofs=[p[:2] for p in proofs], records=[[s['info'][:2], s['signature'][:2]]
                    for s in source['signatures'] + [source['binding']]])


def expectation(row):
    proposal = row['expected']
    evidence = []
    if row['native']:
        # Derive job ownership from each original occurrence, not the last
        # row or the provider's claimed scope.
        signings = []
        for resolved in proposal['rows']:
            signing = resolved['signing']
            for typ in POOL.values():
                if any(site['type'] == typ and site['kind'] == 'binding' for site in signing['signatures']):
                    signings.append(signing)
        for plan, signing in zip(row['native'], signings, strict=True):
            request = {k: v for k, v in plan.items() if k != 'calls'}
            request['scope'] = scope(row['request'], signing, plan['pool'])
            balance = request['bundle']['balance']
            typ = POOL[plan['pool']]
            economic = proposal['rows'][int(signing['occurrence'])]
            require(economic['flows'][typ] == [str(max(0, balance)), str(max(0, -balance))],
                    'incorrect signed economic row: ' + row['id'])
            if balance:
                ordinal, start, value = request['scope']['delta']
                require(value == str(balance) and economic['deltas'][int(ordinal)][:4] == [str(typ), '0', value, start],
                        'incorrect nonzero original delta: ' + row['id'])
            evidence.append(dict(request=request, derived=plan['calls'][-1]['args']['key'], calls=plan['calls']))
    if row['classification'] == 'positive':
        return dict(id=row['id'], scope='v7-shielded-only', proposal=proposal, native=evidence)
    reason = row.get('error', proposal.get('error'))
    if row['classification'] == 'crypto':
        require(any(not call['accepted'] for p in evidence for call in p['calls']), 'negative with no failed use')
        reason = 'invalid'
    require(reason is not None, 'missing predicted refusal')
    return dict(id=row['id'], parent=proposal['parent'], error=reason, native=evidence)


def controls(root, rows):
    return dict(schema=1, cases=[dict(id=r['id'], family=r['classification'],
        requestSha256=canonical_hash(r['request']), expectationSha256=canonical_hash(expectation(r))) for r in rows],
        receiptFaults=list(faults.FAULTS), mutations=inventory(), schemeControl=mutations.scheme_spec(root))


def compare(expected, observed):
    require(len(expected) == len(observed), 'missing or surplus candidate observation')
    for target, actual in zip(expected, observed, strict=True):
        if not equal(target, actual):
            diff = [k for k in sorted(set(target) | set(actual)) if not equal(target.get(k), actual.get(k))]
            raise ValueError(f"{target['id']}: different {diff}, observed {actual.get('error', 'proposal')}")


def challenge(gate, expected, observed, write):
    """Alter the comparator input after verification, never an SDK result or a fixed prediction."""
    sample, healthy = (next(x for x in observed if x['id'] == ident) for ident in ('three-pool', 'absent-bundles'))
    baseline = [next(x for x in expected if x['id'] == row['id']) for row in (sample, healthy)]
    compare(baseline, [sample, healthy])
    for name in ('wrong-outcome', 'missing-reply', 'reorder-pools', 'foreign-key'):
        changed = deepcopy(sample)
        if name == 'wrong-outcome': changed['native'][1]['calls'][0]['accepted'] = 1
        if name == 'missing-reply': changed['native'][-1]['calls'].pop()
        if name == 'reorder-pools': changed['native'].reverse()
        if name == 'foreign-key': changed['native'][0]['derived'] = changed['native'][1]['derived']
        try:
            compare(baseline, [changed, healthy])
        except ValueError as error:
            require("different ['native']" in str(error), name + ': unrelated comparator failure')
            evidence.retain(gate / 'harness' / (name + '.json'), dict(fault=name, stage='consumer comparison',
                baseline='three-pool', preserved='absent-bundles', preservedSha256=canonical_hash(healthy),
                expectedSha256=canonical_hash(baseline[0]), originalSha256=canonical_hash(sample),
                altered=changed, rejection=str(error)), write)
            yield dict(family='harness', id=name, outcome='rejected')
        else:
            raise ValueError(name + ': comparator accepted corruption')


def corrupted(healthy, fault):
    evidence = []
    if fault not in ('missing-job', 'extra-job', 'duplicate-job', 'reordered-pools', 'foreign-scope',
                     'foreign-revision', 'malformed', 'cancelled', 'unavailable-parameters'):
        evidence = deepcopy(healthy['native'])
        faults.corrupt(fault, evidence)
    return dict(id=healthy['id'], parent=healthy['proposal']['parent'],
                error='invalid' if fault == 'false-verdict' else 'provider', native=evidence)


def receipt_controls(root, output, rows, expected, probe, native):
    output.mkdir()
    row = next(r for r in rows if r['id'] == 'three-pool')
    healthy = next(t for t in expected if t['id'] == row['id'])
    for fault in faults.FAULTS:
        env = dict(os.environ, ZPOON_V7_NATIVE=str(native), ZPOON_V7_FAULT=fault)
        actual, = mutations.execute([probe, root / 'tools/v7_authorization_faults.py'], root, env, encoded(row['request']))
        target = corrupted(healthy, fault)
        require(equal(actual, target), 'wrong receipt failure stage: ' + fault + ': ' + str(actual.get('error')))
        (output / (fault + '.json')).write_bytes(encoded(actual))
        yield dict(family='receipts', id=fault, outcome=target['error'])


def parameters(root):
    crate = root / CRATE
    metadata = loads(subprocess.check_output(['cargo', 'metadata', '--offline', '--locked', '--format-version', '1'], cwd=crate))
    paths = {p['name']: Path(p['manifest_path']).parent for p in metadata['packages']}
    lock = tomllib.loads((crate / 'Cargo.lock').read_text())['package']
    upstream = tomllib.loads((root / 'crates/offline-native/Cargo.lock').read_text())['package']
    versions = {(p['name'], p['version'], p.get('checksum')) for p in upstream}
    require(all((p['name'], p['version'], p['checksum']) in versions for p in lock if 'source' in p),
            'unreviewed SDK dependency')
    keys = {}
    for name, n, ic, identity in (
        ('spend', 47958396, 8, 'e0e847a3937ce78989e3416e908439a1d853287863645095d5e2bbadeeec9869'),
        ('output', 3592860, 6, 'd7a655f6f58745f17bf5344682d25d15967e39b575d072335e14ace0a871bd0c')):
        parts = range(1, 6) if name == 'spend' else [6]
        files = [paths[f'wagyu-zcash-parameters-{i}'] / f'src/sapling-{name}-{j}.params'
                 for j, i in enumerate(parts, 1)]
        key = files[0].read_bytes()[:868 + 96 * ic]
        require(sum(p.stat().st_size for p in files) == n and int.from_bytes(key[864:868], 'big') == ic and
                digest(key).hexdigest() == identity, 'wrong Sapling key: ' + name)
        h = blake2b()
        for path in files: h.update(path.read_bytes())
        keys[name] = dict(bytes=n, blake2b=h.hexdigest(), ic=ic, keySha256=identity)
    keys['PostNu6_3'] = dict(descriptionSha256=sha256(paths['orchard'] / 'src/circuit_data/circuit_description_post_nu6_3'),
                            constructorSha256=sha256(paths['orchard'] / 'src/circuit.rs'))
    return keys


def selection(root):
    scenario, = [s for s in load(root / 'requirements/model.json')['scenarios'] if s['id'] == 'scenario:experimental-' + GATE]
    require(sha256(root / CONTROLS) == scenario['authorization_controls_sha256'] and
            equal(inventory(), scenario['authorization_mutations']), 'different campaign selection')
    return scenario


def inputs(root, probe, native, contract):
    sources = review.sources(root, root / 'vendor/zebra')
    pin = load(root / 'requirements/vendor-zebra.json')
    require(dict(sources)['vendor/zebra'] == pin['contentSha256'], 'wrong Zebra source')
    claims = [c for c in contract['claims'] if c['rule'] == 'rule:transaction:experimental-' + GATE]
    require(claims and all(set(c['axioms']) <= {'Classical.choice', 'propext', 'Quot.sound'} for c in claims),
            'missing or nonstandard authorization claims')
    return dict(sourceSha256=canonical_hash(sources), contractDigest=contract['digest'], zipRevision=review.PIN,
                profileSha256=sha256(root / 'profiles/configured-regtest-nu7.json'), zebra=pin, authorities=authorities(root),
                lockSha256=sha256(root / CRATE / 'Cargo.lock'), keys=parameters(root),
                probeSha256=sha256(probe), nativeSha256=sha256(native), tools=toolchain(root))


def run(root, output, arguments):
    require(root == ROOT and not output.is_relative_to(root), 'select this checkout and a fresh external output')
    probe = arguments.probe.resolve(strict=True)
    require(probe == root / PROBE, 'wrong compiled authorization probe')
    contract = integrity.read_contract(root / 'requirements/current-contract.json')
    require(contract['digest'] == arguments.expected_contract_digest, 'unexpected authorization contract')
    scenario = selection(root)
    native = root / NATIVE
    with tempfile.TemporaryDirectory() as work:
        factory = Path(work) / 'fixture'
        subprocess.run([*CARGO, '--features', 'fixture-factory'], cwd=root / CRATE, check=True)
        shutil.copy2(native, factory)
        factory_hash = sha256(factory)
        subprocess.run(CARGO, cwd=root / CRATE, check=True)
        selected = inputs(root, probe, native, contract)
        with (output / 'fixtures.jsonl').open('xb') as transcript:
            rows = generate(factory, transcript)
    rows.extend(list(raw_controls(rows)))
    targets = [expectation(r) for r in rows]
    require(equal(controls(root, rows), load(root / CONTROLS)), 'fixture or expectation inventory differs')
    payload = b''.join(encoded(r['request']) for r in rows)
    (output / 'requests.jsonl').write_bytes(payload)
    (output / 'expected.jsonl').write_bytes(b''.join(map(encoded, targets)))
    audit = subprocess.run(AUDIT, cwd=root / 'lean', check=True, capture_output=True, timeout=180)
    require(not audit.stderr and digest(audit.stdout).hexdigest() == AUDIT_SHA256, 'incomplete kernel dependency audit')
    (output / 'audit.stdout').write_bytes(audit.stdout)
    observed = mutations.execute([probe, native], root, os.environ, payload)
    (output / 'observed.jsonl').write_bytes(b''.join(map(encoded, observed)))
    compare(targets, observed)
    results = [dict(id=r['id'], family=r['classification'], outcome=o.get('error', 'shielded-coverage'))
               for r, o in zip(rows, observed, strict=True)]
    results.append(evidence.index_control(root, output, True))
    results.extend(challenge(output, targets, observed, True))
    results.extend(evidence.operational(root, output, rows, targets, True, probe, native))
    results.extend(receipt_controls(root, output / 'receipts', rows, targets, probe, native))
    summary = observer.observe(root, output / 'sdk', targets, native)
    results.extend(dict(family='consumed-matrix', id=f"{r['id']}-{r['ordinal']}-{r['pool']}", outcome='exact')
                   for r in load(output / 'sdk/observed-matrices.json'))
    native_results = native_mutations.run(root, output / 'native-mutations', targets, native)
    require([r['id'] for r in native_results] == [x[0] for x in native_mutations.FAULTS], 'missing native mutation')
    mutations.run(root, output / 'lean-mutations', rows, probe, native)
    results.append(mutations.SCHEME_CASE)
    results.extend(dict(family='mutation', id=f['fault'], outcome=f['kind']) for f in inventory())
    families = dict(Counter(c['family'] for c in results))
    require(set(families) == set(scenario['required_families']), 'missing authorization family')
    require(equal(selected, inputs(root, probe, native, contract)), 'campaign inputs changed')
    (output / 'claims.json').write_bytes(encoded([c for c in contract['claims']
        if c['rule'] == 'rule:transaction:experimental-' + GATE]))
    (output / 'campaign.json').write_bytes(encoded(dict(selected, fixtureSha256=factory_hash,
        matrices=summary['cases'], audit=AUDIT, cargo=CARGO, probe=[PROBE,NATIVE], worker='individual-verifiers',
        zebraTransactionVerdict='unavailable for V7')))
    linked = evidence.link(output, root / CONTROLS, results, True)
    return families, linked, artifacts(output)
