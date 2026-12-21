"""Paired settlement-source/executable mutation against frozen original blocks.

This is separate from the five historical mutants.  It builds a private Lake
workspace and checks the original independent byte-case expectations against
both the unmodified and paired-mutant probes.  It does not publish state.
"""
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

import mutation_module_closure

SPEC = 'Zcash.Experimental.NU8.Fees.BatchSpec'
EXEC = 'Zcash.Experimental.NU8.Fees.BatchExec'
PROOF = 'Zcash.Experimental.NU8.Fees.BatchProofs'
PROBE = 'Zcash.Runtime.NU8EconomicsProbe'
COIN_SPEC = 'Zcash.Experimental.NU8.Coins.EconomicsSpec'
COIN_PROOF = 'Zcash.Experimental.NU8.Coins.EconomicsProofs'
CASES = {
    'economic-funded-v7': ('0a240cef5dd569bb78a5835f904ef37dd27255515b6e0850119ab63ea625b41d',
                           'a9a78df6cf7058658906e7de0afbd4a0db688db3bd3e0a9e17bf11c300a91608'),
    'economic-expired-v7': ('61075612ab488f4d3d9d94a9a9cdc185b70ce1bd1dcb45340a2342046c2ed795',
                            'd4da83f6da582e2facaffebbe042d89ea1f04e9759177415dac9659548da72a1'),
}


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n')


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError('non-unique mutation anchor: ' + old)
    return text.replace(old, new, 1)


def command(argv, cwd, env, payload=None, timeout=1800):
    try:
        p = subprocess.run(argv, cwd=cwd, env=env, input=payload, text=True,
                           capture_output=True, timeout=timeout)
        return {'argv': list(map(str, argv)), 'returncode': p.returncode,
                'stdout': p.stdout, 'stderr': p.stderr}
    except subprocess.TimeoutExpired as e:
        return {'argv': list(map(str, argv)), 'returncode': None, 'timeout': True,
                'stdout': (e.stdout or b'').decode() if isinstance(e.stdout, bytes) else (e.stdout or ''),
                'stderr': (e.stderr or b'').decode() if isinstance(e.stderr, bytes) else (e.stderr or '')}
    except OSError as e:
        return {'argv': list(map(str, argv)), 'returncode': None, 'operational': str(e),
                'stdout': '', 'stderr': ''}


def sanitize(value, root, temp):
    replacements = sorted(((str(temp), '<workspace>'), (str(root), '<root>'),
                           (str(Path.home()), '<home>'),
                           ('/opt/homebrew', '<homebrew>'),
                           ('/usr/bin', '<system-bin>')),
                          key=lambda item: len(item[0]), reverse=True)
    if isinstance(value, str):
        for old, new in replacements:
            value = value.replace(old, new)
        return re.sub(r'/(?:private/)?(?:Users|var/folders)/[^\s\"\\,:)]*', '<local-path>', value)
    if isinstance(value, list):
        return [sanitize(v, root, temp) for v in value]
    if isinstance(value, dict):
        return {k: sanitize(v, root, temp) for k, v in value.items()}
    return value


def decode(result, ids):
    if result['returncode'] != 0:
        raise ValueError('probe did not complete successfully')
    rows = [json.loads(line) for line in result['stdout'].splitlines()]
    if [r.get('id') for r in rows] != ids:
        raise ValueError('probe response identities differ')
    return rows


def run(root, directory):
    root, directory = Path(root).resolve(), Path(directory).absolute()
    directory.mkdir(parents=True, exist_ok=True)
    if any(directory.iterdir()):
        raise ValueError('coupled evidence directory must be empty')
    leanroot = root / 'lean'
    native = root / 'artifacts/nu8-economics-native/pinned-production/debug/shielded-native'
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH')}
    inputs, expected = {}, {}
    for ident, (input_hash, expected_hash) in CASES.items():
        case = root / 'artifacts/nu8-economics/cases' / ident
        inp, exp = case / 'input.json', case / 'expectation.json'
        if digest(inp) != input_hash or digest(exp) != expected_hash:
            raise ValueError('frozen original case identity differs: ' + ident)
        inputs[ident], expected[ident] = json.loads(inp.read_bytes()), json.loads(exp.read_bytes())
        shutil.copyfile(inp, directory / (ident + '-input.json'))
        shutil.copyfile(exp, directory / (ident + '-expectation.json'))
    funded = expected['economic-funded-v7']
    control = expected['economic-expired-v7']
    if (funded['fdldf'] != 8333334 or funded['deferred'] != 12500001 or
            funded['balances'] != [1083333348, 0, 0, 0, 100, 12500101, 8333334] or
            control['status'] != 'ok' or control['fdldf'] != 0):
        raise ValueError('frozen independent expectations differ')
    payload = ''.join(json.dumps(inputs[i], separators=(',', ':')) + '\n' for i in CASES)
    (directory / 'requests.jsonl').write_text(payload)
    save(directory / 'expectations.json', expected)
    closure = mutation_module_closure.Closure(root, [PROBE, PROOF], None)
    affected = closure.affected([SPEC, EXEC, COIN_SPEC], [PROBE, PROOF])
    sources = {m: digest(leanroot / closure.relative(m)) for m in closure.order}
    coin_proof_source = (leanroot / closure.relative(COIN_PROOF)).read_text()
    proof_header, marker, _ = coin_proof_source.partition('theorem previousCoins_iff')
    section = coin_proof_source.split('theorem settlementRows_iff', 1)
    if not marker or len(section) != 2 or 'private theorem step_ok' not in section[1]:
        raise ValueError('coin proof extraction anchors differ')
    proof_section = 'theorem settlementRows_iff' + section[1].split('private theorem step_ok', 1)[0]
    coin_proof_text = proof_header + proof_section + '\nend Zcash.Experimental.NU8.Coins\n'
    (directory / 'EconomicsProofs.original.lean').write_text(coin_proof_source)
    (directory / 'CoupledCoinProof.lean').write_text(coin_proof_text)
    embedded = {'profiles/configured-regtest-nu7.json'}
    for module in closure.order:
        source = leanroot / closure.relative(module)
        for reference in re.findall(r'include_str\s+\"([^\"]+)\"', source.read_text()):
            path = (source.parent / reference).resolve(strict=True)
            if not path.is_relative_to(root) or not path.is_file():
                raise ValueError('external embedded input: ' + reference)
            embedded.add(path.relative_to(root).as_posix())
    result = {'classification': 'incomplete', 'inputs': CASES, 'sourceSha256': sources,
              'coinProofSourceSha256': hashlib.sha256(coin_proof_source.encode()).hexdigest(),
              'coinProofExcerptSha256': hashlib.sha256(coin_proof_text.encode()).hexdigest(),
              'affectedModules': affected, 'native': {'path': '<root>/' + str(native.relative_to(root)), 'sha256': digest(native)},
              'scope': 'supplied configured snapshots, original block bytes; no full acceptance or public ancestry',
              'separatingArithmetic': {'expectedFdldf': 8333334, 'mutantFdldf': 0,
                                       'expectedIssued': sum(funded['balances']),
                                       'mutantIssued': sum(funded['balances']) - 8333334,
                                       'issuedDeficit': 8333334,
                                       'deferredBefore': 100, 'deferredCredit': 12500001}}
    save(directory / 'summary.json', result)
    with tempfile.TemporaryDirectory(prefix='nu8-coupled-') as name:
        temp = Path(name)
        work = temp / 'lean'
        # Do not let Lake write to the shared checkout or shared build products.
        # macOS APFS clones avoid copying the private build byte-for-byte; other
        # systems use ordinary copies.  No hard links are used.
        shutil.copytree(leanroot, work, ignore=shutil.ignore_patterns('.lake'))
        if any(digest(work / closure.relative(m)) != sources[m] for m in closure.order):
            raise ValueError('source changed while snapshotting closure')
        (work / '.lake').mkdir()
        shared = leanroot / '.lake/build'
        clone = command(['cp', '-cR', str(shared), str(work / '.lake/build')], root, env, timeout=300)
        if clone['returncode'] != 0:
            shutil.rmtree(work / '.lake/build', ignore_errors=True)
            shutil.copytree(shared, work / '.lake/build')
        for rel in sorted(embedded):
            target = temp / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / rel, target)
        result['embeddedInputs'] = {rel: digest(temp / rel) for rel in sorted(embedded)}
        for rel in sorted(embedded):
            retained = directory / 'embedded-inputs' / rel
            retained.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(temp / rel, retained)
        versions = {name: command(args, work, env, timeout=30) for name, args in
                    [('lean', ['lake', 'env', 'lean', '--version']), ('lake', ['lake', '--version']),
                     ('cc', ['cc', '--version'])]}
        result['toolchain'] = sanitize(versions, root, temp)
        executables = {'python': Path(sys.executable).resolve(),
                       'lake': Path(shutil.which('lake')).resolve(),
                       'cc': Path(shutil.which('cc')).resolve()}
        result['buildExecutables'] = {name: {'path': sanitize(str(path), root, temp), 'sha256': digest(path)}
                                      for name, path in executables.items()}
        result['harnessSha256'] = digest(Path(__file__).resolve())
        pin = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
        version = versions['lean']
        if (version['returncode'] != 0 or pin['source_commit'] not in version['stdout'] or
                pin['release'].lstrip('v') not in version['stdout'] or
                (work / 'lean-toolchain').read_text().strip() != pin['toolchain']):
            result['classification'] = 'toolchain_failure'
            save(directory / 'summary.json', result)
            return result
        prefix = command(['lake', 'env', 'lean', '--print-prefix'], work, env, timeout=30)
        if prefix['returncode'] != 0:
            result['classification'] = 'toolchain_failure'
            save(directory / 'summary.json', result)
            return result
        compiler = Path(prefix['stdout'].strip()) / 'bin/lean'
        result['compiler'] = {'path': sanitize(str(compiler), root, temp), 'sha256': digest(compiler),
                              'sysrootSha256': mutation_module_closure.sysroot_digest(compiler.parent.parent)}
        result['toolchainLockSha256'] = digest(root / 'toolchains.lock.toml')
        lake = ['lake', 'build', 'nu8_economics_probe', '+' + PROOF]
        baseline_build = command(lake, work, env)
        save(directory / 'baseline-build.json', sanitize(baseline_build, root, temp))
        if baseline_build['returncode'] != 0:
            result['classification'] = 'baseline_build_failure'
            save(directory / 'summary.json', result)
            return result
        binary = work / '.lake/build/bin/nu8_economics_probe'
        result['baselineProbeSha256'] = digest(binary)
        baseline = command([str(binary), str(native)], temp, env, payload, timeout=180)
        save(directory / 'baseline-execution.json', sanitize(baseline, root, temp))
        try:
            original = decode(baseline, list(CASES))
        except (ValueError, KeyError, TypeError):
            result['classification'] = 'baseline_operational_failure'
            save(directory / 'summary.json', result)
            return result
        if any(row.get(side) != expected[row['id']] for row in original for side in ('pure', 'staged')):
            result['classification'] = 'baseline_mismatch'
            save(directory / 'summary.json', result)
            return result
        changes = {}
        for module in (SPEC, EXEC, PROOF, COIN_SPEC):
            path = work / closure.relative(module)
            old = path.read_text()
            if module == COIN_SPEC:
                new = replace(old, 'out.fdldf = b.fdldf + Fees.credit f.deposits 1',
                              'out.fdldf = b.fdldf + 0')
                new = replace(new, 'f.total = Fees.credit f.deposits 0 + Fees.credit f.deposits 1',
                              'Fees.credit f.deposits 0 = Fees.credit f.deposits 0 + 0')
            elif module == EXEC:
                new = replace(old, 'let other := credit f.deposits 1', 'let other := 0')
                new = replace(new, 'if f.total = d + other ∧ issuedOk co out',
                              'if credit f.deposits 0 = d + other ∧ issuedOk co out')
            else:
                new = replace(old, 'out.fdldf = b.fdldf + credit f.deposits 1',
                              'out.fdldf = b.fdldf + 0')
                new = replace(new, 'f.total = credit f.deposits 0 + credit f.deposits 1',
                              'credit f.deposits 0 = credit f.deposits 0 + 0')
            path.write_text(new)
            changes[module] = hashlib.sha256(new.encode()).hexdigest()
            (directory / (module.rsplit('.', 1)[-1] + '.original.lean')).write_text(old)
            (directory / (module.rsplit('.', 1)[-1] + '.lean')).write_text(new)
            (directory / (module.rsplit('.', 1)[-1] + '.diff')).write_text(
                ''.join(difflib.unified_diff(old.splitlines(keepends=True), new.splitlines(keepends=True),
                                             fromfile=module + ':original', tofile=module + ':mutant')))
        result['mutatedSourceSha256'] = changes
        # Invalidate every reverse importer, including companion artifacts and
        # native objects, before building either executable or correspondence.
        build = work / '.lake/build'
        for module in affected:
            rel = Path(*module.split('.'))
            for tree in ('lib/lean', 'ir'):
                parent = build / tree / rel.parent
                if parent.is_dir():
                    for artifact in parent.glob(rel.name + '.*'):
                        if artifact.is_file():
                            artifact.unlink()
        mutant_build = command(lake, work, env)
        save(directory / 'mutant-build.json', sanitize(mutant_build, root, temp))
        if mutant_build['returncode'] != 0:
            result['classification'] = 'mutant_build_failure'
            save(directory / 'summary.json', result)
            return result
        result['localCorrespondence'] = {'module': PROOF, 'theorems': ['settleBy_iff', 'settle_iff'],
                                         'classification': 'compiled',
                                         'oleanSha256': digest(build / 'lib/lean' / Path(*PROOF.split('.')).with_suffix('.olean'))}
        coin_proof = work / 'CoupledCoinProof.lean'
        coin_proof.write_text(coin_proof_text)
        coin_build = command(['lake', 'env', 'lean', '-o', 'CoupledCoinProof.olean',
                              'CoupledCoinProof.lean'], work, env, timeout=180)
        save(directory / 'coin-correspondence-build.json', sanitize(coin_build, root, temp))
        if coin_build['returncode'] != 0:
            result['classification'] = 'coin_correspondence_build_failure'
            save(directory / 'summary.json', result)
            return result
        result['coinCorrespondence'] = {'source': COIN_PROOF,
                                        'theorems': ['settlementRows_iff', 'economicSettle_iff'],
                                        'classification': 'compiled',
                                        'oleanSha256': digest(work / 'CoupledCoinProof.olean'),
                                        'scope': 'original theorem excerpts; no settlement_transfer theorem'}
        result['mutantProbeSha256'] = digest(binary)
        # Bind every imported source and each generated object/companion role;
        # this records the actual closure rather than a stale import assertion.
        artifacts = {}
        for module in closure.order:
            rel = Path(*module.split('.'))
            files = []
            for tree in ('lib/lean', 'ir'):
                parent = build / tree / rel.parent
                if parent.is_dir():
                    files.extend(p for p in parent.glob(rel.name + '.*') if p.is_file())
            if not (build / 'lib/lean' / rel.with_suffix('.olean')).is_file():
                raise ValueError('missing effective import artifact: ' + module)
            artifacts[module] = {str(p.relative_to(build)): digest(p) for p in sorted(files)}
        save(directory / 'build-identities.json', artifacts)
        mutant = command([str(binary), str(native)], temp, env, payload, timeout=180)
        save(directory / 'mutant-execution.json', sanitize(mutant, root, temp))
        try:
            observed = decode(mutant, list(CASES))
            rows = {r['id']: r for r in observed}
            bad = dict(funded)
            bad['balances'] = funded['balances'].copy()
            bad['balances'][6] = 0
            # Schedule reports the correct contribution; the defect is in the
            # installed coordinates, not in the independently derived plan.
            if (all(rows['economic-expired-v7'][s] == control for s in ('pure', 'staged')) and
                    all(rows['economic-funded-v7'][s] == bad for s in ('pure', 'staged'))):
                result['classification'] = 'semantic_kill'
            else:
                result['classification'] = 'unexpected_observation'
        except (ValueError, KeyError, TypeError):
            result['classification'] = 'mutant_operational_failure'
        save(directory / 'summary.json', result)
        return result
