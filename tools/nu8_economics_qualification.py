"""Original-source economics campaign. Run from a clean NU8 checkout.

Only --inventory writes a tracked file. --observe and --seal allow the explicitly
separate mutation and private-body campaigns to share immutable observations.
"""
import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import tomllib

import nu8_economics_cases as corpus
import nu8_recoverable as signed
from nu8_recovery_exchange import unique
from review_transport import require

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'artifacts/nu8-economics-repair'
BUILD = ROOT / 'artifacts/nu8-economics-native'
PROBE = ROOT / 'lean/.lake/build/bin/nu8_economics_probe'
PRODUCTION = BUILD / 'pinned-production/debug/shielded-native'
FACTORY = BUILD / 'pinned-factory/debug/shielded-native'
ANCHOR = ROOT / 'fixtures/nu8-economics/review-case-ids.json'
LOCK = ROOT / 'crates/shielded-native/Cargo.lock'
POSITIVE = 'economic-v7-genuine-ironwood'


def encoded(data):
    return (json.dumps(data, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def load(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(encoded(data))


def invoke(command, data=b'', cwd=ROOT, timeout=120):
    p = subprocess.run(command, cwd=cwd, input=data, capture_output=True, timeout=timeout, check=False)
    require(p.returncode == 0, f'{command[0]} exited {p.returncode}: {p.stderr[-1000:]!r} {p.stdout[-500:]!r}')
    return p.stdout, p.stderr


def build():
    BUILD.mkdir(parents=True, exist_ok=True)
    for kind in ('production', 'factory'):
        args = ['--locked', '--manifest-path', 'crates/shielded-native/Cargo.toml',
                '--target-dir', str((BUILD / ('pinned-' + kind)).relative_to(ROOT))]
        if kind == 'factory':
            args += ['--features', 'fixture-factory']
        _, log = invoke(['cargo', 'build', *args], timeout=900)
        (BUILD / f'pinned-{kind}.log').write_bytes(log)
    out, err = invoke(['cargo', 'test', *args, '--bin', 'shielded-native', '--', '--test-threads=1'])
    (BUILD / 'pinned-tests.log').write_bytes(err + out)
    invoke(['lake', 'build', 'nu8_economics_probe', 'Tests.NU8EconomicsDependencies',
            'Tests.NU8EconomicsPayouts', 'fees_nsm_probe', 'typed_coin_probe'], cwd=ROOT/'lean', timeout=900)


def identities():
    pins = tomllib.loads((ROOT/'toolchains.lock.toml').read_text())
    rust = invoke(['rustc', '-Vv'])[0].decode().strip()
    lean = invoke(['lean', '--version'], cwd=ROOT/'lean')[0].decode().strip()
    require(pins['project']['rust_commit'] in rust and pins['lean']['source_commit'] in lean,
            'unreviewed toolchain')
    return [dict(name=name, sha256=digest(path), architecture=platform.machine(), toolchain=tool,
                 excluded=True, lockSha256=digest(lock)) for name, path, tool, lock in (
        ('production', PRODUCTION, rust, LOCK), ('fixture-factory', FACTORY, rust, LOCK),
        ('nu8_economics_probe', PROBE, lean, ROOT/'toolchains.lock.toml'))]


def native(binary, requests):
    data, err = invoke([binary], b''.join(map(encoded, requests)))
    require(not err, 'native process diagnostics')
    values = [json.loads(line, object_pairs_hook=unique) for line in data.splitlines()]
    require(len(values) == len(requests) and all('error' not in r for r in values), 'native response')
    return values


def authorized_fixture():
    # Provisional fixture effects select the messages. Verify all real proof and
    # signature sites from the *final* original occurrence independently.
    s, e, d, n = corpus._schedule(600, 20001, 'funded')
    receipts = []
    class Factory:
        def fixture(self, name, messages):
            request = dict(fixture=name,messages=messages)
            result, = native(FACTORY,[request])
            receipts.append([request,result])
            return result
    raw, plans = signed.build_v7_coinbase(corpus.BRANCH,600,s+e,0,0,s+e-d-n-5,Factory(),
                                          deposits=[(0,d),(1,n)])
    plan, = plans
    q = dict(pool=plan['pool'],revision=plan['revision'],bundle=plan['bundle'],scope=dict(height=600,ordinal=0))
    reply, = native(PRODUCTION,[q])
    require(reply.get('request') == q and reply['calls'] == plan['calls'] and len(reply['calls']) == 4 and
            all(c['accepted'] is True for c in reply['calls']) and reply['derived'] == plan['calls'][-1]['args']['key'],
            'aggregate proof, binding key or signature verification differs from original inputs')
    provisional, signing = receipts
    save(BUILD/'fixture.json',provisional[1])
    save(OUT/'mutation-fixture.json',provisional[1])
    save(OUT/'signed.json',dict(provisional=provisional,signing=signing,original=raw.hex(),verification=[q,reply]))
    return signing[1], raw


def flipped(value):
    return f'{int(value[:2],16)^1:02x}' + value[2:]


def controls(q, received):
    def row(name, reason, mode='receipt', status='provider', reply=None):
        ident = 'economic-replay-' + name
        return ident, 'replay', dict(id=ident,request=dict(q,id=ident),mode=mode,reply=reply), dict(status=status,reason=reason)
    for name in ('binding','source','revision'):
        yield row(name,'recovery association',name)
    yield row('generation','recovery','stale','stale')
    for kind in ('ironwoodRecovery','recoveredOutputs'):
        for name, change, reason in [('omit',lambda x:x[1:],'association'),
                                     ('extra',lambda x:x+x[:1],'cardinality'),
                                     ('reverse',lambda x:x[::-1],'association'),
                                     ('duplicate',lambda x:x[:1]*2,'association'),
                                     ('truncate',lambda x:x[:1],'cardinality')]:
            r = deepcopy(received)
            r[kind] = change(r[kind])
            if kind == 'recoveredOutputs' and reason == 'association':
                reason = 'summary'
            yield row(kind+'-'+name,reason,reply=r)
    for field in ('recipient','value','plaintextVersion','outputIndex'):
        r = deepcopy(received)
        out = r['recoveredOutputs'][0]
        out[field] = flipped(out[field]) if field == 'recipient' else out[field]+1
        yield row('wrong-'+field,'summary',reply=r)
    for field in ('rawSha256','action','branchId','actionIndex','sdkPlaintext'):
        r = deepcopy(received)
        t = r['ironwoodRecovery'][0]
        t[field] = flipped(t[field]) if isinstance(t[field],str) else t[field]+1
        yield row('wrong-'+field,'plaintext' if field == 'sdkPlaintext' else 'association',reply=r)
    for name in ('ock','kdf','commit','epk','note'):
        r = deepcopy(received)
        call, = [c for c in r['ironwoodRecovery'][0]['calls'] if c['role'] == name]
        call['output'] = flipped(call['output'])
        yield row('wrong-'+name,'recovery',reply=r)
    for name in ('missing','surplus'):
        r = deepcopy(received)
        calls = r['ironwoodRecovery'][0]['calls']
        if name == 'missing':
            calls.pop()
        else:
            calls.append(calls[-1])
        yield row(name+'-primitive','recovery',reply=r)
    yield row('malformed','malformed recovery',reply=dict(received,extra=True))
    yield row('foreign-invalid','malformed recovery',reply=dict(ok=False,code='invalid-note',request={},actionIndex=0))
    yield row('contradiction','recovery error',reply={'error':'native trace contradiction'})
    yield row('unavailable','capability','observed','operational')
    ident = 'economic-replay-continuation'
    yield ident, 'replay', dict(id=ident,request=dict(q,id=ident,job=q['job']+1),mode='observed',reply=None), None


def inputs(fixture, received):
    base = corpus.cases(fixture)
    for ident,family,q,expected in base:
        yield ident,family,dict(id=ident,request=q,mode='observed',reply=None),expected
    _,_,q,ok = next(r for r in base if r[0] == POSITIVE)
    _,_,legacy,_ = next(r for r in base if r[0] == 'economic-v6-genuine-ironwood')
    # Change only a signature byte and recompute the block commitments. The
    # transaction root is unchanged, but the original receipt is now foreign.
    raw = bytearray.fromhex(q['sourceHex'])
    raw[-1] ^= 1
    other = corpus.original('economic-replay-changed-authorization',q['job'],600,'funded',
                            q['reserve'],q['balances'],q['entries'],raw,q['parentTip'],'13'*32,construct=True)
    require(q['sourceHex'][72:136] == other['sourceHex'][72:136] and
            q['sourceHex'][136:200] != other['sourceHex'][136:200], 'wrong authorization-only control')
    for name,request in (('changed-authorization',other),('cross-format',legacy)):
        ident = 'economic-replay-'+name
        yield (ident,'replay',dict(id=ident,request=dict(request,id=ident),mode='receipt',reply=received),
               dict(status='provider',reason='association'))
    for ident,family,data,expected in controls(q,received):
        yield ident,family,data,expected if expected is not None else ok


def inventory():
    fixture = load(BUILD/'fixture.json')
    received = load(BUILD/'recovery-response.json')
    save(ANCHOR,[dict(id=i,family=f) for i,f,_,_ in inputs(fixture,received)])


def probe(batch, binary):
    data,err = invoke([PROBE,binary],b''.join(encoded(q) for _,_,q,_ in batch))
    require(not err, 'economic probe diagnostics: '+repr(err[:300]))
    return [json.loads(line,object_pairs_hook=unique) for line in data.splitlines()]


def observe():
    before = identities()
    save(OUT/'native.json', before)
    save(OUT/'execution-sources.json',sources())
    fixture, raw = authorized_fixture()
    base = corpus.cases(fixture)
    _,_,q,_ = next(r for r in base if r[0] == POSITIVE)
    block = bytes.fromhex(q['sourceHex'])
    require(block.endswith(raw), 'authorization belongs to a different coinbase')
    request = signed.recovery_request(corpus.BRANCH,block,raw)
    received, = native(PRODUCTION,[request])
    save(BUILD/'recovery-response.json',received)
    require([o['value'] for o in received['recoveredOutputs']] == [5,0], 'SDK values')
    rows = list(inputs(fixture,received))
    require(load(ANCHOR) == [dict(id=i,family=f) for i,f,_,_ in rows], 'stale economic case inventory')
    require(len({i for i,*_ in rows}) == len(rows), 'duplicate case')
    reports = probe(rows[:-2], PRODUCTION)
    reports.extend(probe(rows[-2:-1], BUILD/'absent-provider'))
    reports.extend(probe(rows[-1:], PRODUCTION))
    index,records,errors = [],[],[]
    for (ident,family,data,expected),result in zip(rows,reports,strict=True):
        require(result['id'] == ident,'foreign response')
        if result['pure'] != expected or result['staged'] != expected:
            errors.append((ident,expected,result['pure'],result['staged']))
        if ident == POSITIVE:
            require(result['exchanges'] == [dict(request=request,response=received,exit=0)],
                    'native recovery input not the independently selected occurrence')
        if ident in ('economic-v6-genuine-ironwood',POSITIVE):
            exchange, = result['exchanges']
            source = bytes.fromhex(data['request']['sourceHex'])
            require(exchange['request']['rawSha256'] == hashlib.sha256(source).hexdigest(), 'wrong fingerprint')
            for i, t in enumerate(exchange['response']['ironwoodRecovery']):
                require(t['actionIndex']==i and t['action']==exchange['request']['actions'][i]
                        and bytes.fromhex(t['action']) in source, 'foreign recovered action')
        record = dict(id=ident,family=family)
        item = record.copy()
        for role,content in [('input',data),('observation',result),('expectation',expected)]:
            path = f'cases/{ident}/{role}.json'
            save(OUT/path,content)
            record[role] = path
            item[role] = digest(OUT/path)
        records.append(record)
        index.append(item)
    require(not errors,'economic discrepancies: '+repr(errors[:8]))
    require(before == identities(), 'native executable drift during campaign')
    save(OUT/'cases.json',index)
    save(OUT/'records.json',records)
    print(f'{len(rows)} economic cases: pure and staged observations agree with independent expectations')


def sources():
    from mutation_module_closure import Closure
    closure = Closure(ROOT,['Tests.NU8EconomicsDependencies','Tests.NU8EconomicsPayouts'],None)
    inputs = [p for p in (ROOT/'tools').glob('*.py') if p.name.startswith((
        'v7_', 'nu8_', 'typed_coin_', 'fees_', 'orchard_', 'sapling_', 'mixed_block_', 'v6_', 'zip'))]
    # Detached reconsumers and controller importers do not produce any
    # standalone probe input or result. They are bound as distribution sources.
    inputs = [p for p in inputs if p.stem not in {
        'nu8_economics_reconsume', 'nu8_economics_review', 'nu8_economics_joined',
        'nu8_economics_live', 'nu8_economics_live_check', 'nu8_economics_repair',
        'nu8_economics_coupled', 'nu8_economics_import'}]
    inputs += list((ROOT/'crates/shielded-native/src').glob('*.rs'))
    inputs += [LOCK, LOCK.with_name('Cargo.toml'), ROOT/'crates/offline-native/src/historical/ironwood_recovery.rs',
               ROOT/'decisions/modern-conformance.json', ROOT/'lean/lakefile.toml', ROOT/'toolchains.lock.toml',
               ROOT/'profiles/configured-regtest-nu7.json', *(ROOT/'fixtures/nu8-economics').glob('*.json')]
    return {**{'lean/'+k.replace('.','/')+'.lean':v for k,v in closure.sources.items()},
            **{p.relative_to(ROOT).as_posix():digest(p) for p in inputs}}


def dependencies():
    from lean_artifacts import module_files, require_standalone
    require_standalone(ROOT / 'lean')
    from mutation_module_closure import Closure
    from nu8_economics_review import object_id, tree_id, forbidden
    closure = Closure(ROOT,['Tests.NU8EconomicsDependencies','Tests.NU8EconomicsPayouts'],None)
    artifacts = {}
    for module in closure.order:
        path = ROOT / 'lean/.lake/build/lib/lean' / Path(*module.split('.')).with_suffix('.olean')
        artifacts[module] = {role:digest(p) for role,p in module_files(path).items()}
    prefix = Path(invoke(['lean','--print-prefix'],cwd=ROOT/'lean')[0].decode().strip())
    save(OUT/'lean.json',dict(modules=artifacts,imports=closure.graph,sourceSha256=closure.sources,
         compilerSha256=digest(prefix/'bin/lean'),excluded=True,recheck='Rebuild all companions before rechecking.'))
    decision = load(ROOT/'decisions/modern-conformance.json')
    zips = Path(os.environ.get('NU8_ZIPS',ROOT/'artifacts/modern-conformance/zips')).resolve()
    pin = decision['zips']
    rows = []
    listing = invoke(['git','ls-tree','-r','-z',pin['revision']],cwd=zips)[0]
    for entry in listing.split(b'\0')[:-1]:
        meta,name = entry.decode().split('\t',1)
        mode,kind,oid = meta.split()
        p = zips/name
        require(kind == 'blob' and not p.is_symlink() and p.is_file(),'missing ZIP input: '+name)
        data = p.read_bytes()
        require(object_id('blob',data)==oid,'modified ZIP input: '+name)
        included = not forbidden(data)
        if included:
            target = OUT/'zips'/name
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(data)
        rows.append(dict(path=name,mode=mode,oid=oid,sha256=hashlib.sha256(data).hexdigest(),included=included))
    require(tree_id(rows)==pin['tree'] and len(rows)==pin['fileCount'],'wrong conformance selection')
    save(OUT/'zips.json',dict(pin=pin,files=rows))
    zebra = Path(os.environ.get('NU8_ZEBRA',ROOT/'artifacts/modern-conformance/zebra')).resolve()
    pin = decision['zebra']
    rows = []
    selected = {'zebra-chain/src/'+p+'.rs' for p in ('block','value_balance','amount')} | {
        'zebra-state/src/service/non_finalized_state/chain.rs',
        'zebra-state/src/service/finalized_state/zebra_db/chain.rs'}
    listing = invoke(['git','ls-tree','-r','-z',pin['revision']],cwd=zebra)[0]
    for entry in listing.split(b'\0')[:-1]:
        meta,name = entry.decode().split('\t',1)
        mode,kind,oid = meta.split()
        require(kind == 'blob','unexpected Zebra submodule')
        if name in selected:
            data = (zebra/name).read_bytes()
            require(object_id('blob',data)==oid and not forbidden(data),'modified Zebra input: '+name)
            dest = OUT/'zebra'/name
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(data)
        rows.append(dict(path=name,mode=mode,oid=oid))
    require(tree_id(rows,upstream_links=True)==pin['tree'] and len(rows)==pin['fileCount'],'wrong Zebra selection')
    save(OUT/'zebra.json',dict(pin=pin,files=rows,included=sorted(selected),executed=False))
    save(OUT/'dependencies.json',dict(
        contained='First-party Git tree except explicit exclusions; ZIP inputs per zips.json; evidence per capsule.json.',
        external=['vendor/zebra per .gitmodules and requirements/vendor-zebra.json',
                  'registry dependencies per crates/shielded-native/Cargo.lock',
                  'toolchains per toolchains.lock.toml', 'omitted ZIP illustration per zips.json'],
        unavailable=['native binaries and Lean artifacts excluded: hashes only', 'acceptance controller build and ancestry require the separate acceptance campaign'],
        nonproduction='All fixture keys, proving randomness and synthetic inputs are public test-only material.',
        reuse='Private-body audit and mutations use the same elaborated closure identified by lean.json. No historical run establishes these economic cases.'))


def callers():
    import fees_qualification as fees
    import typed_coin_qualification as coins
    for key in ('fees','coins'):
        binary = ROOT/(fees.PROBE if key=='fees' else coins.review.PROBE)
        rows = fees.corpus.cases() if key=='fees' else coins.selection(ROOT)[2]
        requests = [r['request'] for r in rows] if key=='fees' else [q for _,q in rows]
        out,err = invoke([binary],b''.join(map(encoded,requests)),cwd=ROOT/'lean')
        observed = [json.loads(line,object_pairs_hook=unique) for line in out.splitlines()]
        if key == 'fees':
            expected = [r['expected'] for r in rows]
            fees.compare_rows(rows,observed)
        else:
            expected = [coins.reference.expected(q) for _,q in rows]
            coins.compare(rows,expected,observed)
        save(OUT/('caller-'+key+'.json'),dict(name=binary.name,excluded=True,sha256=digest(binary),
             architecture=platform.machine(),toolchain=invoke(['lean','--version'],cwd=ROOT/'lean')[0].decode().strip(),
             inputs=requests,expectations=expected,responses=observed,stderr=err.decode()))
        print(f'{len(rows)} {key} caller comparisons passed')


def audit():
    data, err = invoke(['lake','env','lean','Tests/NU8EconomicsDependencies.lean'],cwd=ROOT/'lean')
    require(not err and b'nu8-economics: checked ' in data and b'nu8-economics: audited ' in data,
            'missing private body audit')
    (OUT/'axioms.log').write_bytes(data)
    dependencies()
    callers()
    for name in ('production','factory','tests'):
        log = (BUILD/f'pinned-{name}.log').read_bytes().replace(str(ROOT).encode(),b'<checkout>')
        if name == 'tests':
            required = {
                b'test recovery::tests::encrypted_negative_controls_reach_consistency_checks ... ok',
                b'test tests::duplicate_fields_are_rejected_before_dispatch ... ok',
                b'test tests::refusal_categories_are_closed_and_bound_to_the_request ... ok',
            }
            require(required <= set(log.splitlines()) and b'test result: ok.' in log,
                    'missing SDK discriminators')
        (OUT/f'build-{name}.log').write_bytes(log)
    # Real bounded transport with a very short operational deadline, not a
    # behavioral kill. No fake verdict is sent back to an economic checker.
    with tempfile.TemporaryDirectory() as tmp:
        sleeper = Path(tmp)/'delayed'
        sleeper.write_text('#!/bin/sh\nexec sleep 2\n')
        sleeper.chmod(0o700)
        code = 'from nu8_recovery_exchange import exchange;import sys;sys.exit(exchange(sys.argv[1],0.05))'
        run = subprocess.run([sys.executable,'-c',code,sleeper],cwd=ROOT/'tools',capture_output=True,timeout=4)
        require(run.returncode == 12 and not run.stdout and not run.stderr,'timeout misclassified')
        save(OUT/'operational.json',dict(deadlineSeconds=0.05,exit=run.returncode,observation='timeout'))


def mutations():
    import nu8_economics_mutations
    report = nu8_economics_mutations.run(ROOT,OUT/'mutants')
    save(OUT/'mutations.json',report)
    require(report['baseline']=='reproduced' and len(report['results'])==5 and all(
        r['classification'] in ('targeted_proof_kill','behavioral_kill') for r in report['results']),
        'mutant survived, missed its target or failed operationally')


def seal():
    native_ids = load(OUT/'native.json')
    require(native_ids == identities(), 'changed binaries: perform a fresh execution')
    require(load(OUT/'execution-sources.json') == sources(), 'changed execution inputs: rerun campaign')
    require(load(OUT/'mutations.json') == load(OUT/'mutants/summary.json') and (OUT/'axioms.log').stat().st_size,
            'missing mutation or audit')
    head = invoke(['git','rev-parse','HEAD'])[0].decode().strip()
    save(OUT/'evidence.json',dict(schema='zpoon.nu8-economics.evidence.v1',sourceCommit=head,
        cases=load(OUT/'records.json'),nativeIdentities=native_ids,reproducibility='reproduce.txt'))
    (OUT/'reproduce.txt').write_text(
        'Use the exact sourceCommit checkout, submodules per the tree, Cargo.lock registry inputs and toolchains.lock.toml.\n'
        'Set NU8_ZIPS and NU8_ZEBRA to Git checkouts of the repositories and exact revisions in decisions/modern-conformance.json.\n'
        'At repo root, fresh artifacts: python3 tools/nu8_economics_qualification.py\n'
        'Joined: use the immutable original archive and the separately identified funded campaign as documented in docs/qualification.md.\n'
        'Reconsuming receipts does not rerun acceptance. The old supplied funded profile does not inherit prefix validity.\n'
        'Detached: python3 tools/nu8_economics_review.py --verify ARCHIVE.tar.xz then --challenge ARCHIVE.tar.xz.\n'
        'The capsule excludes all executables, generated Lean companions and vendor submodules. Rebuild before rerunning.\n'
        'Raw source and decoded results are in cases/. signed.json records production V7 verification and public test keys only.\n'
        'Standalone V6 checks recovery only. The new funded history has distinct V6 messages and real authorization. No SDK or ancestry proof by reconsumption.\n')


def run():
    build()
    observe()
    audit()
    mutations()
    seal()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    for stage in ('inventory','observe','audit','mutations','seal'):
        options.add_argument('--'+stage,action='store_true')
    args = parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    if args.inventory: inventory()
    elif args.observe: observe()
    elif args.audit: audit()
    elif args.mutations: mutations()
    elif args.seal: seal()
    else: run()
