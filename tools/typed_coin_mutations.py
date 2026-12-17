"""Isolated typed-coin source mutations and independently checked observations.

Each experiment starts from the same built closure and compiles only its changed
modules and executable consumers. Evidence retains the exact source, requests,
commands, process output and complete responses; verification reconstructs all
of them without importing the qualification driver.
"""
from copy import deepcopy
from pathlib import Path
import shutil
import subprocess
import tempfile

import typed_coin_cases as cases
import typed_coin_reference as reference
from v7_digest_json import encoded, equal, load, loads
from lean_header import read_header
from mutation_module_closure import Closure

C = 'Zcash/Experimental/NU8/Coins/'
PROBE = 'Zcash/Runtime/TypedCoinProbe.lean'
PROOF = C + 'InventoryProofs.lean'
ROOTS = [Closure.name(PROBE), Closure.name(PROOF)]

# IDs, source, exact replacement, separating request, preserved positive.
_EXPERIMENTS = (
    ('guard-null', 'InventoryExec.lean', 'Fees.enforce (i.point.isNull = false) "null"', 'pure ()', 'null-input', 'digest-coupled'),
    ('kind', 'InventoryExec.lean', 'Fees.enforce (Matched i c) "kind"', 'pure ()', 'wrong-kind', 'pq-parent-spend'),
    ('duplicate-spend', 'InventoryExec.lean', 'consume co h (t.erase i.point) rest', 'consume co h t rest', 'repeat-in-transaction', 'healthy-continuation'),
    ('maturity', 'InventoryExec.lean', 'Fees.enforce (c.coinbase = false ∨ c.created + co.subsidy.coinbaseMaturity ≤ h) "immature"', 'pure ()', 'maturity-before', 'maturity-at'),
    ('ordered-prefix', 'InventoryExec.lean', 'let next ← install h f 0 f.outputs mid', 'let next := mid', 'two-level-chain', 'shielded-only'),
    ('physical-index', 'InventoryExec.lean', 'else install h f (i+1) os t', 'else install h f i os t', 'skipped-opreturn-before-pq', 'digest-coupled'),
    ('parent-overwrite', 'InventoryExec.lean', 'Fees.enforce (f.txid ∉ parent) "overwrite"', 'pure ()', 'parent-overwrite-after-spend', 'digest-coupled'),
    ('duplicate-txid', 'InventoryExec.lean', 'Fees.enforce (f.txid ∉ seen) "duplicate"', 'pure ()', 'duplicate-txid', 'digest-coupled'),
    ('gross-flow', 'EconomicsExec.lean', 'transparent := r.flow', 'transparent := Flow.ofBalance (r.flow.release - r.flow.deposit)', 'gross-small-net', 'healthy-continuation'),
    ('direction', 'EconomicsExec.lean', 'Fees.enforce (Direction v ∧ Fees.BundleDirection7', 'Fees.enforce (Fees.Direction7 v.shielded ∧ Fees.BundleDirection7', 'digest-coupled', 'shielded-only'),
    ('signing-vector', 'Signing.lean', '| .legacy o => some ⟨c.point, o⟩', '| .legacy o => some ⟨c.point, { o with scriptPubKey := ByteArray.empty }⟩', 'digest-coupled', 'healthy-continuation'),
    ('signing-consumer', 'Exec.lean', 'let signatures ← rows.mapM (sign q.parameters)', 'let signatures := rows.map fun _ => none', 'digest-coupled', 'legacy-coinbase-v5'),
    ('source-only-policy', 'InventorySpec.lean', 'Consumption co h t r.frame.inputs mid r.spent → SpendPolicy co r →', 'Consumption co h t r.frame.inputs mid r.spent → (SpendPolicy co r ∨ r.frame.outputs ≠ []) →', 'coinbase-spend-outputs', 'digest-coupled'),
    ('coupled-policy', 'InventorySpec.lean', 'r.spent.any Coin.coinbase = true → r.frame.outputs = []', 'True', 'coinbase-spend-outputs', 'digest-coupled'),
    ('coupled-raw-version', 'InventorySpec.lean',
     '(c.version = 7 → cut.activation.any (· ≤ c.created) = true ∨\n    (c.payload.kind = .legacy ∧ activeAt co.activations.overwinter c.created = false))',
     '(c.version = 7 → cut.activation.any (· ≤ c.created) = true)',
     'sprout-raw-7-spent-v7', 'sprout-raw-2-spent-v7'),
    ('same-height-parent', 'InventorySpec.lean', 'c.created < cut.height ∧ c.creator = none', 'c.created ≤ cut.height ∧ c.creator = none', 'same-height-parent', 'digest-coupled'),
    ('trust-delta', 'EconomicsExec.lean', 'Fees.enforce (Fees.delta e 0 = r.flow.release - r.flow.deposit) "delta"', 'Fees.enforce True "delta"', 'delta-mismatch', 'digest-coupled'),
    ('omit-pq-output', 'EconomicsExec.lean', 'def modernFlows (r : Resolved)', 'def modernFlows (r : Resolved)', 'skipped-opreturn-before-pq', 'digest-coupled'),
    ('omit-opreturn-value', 'EconomicsExec.lean', 'def modernFlows (r : Resolved)', 'def modernFlows (r : Resolved)', 'skipped-opreturn-before-pq', 'digest-coupled'),
)


# Outcome describes what was actually observed, not a generic semantic kill.
_KINDS = {
    'guard-null':'diagnostic-stage-separation',
    'kind':'diagnostic-stage-separation',
    'duplicate-spend':'diagnostic-and-forbidden-acceptance',
    'duplicate-txid':'diagnostic-and-forbidden-acceptance',
    'maturity':'forbidden-acceptance',
    'ordered-prefix':'valid-success-loss',
    'physical-index':'valid-success-loss',
    'parent-overwrite':'forbidden-acceptance',
    'gross-flow':'successful-observation-change',
    'direction':'valid-success-loss',
    'signing-vector':'successful-observation-change',
    'signing-consumer':'successful-observation-change',
    'source-only-policy':'expected-proof-failure',
    'coupled-policy':'forbidden-acceptance',
    'coupled-raw-version':'coupled-reference-regression',
    'same-height-parent':'forbidden-acceptance',
    'trust-delta':'forbidden-acceptance',
    'omit-pq-output':'valid-success-loss',
    'omit-opreturn-value':'valid-success-loss',
}


def inventory():
    return [{'fault':s[0], 'kind':_KINDS[s[0]],
             'witness':('direction-transparent' if s[0] == 'direction' else s[4]),
             'preserved':s[5]} for s in _EXPERIMENTS]


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _rows():
    selected = cases.cases()
    rows = {q['id']: q for _, q in selected}
    _require(len(rows) == len(selected), 'duplicate request IDs')
    return rows


def _source(root, module, old, new, name):
    text = (root / 'lean' / C / module).read_text()
    _require(text.count(old) == 1, 'non-unique mutation anchor: ' + module + ': ' + old)
    text = text.replace(old, new, 1)
    if name in ('omit-pq-output', 'omit-opreturn-value'):
        header = read_header(text)
        _require(header.is_module, 'module header required')
        if name == 'omit-opreturn-value':
            # mutantFlow is exposed, so its eligibility predicate must be public too.
            text = text[:header.end] + '\npublic import Zcash.Experimental.NU8.Coins.InventorySpec\n' + text[header.end:]
        predicate = ('| .pq _ => 0\n    | .legacy o => o.value' if name == 'omit-pq-output'
                     else '| .pq o => o.value\n    | .legacy o => if Eligible (.legacy o) then o.value else 0')
        helper = ('def mutantFlow (r : Resolved) : Flow :=\n'
                  '  ⟨r.flow.release, (r.frame.outputs.map fun o => match o with\n    '
                  + predicate + ').sum⟩\n\n')
        anchor = 'def modernFlows (r : Resolved)'
        text = text.replace(anchor, helper + anchor, 1)
        for before, after in (('transparent := r.flow', 'transparent := mutantFlow r'),
                              ('r.flow.release - r.flow.deposit', '(mutantFlow r).release - (mutantFlow r).deposit')):
            _require(text.count(before) == 1, name + ': non-unique accounting anchor')
            text = text.replace(before, after, 1)
    return text


def _requests(spec, rows):
    if spec[0] == 'coupled-raw-version':
        return [rows[spec[4]], rows[spec[5]], rows['sprout-raw-7-retained']]
    if spec[0] == 'duplicate-spend':
        q = deepcopy(rows['repeat-in-transaction'])
        extra = deepcopy(rows['digest-coupled'])
        extra['id'] = 'repeat-zero-balanced'
        coin = extra['entries'][0]['coin']
        coin['value'] = '0'
        extra['transactions'][1]['source'] = cases._tx(
            ins=[cases._input(coin), cases._input(coin)],
            outs=[cases.tr.legacy(0, b'\x51')])
        return [q, deepcopy(rows[spec[5]]), extra]
    if spec[0] == 'duplicate-txid':
        q = deepcopy(rows['duplicate-txid'])
        extra = deepcopy(rows['healthy-continuation'])
        extra['id'] = 'duplicate-shielded-zero'
        effect, auth = cases.fees_cases.shielded.orchard(1, seed=70, flags=3)
        source = cases.fees_cases.shielded.envelope(pairs=[(4,0,effect,auth)], deltas=[])
        cases._add(extra, cases._source(source))
        cases._add(extra, cases._source(source))
        return [q, deepcopy(rows[spec[5]]), extra]
    if spec[0] == 'direction':
        # The old-format coinbase passes without exercising Direction7.  The
        # following V7 row is a transparent-only transfer, so rejection reaches
        # the ordinary transaction rather than an unrelated coinbase check.
        q = deepcopy(rows['legacy-coinbase-v5'])
        ordinary = rows['digest-coupled']
        q['id'] = 'direction-transparent'
        q['entries'] = deepcopy(ordinary['entries'])
        q['transactions'].append(deepcopy(ordinary['transactions'][1]))
        return [q, deepcopy(rows[spec[5]])]
    return [deepcopy(rows[spec[4]]), deepcopy(rows[spec[5]])]


def _after_consumed_collision(q, *, erase=True):
    """Trace the separating request with its targeted guard omitted.

    Parse original sources and independently reconstruct creations, signing and
    economics. With erase=False the mutant repeatedly resolves the same live
    point and leaves it in the table; otherwise only the identity guard is
    omitted. The resulting trace must still pass the independent economics.
    """
    table = {reference._point(e['key']): deepcopy(e['coin']) for e in q['entries']}
    frames = []
    signs = []
    h = q['context']['height']
    for tx in q['transactions']:
        version, txid, cb, inputs, outputs, parsed = reference._frame(q, tx)
        spent = []
        for hash_, index, kind in inputs:
            coin = table.pop((hash_, index)) if erase else deepcopy(table[(hash_, index)])
            _require(coin['kind'] == kind and not coin['coinbase'], 'collision witness changed')
            spent.append(coin)
        created = []
        for i, out in enumerate(outputs):
            coin = {'hash':txid, 'index':str(i), **out, 'created':h,
                    'coinbase':cb, 'version':str(version), 'creator':tx['ordinal']}
            if reference._eligible(coin):
                table[reference._point(coin)] = coin
                created.append(coin)
        frame = (tx,version,txid,cb,inputs,outputs,parsed,spent,created)
        frames.append(frame)
        signs.append(None if version != 7 else reference.digest.expected(
            reference._digest_request(q, tx, 'all', spent)))
    economic = reference._economics(q, frames)
    rows = economic.pop('rows')
    for row, frame, sign in zip(rows, frames, signs):
        _,_,txid,_,_,_,_,spent,created = frame
        row.update(txid=txid, spent=spent, created=created, signing=sign)
    parent = {'context':deepcopy(q['context']), 'balances':deepcopy(q['balances']),
              'reserve':q['reserve'], 'entries':deepcopy(q['entries'])}
    return {'id':q['id'], 'parent':parent, 'scope':'conditional-coins',
            'inventory':sorted(table.values(), key=lambda c:(
                int.from_bytes(bytes.fromhex(c['hash']), 'little'), int(c['index']))),
            'rows':rows, **economic}


def _expected_mutant(name, q, baseline):
    """Predict the complete observation, including diagnostic-only changes.

    Modified-request controls alter only a parent property irrelevant to the
    desired check, then restore its original evidence. They never use a mutant
    response to define the expected result.
    """
    r = deepcopy(baseline)
    if name in {'guard-null', 'kind', 'duplicate-spend', 'ordered-prefix', 'physical-index', 'duplicate-txid', 'direction', 'omit-pq-output', 'omit-opreturn-value'}:
        r['error'] = {'guard-null':'missing', 'kind':'coins', 'duplicate-spend':'delta',
                      'ordered-prefix':'missing', 'physical-index':'missing',
                      'duplicate-txid':'missing', 'direction':'direction',
                      'omit-pq-output':'delta', 'omit-opreturn-value':'delta'}[name]
        if 'error' not in baseline:
            r = {'id':q['id'], 'parent':deepcopy(baseline['parent']), 'error':r['error']}
        return r
    if name == 'parent-overwrite':
        return _after_consumed_collision(q)
    if name == 'coupled-raw-version':
        return {'id':q['id'], 'parent':deepcopy(baseline['parent']), 'error':'parent'}
    if name == 'trust-delta':
        alt = deepcopy(q)
        alt['entries'][0]['coin']['value'] = '19'
        observed = reference.expected(alt)
        _require('rows' in observed, name + ': alternate reference rejected')
        observed['parent']['entries'] = deepcopy(q['entries'])
        row = observed['rows'][1]
        row['spent'][0] = deepcopy(q['entries'][0]['coin'])
        row['flows'][0][0] = '20'
        row['grossIn'] = str(int(row['grossIn']) + 1)
        row['signing'] = reference.digest.expected(
            reference._digest_request(q, q['transactions'][1], 'all', row['spent']))
        row['after'][0] = str(int(row['after'][0]) - 1)
        observed['balances'][0] = str(int(observed['balances'][0]) - 1)
        observed['physicalDelta'] = str(int(observed['physicalDelta']) - 1)
        observed['issuedDelta'] = str(int(observed['issuedDelta']) - 1)
        return observed
    if name == 'signing-consumer':
        for row in r['rows']:
            row['signing'] = None
        return r
    if name == 'gross-flow':
        for row in r['rows']:
            if row['version'] == '7':
                a, b = map(int, row['flows'][0])
                row['flows'][0] = [str(max(a-b, 0)), str(max(b-a, 0))]
                row['grossIn'] = str(int(row['grossIn']) - a + max(a-b, 0))
                row['grossOut'] = str(int(row['grossOut']) - b + max(b-a, 0))
        return r
    alt = deepcopy(q)
    if name == 'signing-vector':
        alt['entries'][0]['coin']['script'] = ''
        observed = reference.expected(alt)
        _require('rows' in observed, name + ': alternate reference rejected')
        for row, other in zip(r['rows'], observed['rows']):
            row['signing'] = other['signing']
        return r
    if name == 'maturity':
        alt['entries'][0]['coin']['created'] = '400'
    elif name == 'same-height-parent':
        alt['entries'][0]['coin']['created'] = '499'
    elif name == 'coupled-policy':
        alt['entries'][0]['coin']['coinbase'] = False
    else:
        raise ValueError('unknown mutation ' + name)
    observed = reference.expected(alt)
    _require('rows' in observed, name + ': alternate reference rejected')
    observed['parent']['entries'] = deepcopy(q['entries'])
    if name in ('maturity', 'coupled-policy', 'same-height-parent'):
        observed['rows'][1]['spent'][0] = deepcopy(q['entries'][0]['coin'])
    return observed


def _roots(spec):
    if spec[0] == 'source-only-policy':
        return [Closure.name(PROOF)]
    return ROOTS if spec[1] == 'InventorySpec.lean' else [Closure.name(PROBE)]


def _modules(spec, closure):
    return [Closure.relative(m) for m in closure.affected(
        [Closure.name(C + spec[1])], _roots(spec)) if m != Closure.name(PROBE)]


def _commands(spec, closure):
    return {'compile': _modules(spec, closure),
            'compile_argv': ['<selected-lean>','-R','<overlay>','-o','<overlay>/<module>.olean','<overlay>/<module>.lean'],
            'probe_argv': None if spec[0] == 'source-only-policy' else ['<selected-lean>','-R','<overlay>','--run','<overlay>/'+PROBE],
            'baseline_argv': ['<root>/lean/.lake/build/bin/typed_coin_probe'],
            'fresh_baseline_argv': ['<selected-lean>','-R','<pristine>','--run','<pristine>/'+PROBE],
            'lean_cwd': 'lean', 'baseline_cwd': 'lean', 'stdin': 'requests.json as JSONL',
            'reference': 'tools/typed_coin_reference.py', 'generator': 'tools/typed_coin_cases.py'}


def _process(argv, cwd, env, payload=None):
    p = subprocess.run(argv, cwd=cwd, env=env, input=payload, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE, timeout=180)
    return {'code':p.returncode, 'stdout':p.stdout.decode(), 'stderr':p.stderr.decode()}


def _normalize(result, root, overlay):
    return {k:(v.replace(str(overlay), '<overlay>').replace(str(root), '<root>') if isinstance(v,str) else v)
            for k,v in result.items()}


def _payload(requests):
    return b''.join(encoded(q) for q in requests)


def _decode(result, label):
    _require(set(result) == {'code', 'stdout', 'stderr'} and type(result['code']) is int
             and isinstance(result['stdout'], str), label + ': malformed execution record')
    _require(result['code'] == 0 and result['stderr'] == '', label + ': process failure')
    return [loads(line) for line in result['stdout'].splitlines()]


def _write(path, value):
    path.write_bytes(encoded(value))


def _validate_logs(spec, logs, closure):
    modules = _modules(spec, closure)
    _require(isinstance(logs, list) and len(logs) == len(modules), spec[0] + ': missing compile records')
    for i, (row, module) in enumerate(zip(logs, modules)):
        _require(set(row) == {'module','code','stdout','stderr'} and row['module'] == module and
                 type(row['code']) is int and isinstance(row['stdout'],str) and isinstance(row['stderr'],str),
                 spec[0] + ': malformed compile record')
        text = row['stdout'] + row['stderr']
        expected_failure = spec[0] == 'source-only-policy' and i == len(modules)-1
        if expected_failure:
            _require(row['code'] == 1 and 'error:' in text and 'InventoryProofs.lean:' in text and
                     'SpendPolicy' in text and ('∨' in text or 'Or ' in text) and
                     ('type mismatch' in text.lower() or 'unsolved goals' in text.lower()),
                     spec[0] + ': unrelated proof failure')
        else:
            _require(row['code'] == 0 and 'error:' not in text, spec[0] + ': compilation failed')


def _validate_execution(spec, requests, baseline, baseline_process, mutant=None, mutant_process=None):
    name = spec[0]
    expected = [reference.expected(q) for q in requests]
    _require(equal(baseline, expected), name + ': baseline differs from independent reference')
    _require('rows' in expected[1], name + ': preserved request must succeed')
    _require(equal(_decode(baseline_process, name+' baseline'), baseline), name + ': baseline process mismatch')
    if name == 'source-only-policy':
        _require(expected[0].get('error') == 'coinbaseSpend' and mutant is None and mutant_process is None,
                 name + ': wrong baseline or execution claimed after proof failure')
        return
    _require(equal(_decode(mutant_process, name+' mutant'), mutant), name + ': mutant process mismatch')
    forbidden = _expected_mutant(name, requests[0], expected[0])
    _require(not equal(forbidden, expected[0]), name + ': witness does not separate')
    diagnostics = {'guard-null':('null','missing'), 'kind':('kind','coins'),
                   'duplicate-spend':('missing','delta'), 'duplicate-txid':('duplicate','missing')}
    if name in diagnostics:
        before, after = diagnostics[name]
        _require(expected[0].get('error') == before and forbidden.get('error') == after and
                 equal(expected[0]['parent'], forbidden['parent']),
                 name + ': diagnostic or rejected-state distinction changed')
    kind = _KINDS[name]
    if kind == 'forbidden-acceptance':
        _require('error' in expected[0] and 'rows' in forbidden, name + ': expected forbidden acceptance')
    elif kind == 'valid-success-loss':
        _require('rows' in expected[0] and 'error' in forbidden, name + ': expected lost success')
    elif kind == 'successful-observation-change':
        _require('rows' in expected[0] and 'rows' in forbidden, name + ': expected changed success')
    wanted = [forbidden, expected[1]]
    if name in ('duplicate-spend', 'duplicate-txid'):
        _require(expected[2].get('error') == ('missing' if name == 'duplicate-spend' else 'duplicate'),
                 name + ': separating request does not reach guard')
        wanted.append(_after_consumed_collision(requests[2], erase=name != 'duplicate-spend'))
        _require('rows' in wanted[2], name + ': separating mutant must succeed')
    elif name == 'coupled-raw-version':
        _require('rows' in expected[0] and 'rows' in expected[2],
                 name + ': raw-7 spent and retained controls must succeed')
        wanted.append(_expected_mutant(name, requests[2], expected[2]))
    _require(equal(mutant, wanted), name + ': incorrect semantic distinction or positive')


def run(root, output):
    root, output = Path(root).resolve(), Path(output)
    output.mkdir(parents=True, exist_ok=False)
    rows = _rows()
    with tempfile.TemporaryDirectory(prefix='typed-coin-mutants-') as tmp:
        closure = Closure(root, ROOTS, Path(tmp) / 'pristine')
        closure.retain(closure.directory, output / 'module-artifacts', closure.order, closure.inventory)
        for spec in _EXPERIMENTS:
            name, module, old, new, _, _ = spec
            dst = output / name
            dst.mkdir()
            source = _source(root, module, old, new, name)
            (dst / module).write_text(source)
            _write(dst / 'commands.json', _commands(spec, closure))
            overlay = Path(tmp) / name
            affected = closure.affected([Closure.name(C + module)], _roots(spec))
            env, expected = closure.overlay(overlay, affected)
            env['LEAN_NUM_THREADS'] = '3'
            (overlay / C / module).write_text(source)
            source_changes = {Closure.name(C + module): source}
            logs = []
            for relative in _modules(spec, closure):
                closure.check(overlay, expected, source_changes)
                path = overlay / relative
                target = path.with_suffix('.olean')
                p = _process([str(closure.lean),'-R',str(overlay),'-o',str(target),str(path)], root / 'lean', env)
                logs.append({'module':relative, **_normalize(p, root, overlay)})
                if p['code'] != 0:
                    closure.discard(overlay, Closure.name(relative))
                    closure.check(overlay, expected, source_changes)
                    break
                closure.produced(overlay, expected, Closure.name(relative))
            if logs[-1]['code'] == 0:
                closure.check(overlay, expected, source_changes)
            _write(dst / 'compile-results.json', logs)
            _validate_logs(spec, logs, closure)
            closure.retain(overlay, dst / 'module-artifacts',
                           [Closure.name(row['module']) for row in logs if row['code'] == 0], expected)
            requests = _requests(spec, rows)
            payload = _payload(requests)
            baseproc = _process([str(root / 'lean/.lake/build/bin/typed_coin_probe')], root / 'lean', closure.env, payload)
            baseline = _decode(baseproc, name+' baseline')
            closure.check(closure.directory, closure.inventory)
            freshproc = _process([str(closure.lean), '-R', str(closure.directory), '--run',
                                  str(closure.directory / PROBE)], root / 'lean', closure.env, payload)
            _require(equal(_decode(freshproc, name+' fresh baseline'), baseline),
                     name + ': built baseline differs from fresh module closure')
            closure.check(closure.directory, closure.inventory)
            _write(dst / 'requests.json', requests)
            _write(dst / 'baseline.json', baseline)
            _write(dst / 'baseline-process.json', baseproc)
            _write(dst / 'fresh-baseline-process.json', freshproc)
            if name == 'source-only-policy':
                _validate_execution(spec, requests, baseline, baseproc)
                shutil.rmtree(overlay)
                continue
            probe = overlay / PROBE
            probe.parent.mkdir(parents=True, exist_ok=True)
            for sibling in probe.parent.glob(probe.stem + '.*'):
                if sibling.is_file() or sibling.is_symlink():
                    sibling.unlink()
            probe.write_bytes((root / 'lean' / PROBE).read_bytes())
            closure.check(overlay, expected, source_changes)
            mutproc = _process([str(closure.lean),'-R',str(overlay),'--run',str(probe)], root / 'lean', env, payload)
            closure.check(overlay, expected, source_changes)
            mutant = _decode(mutproc, name+' mutant')
            _write(dst / 'results.json', mutant)
            _write(dst / 'mutant-process.json', mutproc)
            _validate_execution(spec, requests, baseline, baseproc, mutant, mutproc)
            shutil.rmtree(overlay)
    return verify(root, output)


def verify(root, output, compiler=None, sysroot=None):
    root, output = Path(root).resolve(), Path(output)
    _require(output.is_dir() and {p.name for p in output.iterdir()} == {s[0] for s in _EXPERIMENTS} | {'module-artifacts'},
             'mutation inventory missing or substituted')
    rows = _rows()
    closure = Closure(root, ROOTS, None)
    compiler, sysroot = closure.verify_retained(output / 'module-artifacts', closure.order,
                                                compiler=compiler, sysroot=sysroot)
    result = []
    for spec in _EXPERIMENTS:
        name, module, old, new, _, _ = spec
        dst = output / name
        expected_files = {module, 'commands.json', 'compile-results.json', 'requests.json',
                          'baseline.json', 'baseline-process.json', 'fresh-baseline-process.json', 'module-artifacts'}
        if name != 'source-only-policy':
            expected_files |= {'results.json', 'mutant-process.json'}
        _require(dst.is_dir() and {p.name for p in dst.iterdir()} == expected_files, name + ': evidence inventory')
        _require((dst / module).read_text() == _source(root, module, old, new, name), name + ': retained source differs')
        _require(equal(load(dst / 'commands.json'), _commands(spec, closure)), name + ': command identity')
        _validate_logs(spec, load(dst / 'compile-results.json'), closure)
        modules = _modules(spec, closure)
        retained = modules[:-1] if name == 'source-only-policy' else modules
        closure.verify_retained(dst / 'module-artifacts', [Closure.name(p) for p in retained],
                                {Closure.name(C + module): _source(root, module, old, new, name)}, compiler, sysroot)
        requests = load(dst / 'requests.json')
        _require(equal(requests, _requests(spec, rows)), name + ': request substitution')
        _require(equal(_decode(load(dst / 'fresh-baseline-process.json'), name + ' fresh baseline'),
                       load(dst / 'baseline.json')), name + ': fresh baseline process mismatch')
        execution = () if name == 'source-only-policy' else (load(dst / 'results.json'), load(dst / 'mutant-process.json'))
        _validate_execution(spec, requests, load(dst / 'baseline.json'), load(dst / 'baseline-process.json'), *execution)
        record = {'id':name, 'family':'typed-mutation', 'outcome':_KINDS[name],
                  'route':('compiled-baseline-overlay-proof-failure' if name == 'source-only-policy'
                           else 'compiled-baseline-overlay-lean-run-mutant')}
        if name in ('guard-null', 'kind', 'duplicate-spend', 'duplicate-txid'):
            record['diagnostic'] = {
                'guard-null':['null','missing'], 'kind':['kind','coins'],
                'duplicate-spend':['missing','delta'], 'duplicate-txid':['duplicate','missing'],
            }[name]
            record['rejected_state'] = 'parent-preserved'
        if len(requests) > 2:
            record['separating_witness'] = requests[2]['id']
        result.append(record)
    return result
