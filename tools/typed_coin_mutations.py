"""Isolated typed-coin source mutations and independently checked observations.

Each experiment starts from the same built closure and compiles only its changed
modules and executable consumers. Evidence retains the exact source, requests,
commands, process output and complete responses; verification reconstructs all
of them without importing the qualification driver.
"""
from copy import deepcopy
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import typed_coin_cases as cases
import typed_coin_reference as reference
from v7_digest_json import encoded, equal, load, loads

C = 'Zcash/Experimental/NU8/Coins/'
PROBE = 'Zcash/Runtime/TypedCoinProbe.lean'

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
    ('source-only-policy', 'InventorySpec.lean', 'Consumption co h t r.frame.inputs mid r.spent → SpendPolicy co r →', 'Consumption co h t r.frame.inputs mid r.spent → (SpendPolicy co r ∨ r.frame.outputs ≠ []) →', None, None),
    ('coupled-policy', 'InventorySpec.lean', 'r.spent.any Coin.coinbase = true → r.frame.outputs = []', 'True', 'coinbase-spend-outputs', 'digest-coupled'),
    ('same-height-parent', 'InventorySpec.lean', 'c.created < cut.height ∧ c.creator = none', 'c.created ≤ cut.height ∧ c.creator = none', 'same-height-parent', 'digest-coupled'),
    ('trust-delta', 'EconomicsExec.lean', 'Fees.enforce (Fees.delta e 0 = r.flow.release - r.flow.deposit) "delta"', 'Fees.enforce True "delta"', 'delta-mismatch', 'digest-coupled'),
    ('omit-pq-output', 'EconomicsExec.lean', 'def modernFlows (r : Resolved)', 'def modernFlows (r : Resolved)', 'skipped-opreturn-before-pq', 'digest-coupled'),
    ('omit-opreturn-value', 'EconomicsExec.lean', 'def modernFlows (r : Resolved)', 'def modernFlows (r : Resolved)', 'skipped-opreturn-before-pq', 'digest-coupled'),
)


def inventory():
    return [
        {'fault':'guard-null', 'kind':'guard', 'witness':'null-input', 'preserved':'digest-coupled'},
        {'fault':'kind', 'kind':'kind', 'witness':'wrong-kind', 'preserved':'pq-parent-spend'},
        {'fault':'duplicate-spend', 'kind':'consumption', 'witness':'repeat-in-transaction', 'preserved':'healthy-continuation'},
        {'fault':'maturity', 'kind':'maturity', 'witness':'maturity-before', 'preserved':'maturity-at'},
        {'fault':'ordered-prefix', 'kind':'dependency', 'witness':'two-level-chain', 'preserved':'shielded-only'},
        {'fault':'physical-index', 'kind':'output-index', 'witness':'skipped-opreturn-before-pq', 'preserved':'digest-coupled'},
        {'fault':'parent-overwrite', 'kind':'no-overwrite', 'witness':'parent-overwrite-after-spend', 'preserved':'digest-coupled'},
        {'fault':'duplicate-txid', 'kind':'identity', 'witness':'duplicate-txid', 'preserved':'digest-coupled'},
        {'fault':'gross-flow', 'kind':'accounting', 'witness':'gross-small-net', 'preserved':'healthy-continuation'},
        {'fault':'direction', 'kind':'direction', 'witness':'direction-transparent', 'preserved':'shielded-only'},
        {'fault':'signing-vector', 'kind':'signing', 'witness':'digest-coupled', 'preserved':'healthy-continuation'},
        {'fault':'signing-consumer', 'kind':'consumer', 'witness':'digest-coupled', 'preserved':'legacy-coinbase-v5'},
        {'fault':'same-height-parent', 'kind':'provenance', 'witness':'same-height-parent', 'preserved':'digest-coupled'},
        {'fault':'trust-delta', 'kind':'accounting', 'witness':'delta-mismatch', 'preserved':'digest-coupled'},
        {'fault':'omit-pq-output', 'kind':'accounting', 'witness':'skipped-opreturn-before-pq', 'preserved':'digest-coupled'},
        {'fault':'omit-opreturn-value', 'kind':'accounting', 'witness':'skipped-opreturn-before-pq', 'preserved':'digest-coupled'},
    ]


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
        text = 'import Zcash.Experimental.NU8.Coins.InventorySpec\n' + text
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


def _after_consumed_collision(q):
    """Independent exact trace for reuse of a retained creator after its spend.

    The targeted witness has no other violations. Parse each original source,
    consume its exact points, and independently construct its creations, digest
    messages and economic rows. Only the retained-ID prohibition is omitted.
    """
    table = {reference._point(e['key']): deepcopy(e['coin']) for e in q['entries']}
    frames = []
    signs = []
    h = q['context']['height']
    for tx in q['transactions']:
        version, txid, cb, inputs, outputs, parsed = reference._frame(q, tx)
        spent = []
        for hash_, index, kind in inputs:
            coin = table.pop((hash_, index))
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
    """Construct the exact forbidden result from independent source semantics.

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


def _modules(spec):
    module = spec[1]
    if spec[0] == 'source-only-policy':
        return [C+'InventorySpec.lean', C+'InventoryExec.lean', C+'InventoryProofs.lean']
    if module == 'InventorySpec.lean':
        return [C+module, C+'InventoryExec.lean', C+'InventoryProofs.lean', C+'Exec.lean']
    if module == 'Signing.lean':
        return [C+module, C+'SigningExec.lean', C+'Exec.lean']
    if module == 'Exec.lean':
        return [C+module]
    return [C+module, C+'Exec.lean']


def _commands(spec):
    return {'compile': _modules(spec),
            'compile_argv': ['lean','-R','<overlay>','-o','<overlay>/<module>.olean','<overlay>/<module>.lean'],
            'probe_argv': None if spec[0] == 'source-only-policy' else ['lean','-R','<overlay>','--run','<overlay>/'+PROBE],
            'baseline_argv': None if spec[0] == 'source-only-policy' else ['<root>/lean/.lake/build/bin/typed_coin_probe'],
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
    _require(result['code'] == 0 and result['stderr'] == '', label + ': process failure')
    return [loads(line) for line in result['stdout'].splitlines()]


def _write(path, value):
    path.write_bytes(encoded(value))


def _validate_logs(spec, logs):
    modules = _modules(spec)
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


def _validate_execution(spec, requests, baseline, mutant, baseline_process, mutant_process):
    name = spec[0]
    expected = [reference.expected(q) for q in requests]
    _require(equal(baseline, expected), name + ': baseline differs from independent reference')
    for process in (baseline_process, mutant_process):
        _require(set(process) == {'code', 'stdout', 'stderr'} and type(process['code']) is int
                 and isinstance(process['stdout'], str), name + ': malformed execution record')
    _require('rows' in expected[1], name + ': preserved request must succeed')
    _require(equal(_decode(baseline_process, name+' baseline'), baseline), name + ': baseline process mismatch')
    _require(equal(_decode(mutant_process, name+' mutant'), mutant), name + ': mutant process mismatch')
    forbidden = _expected_mutant(name, requests[0], expected[0])
    _require(not equal(forbidden, expected[0]), name + ': witness does not separate')
    _require(equal(mutant, [forbidden, expected[1]]), name + ': incorrect semantic distinction or positive')


def run(root, output):
    root, output = Path(root).resolve(), Path(output)
    output.mkdir(parents=True, exist_ok=False)
    rows = _rows()
    with tempfile.TemporaryDirectory(prefix='typed-coin-mutants-') as tmp:
        for spec in _EXPERIMENTS:
            name, module, old, new, _, _ = spec
            dst = output / name
            dst.mkdir()
            source = _source(root, module, old, new, name)
            (dst / module).write_text(source)
            _write(dst / 'commands.json', _commands(spec))
            overlay = Path(tmp) / name
            def link_or_copy(src, target):
                try: os.link(src, target)
                except OSError: shutil.copy2(src, target)
            shutil.copytree(root / 'lean/.lake/build/lib/lean', overlay, copy_function=link_or_copy)
            env = os.environ.copy()
            env['LEAN_PATH'] = str(overlay) + os.pathsep + str(root / 'lean/.lake/build/lib/lean')
            env['LEAN_NUM_THREADS'] = '3'
            logs = []
            for relative in _modules(spec):
                path = overlay / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                content = source.encode() if relative == C+module else (root / 'lean' / relative).read_bytes()
                # Lean may emit auxiliary files beside the requested olean.
                # Remove every sibling product before invoking it, so no hard
                # link can write through into the real build cache.
                for sibling in path.parent.glob(path.stem + '.*'):
                    if sibling.is_file() or sibling.is_symlink():
                        sibling.unlink()
                path.write_bytes(content)
                target = path.with_suffix('.olean')
                p = _process(['lean','-R',str(overlay),'-o',str(target),str(path)], root / 'lean', env)
                logs.append({'module':relative, **_normalize(p, root, overlay)})
                if p['code'] != 0:
                    break
            _write(dst / 'compile-results.json', logs)
            _validate_logs(spec, logs)
            if name == 'source-only-policy':
                shutil.rmtree(overlay)
                continue
            requests = _requests(spec, rows)
            baseproc = _process([str(root / 'lean/.lake/build/bin/typed_coin_probe')], root / 'lean', os.environ.copy(), _payload(requests))
            probe = overlay / PROBE
            probe.parent.mkdir(parents=True, exist_ok=True)
            for sibling in probe.parent.glob(probe.stem + '.*'):
                if sibling.is_file() or sibling.is_symlink():
                    sibling.unlink()
            probe.write_bytes((root / 'lean' / PROBE).read_bytes())
            mutproc = _process(['lean','-R',str(overlay),'--run',str(probe)], root / 'lean', env, _payload(requests))
            baseline = _decode(baseproc, name+' baseline')
            mutant = _decode(mutproc, name+' mutant')
            baseproc = _normalize(baseproc, root, overlay)
            mutproc = _normalize(mutproc, root, overlay)
            for filename, value in (('requests.json', requests), ('baseline.json', baseline),
                                    ('results.json', mutant), ('baseline-process.json', baseproc),
                                    ('mutant-process.json', mutproc)):
                _write(dst / filename, value)
            _validate_execution(spec, requests, baseline, mutant, baseproc, mutproc)
            shutil.rmtree(overlay)
    return verify(root, output)


def verify(root, output):
    root, output = Path(root).resolve(), Path(output)
    _require(output.is_dir() and {p.name for p in output.iterdir()} == {s[0] for s in _EXPERIMENTS},
             'mutation inventory missing or substituted')
    rows = _rows()
    result = []
    for spec in _EXPERIMENTS:
        name, module, old, new, _, _ = spec
        dst = output / name
        expected_files = {module, 'commands.json', 'compile-results.json'}
        if name != 'source-only-policy':
            expected_files |= {'requests.json','baseline.json','results.json','baseline-process.json','mutant-process.json'}
        _require(dst.is_dir() and {p.name for p in dst.iterdir()} == expected_files, name + ': evidence inventory')
        _require((dst / module).read_text() == _source(root, module, old, new, name), name + ': retained source differs')
        _require(equal(load(dst / 'commands.json'), _commands(spec)), name + ': command identity')
        _validate_logs(spec, load(dst / 'compile-results.json'))
        if name != 'source-only-policy':
            requests = load(dst / 'requests.json')
            _require(equal(requests, _requests(spec, rows)), name + ': request substitution')
            _validate_execution(spec, requests, load(dst / 'baseline.json'), load(dst / 'results.json'),
                                load(dst / 'baseline-process.json'), load(dst / 'mutant-process.json'))
        outcome = {'source-only-policy': 'expected-refinement-failure',
                   'coupled-policy': 'passing-refinement-reference-kill'}.get(name, 'behavioral-kill')
        result.append({'id':name, 'family':'typed-mutation', 'outcome':outcome})
    return result
