#!/usr/bin/env python3
"""Read retained NU8 joined receipts without executing capsule code or native tools.

The committed inventory pins the original observations, not their truth. Source
hashes and cross-receipt associations do not recheck Lean or authorization.
"""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
INVENTORY = HERE / 'nu8_economics_joined_inventory.json'
PREFIX = 'evidence/joined/'
COORDINATES = ('transparent', 'sprout', 'sapling', 'orchard', 'ironwood', 'deferred')


def require(ok, message):
    if not ok:
        raise ValueError('joined: ' + message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def loads(data):
    def unique(pairs):
        d = {}
        for k, v in pairs:
            require(k not in d, 'duplicate JSON key: ' + k)
            d[k] = v
        return d
    return json.loads(data, object_pairs_hook=unique)


def wire(s):
    return bytes.fromhex(s)[::-1].hex()


def ledger(observed):
    state = observed['historical']['snapshot'][0]['state']
    require(observed['decision'] == 'decision:nu8-conformance-2026-12-21' and
            observed['nu8Activation'] == 600 and observed['stop'] == 640 and
            observed['historical']['nsmRaw'] == state['nsmValueBalance'], 'foreign deployment or reserve')
    return state, [state[k + 'ValueBalance'] for k in COORDINATES] + [observed['fdldf']], state['nsmValueBalance']


def entry(x):
    p = x['payload']
    require(x['creator'] is None, 'in-block creator in parent inventory')
    coin = dict(hash=wire(x['hash']), index=str(x['index']), kind=p['kind'], value=str(p['value']),
                created=str(x['created']), coinbase=x['coinbase'], version=str(x['version']), creator=None)
    if p['kind'] == 'legacy':
        coin['script'] = p['scriptPubKey']
    else:
        require(p['kind'] == 'pq', 'unknown parent inventory kind')
        coin.update(format=str(p['format']), scheme=str(p['scheme']), commitment=wire(p['commitment']))
    return {'coin': coin, 'key': {'hash': coin['hash'], 'index': coin['index']}}


# Exclusive transaction ends from independent framing of the immutable reviewed
# buffers. These are obligations on this corpus, not a general block decoder.
FRAMES = {
    'h600': [(6,1569)], 'h600-competing': [(6,1569)],
    'h601': [(6,1569),(7,1824),(5,1900),(7,11175)],
    'h602': [(7,10731),(7,18709)], 'h603': [(6,1569),(5,13096)],
    'funded-h600': [(7,1580)],
}
BRANCH = 0x42e13092
PROFILES = {'expired':'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e',
            'funded':'e2f9817806dd36f96be3f99a92aa5f1f93095b1febe6c8124a92af78d3453421',
            'history':'f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7'}


def framing(name, block, spans):
    require(block[140:143] == b'\xfd\x40\x05' and block[1487] == len(spans) and
            len(block) == spans[-1][1], name + ': incomplete original block')
    start = 1488
    for version, end in spans:
        header = block[start:start+12]
        require(end >= start+12 and int.from_bytes(header[:4], 'little') == 0x80000000 + version and
                int.from_bytes(header[8:], 'little') == BRANCH, name + ': occurrence framing or branch mismatch')
        start = end
    return hashlib.sha256(hashlib.sha256(block[:1487]).digest()).digest()[::-1].hex()


def sequence(read, directory, labels):
    first, *steps = labels
    start = read(directory + first + '.json')
    require(start['generation'] == 0 and start['status'] == 'initialized', first + ': wrong origin')
    for generation, name in enumerate(steps):
        request = read(directory + name + '.request.json')
        result = read(directory + name + '.json')
        require(result['session'] == request['session'] == start['session'] and
                request['generation'] == generation and result['generation'] == generation + 1 and
                result.get('basis') == start.get('basis'), name + ': controller sequence or basis mismatch')


def resolution(name, q, request, response, expected, child, block, spans):
    tip = framing(name, block, spans)
    require(q['start'] == 0 and q['limit'] == len(block) and child['tip'] == tip and
            PROFILES[q['profile']] == child['profileSha256'], name + ': source bounds, tip or profile mismatch')
    attempt, = response['attempts']
    generation, session, height = request['generation'], request['session'], q['height']
    require(attempt['scope'] == dict(block=tip, fingerprint=digest(block), generation=generation, session=session)
            and attempt['status'] == 'ok' and attempt['generation'] == generation and attempt['height'] == height
            and attempt['parent'] == wire(q['parentTip']) and attempt['revision'] == 'a2273ec795575a5d2e509fedec37b771c610b598'
            and (attempt['deferred'],attempt['fdldf']) == (expected['deferred'],expected['fdldf']),
            name + ': controller attempt or owning parent mismatch')
    r = attempt['resolution']
    cut = dict(activation='600', height=str(height), parent=str(height-1), parentId=q['parentTip'],
               profile=child['profileSha256'], maxSubsidy='1250000000', revision='fe4349d6a619e05226c261a9b2517c86a5fe18bf')
    require(r['id'] == f'{session}:{generation}' and r['parent'] == dict(context=cut,
            balances=list(map(str,q['balances'])), reserve=str(q['reserve']), entries=q['entries']),
            name + ': controller resolution parent mismatch')
    rows = r['rows']
    def key(c):
        return c['hash'], c['index']
    def coins(items):
        result = {}
        for c in items:
            require(key(c) not in result, name + ': duplicate outpoint')
            result[key(c)] = c
        return result
    current = coins(e['coin'] for e in q['entries'])
    physical = q['balances'][:5]
    require(len(rows) == len(spans), name + ': missing occurrence')
    for i, (row, (version,_)) in enumerate(zip(rows, spans)):
        require(row['ordinal'] == str(i) and row['version'] == str(version) and row['coinbase'] is (i == 0)
                and (i != 0 or (row['fee'] == '0' and not row['spent'])), name + ': resolution occurrence mismatch')
        for c in row['spent']:
            require(current.pop(key(c),None) == c, name + ': ordered spend or creator mismatch')
        for c in row['created']:
            require(c['hash'] == row['txid'] and key(c) not in current and c['creator'] == str(i) and
                    c['created'] == str(height) and c['version'] == str(version) and c['coinbase'] is (i == 0),
                    name + ': created outpoint mismatch')
            current[key(c)] = c
        physical = [b + int(deposit) - int(release)
                    for b,(release,deposit) in zip(physical,row['flows'],strict=True)]
        require(list(map(str,physical)) == row['after'], name + ': row flow mismatch')
    require(current == coins(r['inventory']) and
            coins(dict(c,creator=None) for c in current.values()) ==
            coins(entry(e)['coin'] for e in response['observed']['entries']), name + ': resolved inventory mismatch')
    balances = expected['balances']
    fees = sum(int(row['fee']) for row in rows)
    voluntary = sum(int(row['voluntary']) for row in rows)
    paid = q['reserve'] - expected['additional']
    columns = dict(scheduled=expected['scheduled'], additional=expected['additional'],
                   subsidy=expected['scheduled']+expected['additional'], grossFees=fees, voluntary=voluntary,
                   mandatory=expected['mandatory'], miner=fees-expected['mandatory'], afterPayout=paid,
                   afterFees=paid+expected['mandatory'], childReserve=expected['reserve'],
                   deposits=expected['deferred']+expected['fdldf'], reserveDelta=expected['reserve']-q['reserve'],
                   physicalDelta=sum(physical)-sum(q['balances'][:5]), issuedDelta=sum(balances)-sum(q['balances']))
    require(physical == balances[:5] and r['balances'] == list(map(str,balances)) and
            (fees,voluntary) == (expected['fees'],expected['voluntary']) and
            all(r[k] == str(v) for k,v in columns.items()) and
            columns['issuedDelta']+columns['reserveDelta'] == expected['scheduled'],
            name + ': controller settlement differs from ordered economic result')


def recovery(exchanges, block, start, end):
    ex, = exchanges
    req = ex['request']
    source = digest(block)
    actions = [bytes.fromhex(a) for a in req['actions']]
    require(ex['exit'] == 0 and req['rawSha256'] == source and req['branchId'] == BRANCH and
            req['recovery'] == 'ironwood-v3' and len(actions) == 2 and all(len(a)==820 for a in actions)
            and block[1488:end].find(b'\x02'+b''.join(actions)) == start-1488-1,
            'recovery process, original coinbase Actions or source mismatch')
    rows = ex['response']['ironwoodRecovery']
    require([r['action'] for r in rows] == req['actions'] and
            all(r['rawSha256'] == source and r['branchId'] == BRANCH and
                r['actionIndex'] == i for i,r in enumerate(rows)), 'recovery Action association mismatch')
    outputs = ex['response']['recoveredOutputs']
    for i, (row, o) in enumerate(zip(rows, outputs, strict=True)):
        note = bytes.fromhex(row['sdkPlaintext'])
        require(ex['response']['ok'] is True and o['outputIndex'] == i and len(note) >= 20 and
                note[0] == o['plaintextVersion'] == 3 and o['recipient'].startswith(note[1:12].hex()) and
                o['value'] == int.from_bytes(note[12:20],'little'), 'native output disagrees with Action plaintext')
    return [o['value'] for o in outputs]


def edge(name, before, request, response, comparison, spans=None):
    state, balances, reserve = ledger(before)
    child, installed, child_reserve = ledger(response['observed'])
    q = comparison['input']['request']
    expected = comparison['expectation']
    raw = request['blocks'][0]['sourceHex']
    block = bytes.fromhex(raw)
    require(len(request['blocks']) == 1 and len(block) >= 36 and block[4:36].hex() == wire(state['tip']),
            name + ': block framing or owning parent mismatch')
    require(q['sourceHex'] == raw and q['parentTip'] == wire(state['tip']) and
            q['parentRoot'] == wire(state['history']['root']) and q['height'] == state['height'] + 1 and
            q['balances'] == balances and q['reserve'] == reserve and
            q['entries'] == [entry(x) for x in before['entries']], name + ': parent, resolution or input mismatch')
    flows = {'h600': (0, 0, 0), 'h601': (22, 3, 3), 'h602': (13, 2, 5),
             'h600-competing': (0, 0, 0), 'funded-h600': (0, 0, 0)}
    if name in flows:
        fees, removal, ironwood = flows[name]
        mandatory = fees * 6 // 10
        require(expected['fees'] == fees and expected['mandatory'] == mandatory and
                expected['voluntary'] == removal and expected['scheduled'] == 104166666,
                name + ': independent economic flows mismatch')
        predicted = balances.copy()
        predicted[0] += (expected['scheduled'] + expected['additional'] - mandatory - removal -
                         ironwood - expected['deferred'] - expected['fdldf'])
        predicted[4] += ironwood
        predicted[5] += expected['deferred']
        predicted[6] += expected['fdldf']
        require(expected['balances'] == predicted and
                expected['reserve'] == reserve - expected['additional'] + mandatory + removal,
                name + ': independent monetary recurrence mismatch')
    require(response['status'] == 'ok' and response['progress'] == 1 and
            response['height'] == child['height'] == q['height'] and
            request['session'] == response['session'] and request['generation'] + 1 == response['generation'] and
            q['job'] == response['generation'] and state['profileSha256'] == child['profileSha256'],
            name + ': controller ownership or deployment mismatch')
    require(comparison['observation']['id'] == q['id'] == comparison['input']['id'] and
            comparison['observation']['pure'] == comparison['observation']['staged'] == expected,
            name + ': economic result disagreement')
    require(installed == expected['balances'] and child_reserve == expected['reserve'],
            name + ': published coordinates or reserve differ from economics')
    resolution(name, q, request, response, expected, child, block, spans or FRAMES[name])
    return digest(block)


def reconsume_joined(files):
    inventory_bytes = INVENTORY.read_bytes()
    require(files.get('source/current/tools/nu8_economics_joined_inventory.json') == inventory_bytes,
            'trusted original obligation inventory differs from capsule source')
    inv = loads(inventory_bytes)
    obligations = inv['obligations']
    for name in obligations:
        require(PREFIX + name in files, 'missing required original obligation: ' + name)
    def read(name):
        return loads(files[PREFIX + name])
    checks = read('checks.json')
    accepted = {x['id']: x for x in checks['accepted']}
    economic = ('joined-h600', 'joined-h601', 'joined-h602', 'joined-h600-competing',
                'joined-changed-reserve', 'joined-changed-schedule', 'joined-changed-revision',
                'joined-changed-resolution', 'joined-funded-h600')
    require(checks['economic'] == list(economic) and
            checks['supplied'] == ['funded-h600', 'changed-revision', 'funded-rollback'],
            'incomplete economic or funded obligation inventory')
    for ident in economic:
        pair = read(ident + '.json')
        require(pair['input']['id'] == pair['input']['request']['id'] == pair['observation']['id'] == ident and
                pair['observation']['pure'] == pair['observation']['staged'] == pair['expectation'],
                ident + ': retained economic outcome mismatch')
    negatives = {'joined-changed-reserve': ('rejected', 'funding'),
                 'joined-changed-schedule': ('rejected', 'funding'),
                 'joined-changed-revision': ('provider', 'recovery association'),
                 'joined-changed-resolution': ('rejected', 'missing')}
    for ident, (status, reason) in negatives.items():
        require(read(ident + '.json')['expectation'] == {'status': status, 'reason': reason},
                ident + ': changed-input classification mismatch')
    names = ('h600', 'h601', 'h602', 'h600-competing')
    require(set(accepted) == set(names) | {'origin', 'healthy601', 'healthy602',
            'h601-bad-legacy-auth', 'h601-foreign-anchor', 'h602-wrong-subsidy',
            'h602-wrong-deposit', 'h602-reused-input', 'h602-reused-nullifier'}, 'wrong controller case inventory')
    sequence(read,'accepted/',['h599',*names,'origin','h601-bad-legacy-auth','h601-foreign-anchor','healthy601',
                              'h602-wrong-subsidy','h602-wrong-deposit','h602-reused-input','h602-reused-nullifier','healthy602'])
    sequence(read,'funded/',['funded-h599','funded-h600','changed-revision','funded-rollback'])
    sequence(read,'witnessed/',['h599','h600','h601','h602','h603','detach-spends','detach-one'])
    sequence(read,'witnessed/',['cold-h%d'%h for h in range(599,604)])
    states = {599: read('accepted/h599.json')['observed']}
    for name, height in zip(names, (600, 601, 602, 600)):
        response = read('accepted/' + name + '.json')
        source = edge(name, states[height - 1], read('accepted/' + name + '.request.json'), response,
                      read('joined-' + name + '.json'))
        require(source == accepted[name]['source'], name + ': original block identity mismatch')
        if name != 'h600-competing':
            states[height] = response['observed']
    for name in ('origin', 'healthy601', 'healthy602', 'h601-bad-legacy-auth', 'h601-foreign-anchor',
                 'h602-wrong-subsidy', 'h602-wrong-deposit', 'h602-reused-input', 'h602-reused-nullifier'):
        check = accepted[name]; request = read('accepted/' + name + '.request.json'); response = read('accepted/' + name + '.json')
        height = check.get('restored', check.get('unchanged'))
        require(response['observed'] == states[height] and response['session'] == request['session'] and
                response['generation'] == request['generation'] + 1, name + ': replay or rollback mismatch')
        if 'restored' in check:
            require(response['status'] == 'ok' and request['blocks'] == read('accepted/h%d.request.json' % height)['blocks'], name + ': replay source mismatch')
        else:
            require(response['status'] == 'rejected' and response['progress'] == 0 and response['reason'] == check['reason'] and
                    request['blocks'] != read('accepted/h%d.request.json' % (height + 1))['blocks'], name + ': failure publication mismatch')
    start = read('funded/funded-h599.json'); funded = read('funded/funded-h600.json')
    require(start['basis'] == 'supplied-funded' and start['status'] == 'initialized', 'funded parent not marked supplied')
    edge('funded-h600', start['observed'], read('funded/funded-h600.request.json'), funded, read('joined-funded-h600.json'))
    require(funded['observed']['fdldf'] > 0, 'funded FDLDF contribution missing')
    reject = read('funded/changed-revision.json'); rollback = read('funded/funded-rollback.json')
    rq = read('funded/changed-revision.request.json'); rb = read('funded/funded-rollback.request.json')
    require(rq['detach'] == [0] and rq['blocks'] == read('funded/funded-h600.request.json')['blocks'] and
            reject['status'] == 'provider' and reject['reason'] == 'recovery association' and reject['progress'] == 0 and
            reject['observed'] == funded['observed'] and rb['detach'] == [0] and rb['blocks'] == [] and
            rollback['status'] == 'ok' and rollback['observed'] == start['observed'], 'funded failure or rollback mismatch')
    h602 = read('joined-h602.json'); exchanges = h602['observation']['exchanges']
    require(exchanges and exchanges == read('accepted/h602.json')['attempts'][0]['recovery'] ==
            read('witnessed/h602.json')['attempts'][0]['recovery'], 'recovery request/response/process association mismatch')
    source_hash = digest(bytes.fromhex(h602['input']['request']['sourceHex']))
    values = recovery(exchanges,bytes.fromhex(h602['input']['request']['sourceHex']),1587,10731)
    summary = read('exact-recovery.json')
    require(values == h602['expectation']['recovered'] == summary['values'] == [5,0] and
            summary['accepted'] == digest(files[PREFIX+'accepted/h602.json']) and
            summary['run'] == digest(files[PREFIX+'joined-h602.json']) and
            summary['sourceSha256'] == source_hash and summary['equal'] == 'complete recovery request, response and process exit',
            'recovery values or retained summary mismatch')
    for height in range(599, 603):
        require(read('witnessed/h%d.json' % height)['observed'] == states[height], 'reconciled historical prefix mismatch')
        if height > 599:
            require(read('witnessed/h%d.request.json' % height)['blocks'] == read('accepted/h%d.request.json' % height)['blocks'], 'reconciled prefix source mismatch')
    h603 = read('witnessed/h603.json')
    require(read('witnessed/cold-h599.json')['observed'] == states[599] and h603['basis'] == 'historical',
            'cold or historical origin mismatch')
    for height in range(600,604):
        name = 'h%d' % height
        pair = read('witnessed/result.json' if height == 603 else 'joined-'+name+'.json')
        for prefix in ('witnessed/','witnessed/cold-'):
            edge(name,states[height-1],read(prefix+name+'.request.json'),read(prefix+name+'.json'),pair)
    for label, height in (('detach-spends', 602), ('detach-one', 601), ('cold-h600', 600),
                          ('cold-h601', 601), ('cold-h602', 602), ('cold-h603', 603)):
        target = h603['observed'] if height == 603 else states[height]
        result = read('witnessed/' + label + '.json')
        require(result['status'] == 'ok' and result['observed'] == target, label + ': reconciled replay or detach mismatch')
    identity = read('witnessed/identity.json'); deps = read('witnessed/dependencies.json')
    require(identity['revision'] == deps['controllerSource'] == '944123d1d2245feef980e64b669fce4456f89452' and
            identity['programs']['worker']['sha256'] == 'deafca41b7cd8d6fcd2de259db8e06fb1ea9f8a5d13d07c69a4e0ec4ada1a908', 'reconciled controller identity mismatch')
    for name, sha in deps['controllerSourceFiles'].items():
        require(digest(files[PREFIX + 'witnessed/source/' + name]) == sha, 'controller source mismatch: ' + name)
    manifest = read('integration-source.json')
    require(manifest['modules'].keys() == manifest['companions'].keys(), 'incomplete effective source closure')
    for name, sha in manifest['overlay'].items():
        require(digest(files[PREFIX + 'integration-source/' + name]) == sha, 'overlay source mismatch: ' + name)
    for module, sha in manifest['modules'].items():
        name = module.replace('.', '/') + '.lean'
        if name in manifest['overlay']:
            data = files[PREFIX + 'integration-source/' + name]
        else:
            path = ('lean/ethlib/' if module.startswith('EthLib.') else 'lean/') + name
            reviewed = PREFIX + 'reviewed-source/' + path
            data = files[reviewed] if reviewed in files else files['source/current/' + path]
        require(digest(data) == sha, 'effective source mismatch: ' + module)
        roles = manifest['companions'][module]
        require(set(roles) == {'.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig'} and
                all(isinstance(v, str) and len(v) == 64 for v in roles.values()), 'companion identity mismatch: ' + module)
    for name, item in obligations.items():
        require(digest(files[PREFIX + name]) == item['sha256'], item['class'] + ' original identity mismatch: ' + name)
    return {'complete': True, 'classes': sorted({x['class'] for x in obligations.values()}),
            'originalObligations': len(obligations), 'controllerCases': sorted(accepted),
            'economics': [*economic,'joined-h603'], 'formats': FRAMES, 'supplied': checks['supplied'],
            'overlaySources':len(manifest['overlay']), 'effectiveModules':len(manifest['modules']),
            'reconciled': ['h599-h603', 'cold-h600-h603', 'detach-spends', 'detach-one'],
            'scope': 'Retained byte identities and associations only; no native execution, proof-kernel recheck, cryptographic truth, source-to-binary proof, or public-chain provenance.'}


def joined_controls(encode):
    def mutate(name, fn):
        def change(d):
            key = PREFIX + name
            obj = loads(d[key])
            fn(obj)
            d[key] = encode(obj)
        return change
    def coords(x):
        state = x['observed']['historical']['snapshot'][0]['state']
        state['transparentValueBalance'] -= 1
        state['deferredValueBalance'] += 1
    def closure(d):
        for key in list(d):
            if key.startswith((PREFIX + 'witnessed/', PREFIX + 'integration-source/', PREFIX + 'history-audit.')) or key == PREFIX + 'integration-source.json':
                del d[key]
    def omitted(d):
        del d[PREFIX + 'witnessed/h603.json']
    def overlay(d):
        key = next(k for k in d if k.startswith(PREFIX + 'integration-source/'))
        d[key] += b'\n'
    return [
        ('same-total-coordinate', mutate('accepted/h600-competing.json', coords)),
        ('closure-omission', closure),
        ('summary-contradiction', mutate('exact-recovery.json', lambda x: x.update(equal='false', sourceSha256='0'*64))),
        ('native-value', mutate('joined-h602.json', lambda x: x['observation']['exchanges'][0]['response']['recoveredOutputs'][0].update(value=6))),
        ('reconciled-omission', omitted),
        ('overlay-change', overlay),
        ('parent-change', mutate('joined-h600.json', lambda x: x['input']['request'].update(parentTip='0'*64))),
        ('resolution-change', mutate('joined-h601.json', lambda x: x['input']['request']['entries'].pop())),
        ('recovery-omission', mutate('joined-h602.json', lambda x: x['observation'].update(exchanges=[]))),
        ('swapped-recovery', mutate('joined-h602.json', lambda x:
            x['observation']['exchanges'][0]['response']['ironwoodRecovery'].reverse())),
        ('swapped-resolution', mutate('accepted/h601.json', lambda x: x['attempts'][0]['resolution']['rows'].reverse())),
        ('wrong-owner', mutate('accepted/h600.json', lambda x: x['attempts'][0].update(parent='0'*64))),
        ('wrong-session', mutate('witnessed/cold-h603.json', lambda x: x.update(session=0))),
        ('wrong-raw-bounds', mutate('joined-h600.json', lambda x: x['input']['request'].update(limit=1568))),
    ]


REVIEWED = '14977ea71cab6ad6e88e04c20150bb37e66943cf79ed828533e989fc36cfd925'


def reviewed_controls(archive):
    """Reconsume and challenge the immutable original delivery, not a new run."""
    from nu8_economics_review import read_archive, inventory, encode
    archive_hash = digest(archive.read_bytes())
    require(archive_hash == REVIEWED, 'wrong original review archive')
    files = read_archive(archive)
    files['source/current/tools/nu8_economics_joined_inventory.json'] = INVENTORY.read_bytes()
    baseline = reconsume_joined(files)
    results = []
    for label, change in joined_controls(encode):
        changed = files.copy()
        change(changed)
        manifest = loads(changed['capsule.json'])
        manifest['files'] = inventory({k: v for k, v in changed.items() if k != 'capsule.json'})
        changed['capsule.json'] = encode(manifest)
        try:
            reconsume_joined(changed)
        except (ValueError, KeyError, TypeError, IndexError, UnicodeError) as exc:
            results.append({'control': label, 'rejected': True, 'reason': str(exc)})
        else:
            raise ValueError('joined control accepted: ' + label)
    return {'originalArchiveSha256': archive_hash, 'reviewedSource': 'df53e149ebd425b2d5880a0d6941f11da786378d',
            'readerSha256': digest(Path(__file__).read_bytes()), 'inventorySha256': digest(INVENTORY.read_bytes()),
            'baseline': baseline, 'controls': results,
            'scope': 'Original capsule, detached reconsumption and in-memory controls with ordinary inventories re-sealed; no native rerun.'}


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reviewed-controls', type=Path, required=True, metavar='ORIGINAL_TAR_XZ')
    args = parser.parse_args()
    try:
        print(json.dumps(reviewed_controls(args.reviewed_controls), sort_keys=True, indent=2))
    except (ValueError, KeyError, TypeError, IndexError, UnicodeError, OSError) as exc:
        parser.exit(1, 'error: ' + str(exc) + '\n')
