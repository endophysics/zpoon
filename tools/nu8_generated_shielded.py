"""Fresh public-test-key H603 siblings on the retained modern-spends parent.

The full and reduced payments use identical proven shielded effects. Each is
signed afresh at every site; the negatives exchange only the two Orchard
binding signatures. Detached reconstruction checks the original relationships
and reconsumes native component observations, not the native implementation.
"""
from contextlib import ExitStack
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import nu8_acceptance_projection as projection
from nu8_acceptance_campaign import PINS as PREFIX_PINS
import nu8_shielded_fixtures as shielded
import nu8_suffix as suffix
from nu8_suffix_negatives import mutate_map, observe
from review_transport import require
import typed_coin_cases as coin
import v7_authorization_cases as cases
import v7_authorization_reference as authorization
import v7_legacy_reference as legacy
import v7_reference as wire
import v7_transparent_cases as transparent

NAMES = ('h603-notes', 'h603-notes-bad', 'h603-small', 'h603-small-bad')
RECORD = 'shielded.json'
REVISION = 'nu8-shielded-repair-v1'
FIXTURES = {'sapling': ('shielded_factory', 'sapling-historical'),
            'orchard': ('shielded_factory', 'orchard-historical'),
            'ironwood': ('ironwood_factory', 'nu8-ironwood-transfer')}
PARENT = '00f8d37a2d3f9aa6e9b056d6eb3edad36c4a44bd3c550a9ab6677444da94f8d4'
PARENT_TREE = '88c31e7015b31cd80e58ea83cbacd56b10e6b3f2a6a3a194ad88d97ad70cacc6'
BLOCKS = {
    'h600': '9f19a2f41112f040a6ae4420fffb78b8c5b5af8e45f0394837581074bfd15735',
    'h601': 'f6f2124ecd4e811599414650685cef2cdce518b0bf8ad5f24034bfba4eba19cc',
    'h602': '3e8d4f9c5aeed5f01a10b10e3931517aa30db9f12139cbc619f05edd98de69bb',
    'h603-v7': '3d3964140154c6916029145abfb8a25184eed53480cd2c974351d970b9fa4597',
}
ORIGINS = {
    'sapling': (426, 2, 0, '7b0168dad8904843b3ec39c6b99b45bcb8349d21d6981b869645b55a0a664d96', 120, 50000, 244,
                'abfe1617a79c5997b2240487cd0287672bcf977a85c3864e430ccc47496e35e9'),
    'orchard': (483, 1, 1, '1a825e9067ad22c746d0ae1d120088877cc23559b86805edeb9a9629abc10efa', 21, 723380, 208,
                '6338ec31035e8ffd13eb06b06b6ee539ff33ef758f7486303b713590ce849f3b'),
}


def _hash(raw):
    return sha256(raw).hexdigest()


def _reverse(hex_bytes):
    return bytes.fromhex(hex_bytes)[::-1].hex()


def _tip(raw):
    return sha256(sha256(raw[:1487]).digest()).digest()


def _pinned(path, expected):
    raw = path.read_bytes()
    require(_hash(raw) == expected, f'foreign shielded source: {path.name}')
    return raw


def _source(inputs, corpus):
    """Check every original link; only live generation needs temporary raw files."""
    prefix = 'Prefix-complete/'
    paths = [prefix + name for name in ('initialize.jsonl', 'advance.jsonl', 'h599.json')]
    files = {path: PREFIX_PINS[path] for path in paths}
    boot = json.loads(_pinned(inputs / paths[0], files[paths[0]]))
    genesis = boot['consensus']['genesis']
    raw = bytes.fromhex(genesis['rawHex'])
    parent = _tip(raw)
    require(parent[::-1].hex() == genesis['blockHash'], 'foreign shielded genesis')
    if corpus is not None:
        (corpus / 'blocks').mkdir()
        (corpus / 'blocks/0000000000.raw').write_bytes(raw)
    originals = {}
    positions = {row[0] for row in ORIGINS.values()}
    advance_hash = sha256()
    with (inputs / paths[1]).open('rb') as lines:
        for h, line in enumerate(lines, 1):
            advance_hash.update(line)
            row = json.loads(line)
            block, = row['blocks']
            raw = bytes.fromhex(block['request']['sourceHex'])
            require(row['op'] == 'advance' and row['generation'] == h - 1 and raw[4:36] == parent,
                    f'original historical link H{h}')
            parent = _tip(raw)
            if corpus is not None:
                (corpus / f'blocks/{h:010}.raw').write_bytes(raw)
            if h in positions:
                originals[h] = raw
    require(h == 599 and advance_hash.hexdigest() == files[paths[1]], 'foreign shielded original prefix')
    historical = json.loads(_pinned(inputs / paths[2], files[paths[2]]))['state']
    origin = historical['snapshot'][0]['state']
    require(origin['tip'] == parent[::-1].hex() and origin['profileSha256'] == boot['profileSha256'],
            'wrong shielded historical cut')

    reserve = origin['nsmValueBalance']
    coins = [{'hash':c['hash'], 'index':c['index'], 'created':c['originHeight'], 'version':c['originVersion'],
              'coinbase':c['coinbase'], 'creator':None,
              'payload':{'kind':'legacy', 'value':c['value'], 'scriptPubKey':c['scriptPubKey']}}
             for _,c in historical['maps']['utxos']]
    economics = []
    spent = {p: {_reverse(nf) for nf, _ in historical['maps'][p + 'Nullifiers']} for p in FIXTURES}
    anchors = {p: {_reverse(a) for a, _ in historical['maps'][p + 'Anchors']} for p in FIXTURES}
    for h, (case, pin) in enumerate(BLOCKS.items(), 600):
        path = f'MixedFixtures/{case}.raw'
        files[path] = pin
        raw = _pinned(inputs / path, pin)
        require(raw[4:36] == parent, 'shielded modern-spends parent link')
        if h == 603:
            break
        parent = _tip(raw)
        coins, frames, effects, _ = projection._project_transactions(coins, projection._parsed(raw), h)
        for pool in FIXTURES:
            spent[pool].update(effects[pool]['nullifiers'])
        econ = suffix.configured_economics(h, 1_250_000_000, reserve,
                                          [frame[4] for frame in frames], [frame[5] for frame in frames])
        economics.append(econ)
        reserve = econ['reserve']
    require(parent[::-1].hex() == PARENT, 'foreign modern-spends H602')
    tree = 'ShieldedFixtures/h602-ironwood.json'
    _pinned(inputs / tree, PARENT_TREE)
    files[tree] = PARENT_TREE
    history = projection._history(inputs, 'h602')['root']
    cut = {'profile':boot['profileSha256'], 'revision':wire.SOURCE, 'activation':'600',
           'maxSubsidy':'1250000000', 'parentId':parent.hex(), 'parent':'602', 'height':'603'}
    # Match the retained leaf's timestamp/difficulty; roots are recomputed by block_candidate.
    header = raw[:108] + bytes(32) + b'\xfd\x40\x05' + bytes(1344)
    require(header[68:100] != bytes(32), 'missing retained header commitment')
    return originals, spent, anchors, raw, header, history, cut, economics, files


class _Stream(shielded.Factory):
    def __init__(self, executable, *args):
        self.worker = subprocess.Popen([str(executable), *map(str, args)], stdin=subprocess.PIPE,
                                       stdout=subprocess.PIPE, text=True, bufsize=1)
        self.transcript = None


class _Exchanges:
    def __init__(self, workers, retained):
        self.workers = workers
        self.retained = None if retained is None else iter(retained)
        self.rows = []

    def take(self, program, request):
        if self.retained is None:
            response = self.workers[program].exchange(request)
        else:
            row = next(self.retained, None)
            require(row is not None and set(row) == {'program', 'request', 'response'}
                    and row['program'] == program and row['request'] == request, 'stale shielded exchange')
            response = row['response']
        self.rows.append({'program':program, 'request':request, 'response':response})
        return response

    def finish(self):
        require(self.retained is None or next(self.retained, None) is None, 'unused shielded exchange')

    def fixture(self, pool, messages):
        program, name = FIXTURES[pool]
        response = self.take(program, {'fixture':name, 'messages':messages})
        require(set(response) == {'effect','auth','balance'}, f'wrong {pool} fixture response')
        return response


def _request(tx):
    request = cases._base()
    request['epoch'] = str(legacy.EPOCH)
    request['context'].update(parent='602', height='603')
    request['funding']['cut'] = dict(request['context'])
    request['entries'] = []
    request['transactions'] = [{'source':coin._source(tx), 'ordinal':'1', 'selection':None}]
    return request


def _plans(tx):
    return {p['pool']:p for p in authorization.inventory(_request(tx), 0)}


def _tx(parts, payments, fee):
    rows = [(str(shielded.POOL_TYPES[pool]), parts[pool]) for pool in FIXTURES]
    return suffix.v7_transaction(legacy.EPOCH, legacy_outputs=[transparent.legacy(value, b'\x51') for value in payments],
                                 fee=fee, effects=[(t,'0',p['effect']) for t,p in rows],
                                 auths=[(t,'0',p['auth']) for t,p in rows],
                                 deltas=[(t,'0',str(p['balance'])) for t,p in rows if p['balance']])


def _sites(plans):
    return {pool:[call for call in plan['calls'] if call['args']['kind'] == 'signature']
            for pool,plan in plans.items()}


def _proofs(plans):
    return {pool:[call for call in plan['calls'] if call['args']['kind'] == 'proof']
            for pool,plan in plans.items()}


def _messages(sites):
    return {pool:[call['args']['message'] for call in group] for pool,group in sites.items()}


def _unsigned(plans):
    return {pool:[(c['role'], c['index'], c['args']['key'], c['args']['message']) for c in group]
            for pool,group in _sites(plans).items()}


def _sign(exchange, parts, payments, fee):
    initial = _plans(_tx(parts, payments, fee))
    messages = _messages(_sites(initial))
    flat = [message for group in messages.values() for message in group]
    require(len(flat) == len(set(flat)) == 8, 'expected eight distinct per-site signing messages')
    signed = {pool:exchange.fixture(pool, group) for pool,group in messages.items()}
    for pool in FIXTURES:
        require(all(signed[pool][field] == parts[pool][field] for field in ('effect','balance')),
                'shielded effects changed while signing')
    tx = _tx(signed, payments, fee)
    final = _plans(tx)
    require(_proofs(final) == _proofs(initial) and _unsigned(final) == _unsigned(initial),
            'fixture signing changed proof or signature obligations')
    return tx, final


def _swap_binding(tx, donor):
    """Keep the signature info record, proof and Action signatures byte-exact."""
    def replace(payload):
        require(len(payload) >= 66 and payload[-66:-64] == b'\x01\x00' and payload[-64:] != donor,
                'malformed/no-op Orchard binding substitution')
        return payload[:-64] + donor
    return mutate_map(tx, 'auths', 3, replace)


def _binding(plans):
    return plans['orchard']['bundle']['binding']['signature']


def _check_origin(pool, provenance, source, bundle, known_anchors, spent):
    height, ordinal, index, txid, position, value, key_seed, nf = ORIGINS[pool]
    obs = observe(source)['occurrences'][ordinal]
    tx = bytes.fromhex(obs['rawHex'])
    details = projection.v6_reference.parse_v6(tx, 0, len(tx))
    leaves = projection._legacy_events(details, 6)[pool]['leaves']
    require(obs['txid'] == txid and obs['format'] == 'v6', f'{pool} creation transaction')
    origin = provenance['origin']
    note = origin if pool == 'sapling' else origin['note']
    sites = bundle['spends' if pool == 'sapling' else 'actions']
    require((origin['height'], origin['ordinal'], origin['index'], origin['txidWire'], origin['position'],
             note['value'], origin['keySeed'], origin['nullifierWire']) ==
            (height, ordinal, index, _reverse(txid), position, value, key_seed, nf), f'{pool} creation origin')
    require(note['commitmentWire'] == leaves[index] and len(bytes.fromhex(note['rseed'])) == 32
            and len(bytes.fromhex(note['recipient'])) == 43, f'{pool} recovered note metadata')
    path = origin['pathWire']
    require(len(path) == 32 and all(len(bytes.fromhex(n)) == 32 for n in path)
            and path[0] == leaves[index ^ 1], f'{pool} historical note inclusion path')
    require(origin['anchorWire'] == bundle['anchor'] and bundle['anchor'] in known_anchors
            and sites[provenance['realSpend']]['nf'] == nf and nf not in spent,
            f'{pool} historical note not available at H603')
    return {k:origin[k] for k in ('height','ordinal','index','position','txidWire','anchorWire','nullifierWire')} | {
        'value': value, 'rawSha256': _hash(source)}


def _obligations(plans, old, notes, originals, spent, anchors, change):
    sp, oc, ir = (plans[p]['bundle'] for p in FIXTURES)
    require(len(sp['spends']) == 1 and len(sp['outputs']) == 2 and sp['balance'] == 50000
            and oc['flags'] == 3 and oc['balance'] == 723380 - change > 0 and len(oc['actions']) == 2
            and ir['flags'] == 7 and ir['balance'] == -3 and len(ir['actions']) == 2,
            'wrong NU8 shielded withdrawal/internal change/deposit obligations')
    expected_proofs = {'sapling':['spendProof','outputProof','outputProof'],
                       'orchard':['aggregateProof'], 'ironwood':['aggregateProof']}
    require({pool:[call['role'] for call in calls] for pool,calls in _proofs(plans).items()} == expected_proofs,
            'wrong NU8 proof inventory')
    proofs = _proofs(plans)
    for pool, previous in _proofs(old).items():
        for current, prior in zip(proofs[pool], previous, strict=True):
            require(all(current['args'][k] != prior['args'][k] for k in ('instances','proof')),
                    f'retained {pool} proof reused')
    for pool,bundle in zip(FIXTURES, (sp,oc,ir), strict=True):
        sites = bundle['spends' if pool == 'sapling' else 'actions']
        nullifiers = {site['nf'] for site in sites}
        require(len(nullifiers) == len(sites) and not (nullifiers & spent[pool]), f'{pool} nullifier freshness')
    require(ir['anchor'] in anchors['ironwood'], 'Ironwood empty anchor not present on chosen parent')
    circuits = {'sapling':'Sapling/Groth16', 'orchard':'Orchard-v3/PostNu6_3'}
    compact = {}
    for pool,circuit in circuits.items():
        note = notes[pool]
        require(note['circuit'] == circuit, f'{pool} fixture circuit identity')
        compact[pool] = _check_origin(pool, note, originals[ORIGINS[pool][0]], plans[pool]['bundle'],
                                      anchors[pool], spent[pool])
    internal = notes['orchard']['change']
    output = notes['orchard']['changeOutput']
    require(notes['orchard']['origin']['scope'] == 'internal' and notes['sapling']['realSpend'] == 0
            and {notes['orchard']['realSpend'], output} == {0, 1} and internal['value'] == change
            and internal['commitmentWire'] == oc['actions'][output]['cmx']
            and len(bytes.fromhex(internal['rseed'])) == 32 and len(bytes.fromhex(internal['rho'])) == 32
            and len(bytes.fromhex(internal['recipient'])) == 43
            and internal['rho'] == oc['actions'][output]['nf'], 'wrong internal change carrier')
    return compact


def _checked_calls(exchange, case, raw, plans, *, negative):
    occurrences = observe(raw)['occurrences']
    occurrence = occurrences[1]
    scope = {'case':case, 'rawSha256':_hash(raw), 'ordinal':1, 'source':occurrence['rawHex'],
             'start':occurrence['span'][0], 'stop':occurrence['span'][1]}
    for pool,plan in plans.items():
        if negative and pool != 'orchard':
            # The pair check already establishes identical calls for these pools.
            continue
        request = {'pool':pool, 'revision':plan['revision'], 'scope':scope, 'bundle':plan['bundle']}
        response = exchange.take('shielded', request)
        calls = [{**call, 'accepted':not (negative and call['role'] == 'binding')} for call in plan['calls']]
        require(set(response) == {'request','derived','calls'} and response['request'] == request
                and response['derived'] == _sites({pool:plan})[pool][-1]['args']['key']
                and response['calls'] == calls, f'{case}: independent {pool} component observation')


def _choices(seed):
    material = sha256(REVISION.encode() + seed.to_bytes(8, 'little')).digest()
    return material, 1 + int.from_bytes(material[:4], 'little') % 5000, 1 + int.from_bytes(material[4:8], 'little') % 10000


def _record(exchanges, bound, seed, mine):
    source, spent, anchors, old, header, history, cut, prior_economics, files = bound
    material, change, split = _choices(seed)
    fee = 11
    economy = suffix.configured_economics(603, 1_250_000_000, prior_economics[-1]['reserve'], [fee], [])
    coinbase = suffix.old_coinbase(6, legacy.EPOCH, 603,
                                   [transparent.legacy(economy['subsidy'] + economy['minerFees'], b'\x51')])
    notes = exchanges.take('shielded_factory', {'fixture':'note-provenance'})
    provisional = {p:exchanges.fixture(p, []) for p in FIXTURES}
    total = sum(p['balance'] for p in provisional.values()) - fee
    full_tx, full_plans = _sign(exchanges, provisional, [total - split, split], fee)
    small_tx, small_plans = _sign(exchanges, provisional, [total], fee)
    require(len(small_tx) < len(full_tx), 'shielded reduction must remove signed payment bytes')
    require(_proofs(small_plans) == _proofs(full_plans), 'reduction changed shielded proof obligations')
    full_sites, small_sites = _sites(full_plans), _sites(small_plans)
    signatures = [call['args'] for by_pool in (full_sites,small_sites)
                  for group in by_pool.values() for call in group]
    require(len({site['message'] for site in signatures}) == len(signatures), 'repeated shielded signing message')
    for pool,group in full_sites.items():
        for a,b in zip(group, small_sites[pool], strict=True):
            require((a['role'],a['index'],a['args']['key']) == (b['role'],b['index'],b['args']['key'])
                    and all(a['args'][k] != b['args'][k] for k in ('message','signature')),
                    'shielded payment reduction did not repair a signing site')
    old_tx = bytes.fromhex(observe(old)['occurrences'][1]['rawHex'])
    origins = _obligations(full_plans, _plans(old_tx), notes, source, spent, anchors, change)

    outputs = {}
    receipts = {}
    for i, (tx, plans, donor) in enumerate(((full_tx, full_plans, small_plans), (small_tx, small_plans, full_plans))):
        base = NAMES[i * 2]
        foreign = _binding(donor)
        mutant = _swap_binding(tx, bytes.fromhex(foreign))
        bad_plans = _plans(mutant)
        expected = json.loads(json.dumps(plans))
        expected['orchard']['bundle']['binding']['signature'] = foreign
        expected['orchard']['calls'][-1]['args']['signature'] = foreign
        require(bad_plans == expected, 'not a signature-only Orchard binding separator')
        for name, body, variant in ((base,tx,plans),(base+'-bad',mutant,bad_plans)):
            template, roots = suffix.block_candidate(header, [coinbase,body], history, legacy.EPOCH, cut)
            raw = mine(name, template)
            require(len(raw) == len(template) and raw[:108] == template[:108] and raw[1487:] == template[1487:],
                    'foreign mined shielded source')
            negative = name != base
            commitments = {k:roots[k] for k in ('transactionRoot','authorizationRoot','combinedCommitment')}
            if negative:
                good = receipts[base]['commitments']
                require(commitments['transactionRoot'] == good['transactionRoot'] and
                        all(commitments[k] != good[k] for k in ('authorizationRoot','combinedCommitment')) and
                        roots['occurrences'][1]['txid'] == receipts[base]['txid'],
                        'Orchard binding change did not isolate authorization identity')
            _checked_calls(exchanges, name, raw, variant, negative=negative)
            outputs[name] = raw
            receipts[name] = {'rawSha256':_hash(raw), 'headerHash':_tip(raw)[::-1].hex(),
                              'transactionSha256':_hash(body), 'transactionBytes':len(body),
                              'txid':roots['occurrences'][1]['txid'], 'commitments':commitments}
    exchanges.finish()
    proof_counts = {p:len(group) for p,group in _proofs(full_plans).items()}
    metrics = {'freshProofs':sum(proof_counts.values()), 'proofsByPool':proof_counts,
               'reusedProofs':(len(outputs) - 1) * sum(proof_counts.values()), 'signedSiteMessages':len(signatures),
               'reusedSignatures':len(signatures), 'wrongMessageTransplants':2, 'origins':origins,
               'syntheticZeroValueSites':{'saplingOutputs':[0,1],
                                         'orchardSpend':notes['orchard']['changeOutput'],
                                         'ironwoodSpends':[0,1]}}
    record = {'schema':REVISION, 'seed':seed, 'proofSeed':material.hex(), 'orchardChange':change,
              'payments':{'full':[total-split,split], 'reduced':[total]}, 'files':files, 'cut':cut,
              'historyRoot':history, 'priorEconomics':prior_economics, 'economics':economy, 'notes':notes,
              'ironwood':{'fixture':'nu8-ironwood-transfer', 'rng':'ChaCha20Rng', 'seedByte':93,
                          'keySeedByte':66, 'outputValue':3, 'realSpends':0, 'scope':'external',
                          'circuit':'Ironwood-v3/PostNu6_3'},
              'policy':{'sapling':'ordinary withdrawal, two zero-valued output pads, no increase and no coinbase',
                        'orchard':'cross-address disabled; internal change with a net withdrawal',
                        'ironwood':'ordinary output from the combined withdrawals; no coinbase recovery'},
              'repairs':{'proofs':'proof bytes and instances identical across all four consumed originals',
                         'signatures':'each retained site signed separately against its own full or reduced payment digest',
                         'negative':'exchange only Orchard bindings; verify on their own messages first',
                         'header':'recompute both roots and combined commitment, then mine each original'},
              'cases':receipts, 'summary':metrics, 'exchanges':exchanges.rows}
    return outputs, record


def construct(inputs: Path, seed: int, folder: Path, programs: dict[str,Path] | None, mine) -> dict[str,bytes]:
    """Produce/match original blocks; mining is supplied by the existing owner."""
    require(type(seed) is int and 0 <= seed < 2**64, 'invalid shielded seed')
    path = folder / RECORD
    if programs is None:
        retained = json.loads(path.read_bytes())
        outputs, record = _record(_Exchanges(None, retained['exchanges']), _source(inputs, None), seed, mine)
        require(record == retained, 'detached shielded provenance disagrees with reconstruction')
        return outputs
    require(not path.exists(), 'refusing to overwrite retained shielded provenance')
    material, change, _ = _choices(seed)
    with TemporaryDirectory(prefix='nu8-historical-', dir=folder.parent) as temp, ExitStack() as stack:
        corpus = Path(temp)
        bound = _source(inputs, corpus)
        workers = {k:stack.enter_context(_Stream(programs[k], *args)) for k,args in (
            ('shielded_factory',(corpus, material.hex(), change)), ('ironwood_factory',()), ('shielded',()))}
        outputs, record = _record(_Exchanges(workers, None), bound, seed, mine)
    with path.open('x') as out:
        json.dump(record, out, sort_keys=True, separators=(',', ':'))
        out.write('\n')
    return outputs


def summary(folder: Path) -> dict:
    """Compact claims checked by construct, not endpoint execution counts."""
    return json.loads((folder / RECORD).read_bytes())['summary']
