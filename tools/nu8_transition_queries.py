"""Finite installed-state queries derived without consulting a Zebra reply."""
from dataclasses import dataclass, field
from hashlib import sha256
from pathlib import Path
import json

import mixed_block_reference as mixed
import nu8_acceptance_identity as identity
from nu8_acceptance_exact import exact
import nu8_acceptance_projection as projection
import nu8_transition as t
from observations import canonical_hash
from review_transport import load, require, unique
import typed_coin_reference as coins
import v7_state_tree_reference as trees

POOLS = ('sprout', *trees.POOLS)
SUPPLEMENT = 'Proofs/QuerySupplement.json'


@dataclass
class Coins:
    created: dict = field(default_factory=dict)
    spent: set = field(default_factory=set)


def _pools():
    return {p:set() for p in POOLS}


def _roots(frontiers):
    return {p:projection._display(node['root']) for p,node in frontiers.items()}


def _prefix_block(source, height, plan, frontiers, receipts, oracle):
    decoded = mixed.evaluate(dict(id='query',job=height,sourceHex=source,start=0,
                                  limit=len(source)//2,parentHistoryRoot=None))
    block = decoded['block']
    exact(decoded['transactionRoot'],block['merkleRoot'],'original prefix transaction root')
    leaves = {p:[] for p in POOLS}
    for ordinal,tx in enumerate(block['transactions']):
        for item in tx['inputs']:
            if (item['prevHash'],item['index']) != ('00'*32,0xffffffff):
                plan.history.spent.add((item['prevHash'],item['index']))
        for index,out in enumerate(tx['outputs']):
            plan.history.created[tx['hash'],index] = projection._typed_legacy(dict(
                **out,hash=tx['hash'],index=index,originHeight=height,coinbase=ordinal==0,originVersion=tx['version']))
        for js in tx['joinSplits']:
            plan.anchors['sprout'].add(js['anchor'])
            plan.nullifiers['sprout'].update(js['nullifiers'])
            leaves['sprout'].extend(js['commitments'])
        for spend in tx['saplingSpends']:
            plan.anchors['sapling'].add(spend['anchor'])
            plan.nullifiers['sapling'].add(spend['nullifier'])
        leaves['sapling'].extend(tx['saplingCommitments'])
        for pool in ('orchard','ironwood'):
            if bundle := tx.get(pool):
                plan.anchors[pool].add(bundle['anchor'])
                for action in bundle['actions']:
                    plan.nullifiers[pool].add(action['nullifier'])
                    leaves[pool].append(projection._display(action['commitment']))

    # The historical primitive stream already contains the Sprout and Sapling
    # block appends. Bind each to these bytes and the preceding frontier. The
    # H1 empty Sprout append also observes the unchanged genesis root.
    for pool,kind in (('sprout',4),('sapling',7)):
        calls = [r for r in receipts if r['job']['kind']==kind]
        if not calls:
            require(not leaves[pool] and (not height or pool=='sapling' and not frontiers[pool]['count']),
                    'missing historical '+pool+' append')
            continue
        call, = calls
        job = call['job']
        parent = frontiers[pool]
        exact([job['height'],job['blockHash'],job['rawSha256'],job['parentHash'],job['profileSha256'],
               job[pool+'Frontier'],call['ok']],
              [height,block['hash'],block['rawSha256'],block['parentHash'],plan.profile,parent['frontier'],True],
              'historical '+pool+' append owner')
        node = dict(root=projection._display(call[pool+'Root']),frontier=call[pool+'Frontier'],
                    count=parent['count']+len(leaves[pool]))
        if not leaves[pool] and parent['root'] is not None:
            exact(node,parent,'unchanged historical '+pool+' frontier')
        if parent['root'] is None:
            require(height==1 and not leaves[pool],'unresolved genesis Sprout root')
        frontiers[pool] = node
    for pool in ('orchard','ironwood'):
        if leaves[pool]:
            frontiers[pool] = oracle.append(pool,frontiers[pool],leaves[pool])
    for pool,node in frontiers.items():
        if node['root'] is not None:
            plan.anchors[pool].add(projection._display(node['root']))
    return dict(blockHash=block['hash'],height=height,rawSha256=block['rawSha256'])


def _probe(raw, height, plan):
    effects = Coins()
    leaves = {p:[] for p in POOLS}
    q = {'id':'footprint','epoch':str(projection.BRANCH),'job':'1','budget':'2000000'}
    budget = {k:q['budget'] for k in ('perMap','entries','payload','totalPayload','items')}
    for ordinal,occ in enumerate(projection._parsed(raw)['occurrences']):
        tx = dict(source=projection._source(bytes.fromhex(occ['rawHex'])),ordinal=str(ordinal),selection=None)
        version, txid, cb, inputs, outputs, detail = coins._frame(q,tx)
        for digest,index,_ in inputs:
            effects.spent.add((projection._display(digest),index))
        for index,out in enumerate(outputs):
            entry = projection._entry(dict(out,hash=txid,index=index,created=height,coinbase=cb,version=version))
            effects.created[entry['hash'],index] = entry
        if version == 7:
            pools = projection.shielded.observe({**tx['source'],'budget':budget})['pools']
            events = {p:projection._modern_event(x) for p,x in zip(trees.POOLS,pools,strict=True)}
        else:
            events = projection._legacy_events(detail,version)
        for pool,event in events.items():
            plan.nullifiers[pool].update(map(projection._display,event['nullifiers']))
            if event['anchor'] is not None:
                plan.anchors[pool].add(projection._display(event['anchor']))
            leaves[pool].extend(event['leaves'])
    return effects,leaves


class Plan:
    def __init__(self, root, lane, oracle, *, boot=None):
        if boot is None:
            boot = t.configured(root,lane)
        folder = root/lane.prefix
        self.profile = load(folder/'initialize.jsonl')['profileSha256']
        self.history = Coins()
        self.anchors,self.nullifiers = _pools(),_pools()
        self.probe_created,self.probe_spent = set(),set()
        self.probes = {}
        frontiers = {p:oracle.empty(p) for p in trees.POOLS}
        frontiers['sprout'] = dict(count=0,frontier='000000',root=None)
        chain = []
        with (folder/'advance.jsonl').open('rb') as commands:
            for h,frame in enumerate(boot['prefix']):
                calls = []
                if h:
                    command, = json.loads(next(commands),object_pairs_hook=unique)['blocks']
                    calls = command['finalize']['receipts']
                chain.append(_prefix_block(frame['sourceHex'],h,self,frontiers,calls,oracle))
        self.cut = chain[-1]
        parent = load(folder/('parent.json' if lane.variable else 'h599.json'))['state']
        exact(parent['maps']['prefix'],[[i,row] for i,row in enumerate(chain)],'query prefix origins')
        state = parent['snapshot'][0]['state']
        for pool,node in frontiers.items():
            exact(node,dict(count=state[pool+'LeafCount'],frontier=state[pool+'Frontier'],
                            root=projection._display(state[pool+'Root'])),'query cut '+pool+' frontier')
        # Only V5–V7 suffixes are decoded here: Sprout is unchanged. Resolve
        # siblings from their own parent, never from probe order or a reply.
        known = {self.cut['blockHash']:(lane.activation-1,frontiers)}
        pending = [bytes.fromhex(x) for x in boot['probes']]
        origins = []
        while pending:
            deferred = []
            for raw in pending:
                previous = raw[4:36][::-1].hex()
                if previous not in known:
                    deferred.append(raw)
                    continue
                height,before = known[previous]
                block = sha256(sha256(raw[:1487]).digest()).digest()[::-1].hex()
                require(block not in known,'ambiguous candidate frontier')
                effects,leaves = _probe(raw,height+1,self)
                after = {'sprout':before['sprout']}
                for pool in trees.POOLS:
                    after[pool] = oracle.append(pool,before[pool],leaves[pool])
                known[block] = (height+1,after)
                roots = _roots(after)
                for pool,key in roots.items():
                    self.anchors[pool].add(key)
                pin = sha256(raw).hexdigest()
                self.probes[pin] = (previous,block,effects)
                self.probe_created.update(effects.created)
                self.probe_spent.update(effects.spent)
                origins.append(dict(rawSha256=pin,blockHash=block,parent=previous,height=height+1,
                                    parentFrontiersSha256=canonical_hash(before),commitmentsWire=leaves,roots=roots))
            require(len(deferred)<len(pending),'unresolved original candidate parent')
            pending = deferred
        self.outpoints = self.history.created.keys() | self.history.spent | self.probe_created | self.probe_spent
        self.digests = sorted(self.probes)
        keys = dict(outpoints=sorted(self.outpoints),anchors={p:sorted(v) for p,v in self.anchors.items()},
                    nullifiers={p:sorted(v) for p,v in self.nullifiers.items()})
        self.summary = dict(profileSha256=self.profile,prefixSha256=canonical_hash(chain),cut=self.cut,
                            probes=origins,domainSha256=canonical_hash(keys),outpoints=len(self.outpoints),
                            prefixSpent=len(self.history.spent),anchors={p:len(v) for p,v in self.anchors.items()},
                            nullifiers={p:len(v) for p,v in self.nullifiers.items()},scope='exact finite footprint')

    def check(self, reference):
        fp = reference['footprint']
        exact(fp['probeSha256'],self.digests,'probe original digests')
        exact(fp['unresolvedAnchorProbes'],[],'unresolved candidate anchor roots')
        for field,kind,expected in (('anchors','anchor',self.anchors),('nullifiers','nullifier',self.nullifiers)):
            require(type(fp[field]) is list and len(fp[field])==len(POOLS),kind+' pool inventory')
            for pool,answers in zip(POOLS,fp[field],strict=True):
                require(type(answers) is dict and answers.keys()==expected[pool],pool+' '+kind+' query domain')
        rows = fp['utxos']
        require(type(rows) is list and all(type(r['index']) is int and type(r['hash']) is str for r in rows),
                'invalid outpoint query')
        keys = {(r['hash'],r['index']) for r in rows}
        require(len(keys)==len(rows),'duplicate footprint outpoint')
        exact(keys,self.outpoints,'transparent query domain')
        # A query is fixed across all branches, but its physical value and
        # spend provenance follow only the actually installed prefix.
        created = self.history.created.copy()
        spent = self.history.spent.copy()
        tip = self.cut['blockHash']
        for link in reference['prefix'][self.cut['height']+1:]:
            parent,block,effects = self.probes[link['rawSha256']]
            exact([parent,block],[tip,link['blockHash']],'installed probe ancestry')
            tip = block
            created.update(effects.created)
            spent.update(effects.spent)
        exact(tip,reference['tip'],'query tip')
        for row in rows:
            key = row['hash'],row['index']
            exact([row['probeCreated'],row['probeSpent'],row['spent']],
                  [key in self.probe_created,key in self.probe_spent,key in spent],'query spend provenance')
            coin = created.get(key)
            genesis = coin is not None and coin['created']==0
            exact(row['expected'],None if genesis or key in spent else coin,'original physical outpoint')
            if row['expected'] is None:
                exact(row['exclusion'],'genesis' if genesis else None,'absent outpoint exclusion')


class _Compressions(trees.Trees):
    """Use previously retained answers first. Only the producer can fill gaps."""
    def __init__(self, seed, answers, executable):
        super().__init__(transcript=seed)
        self.used = dict.fromkeys(self._values)
        extra = trees._records(answers)
        require(self.used.keys().isdisjoint(extra),'duplicate query primitive')
        self._values.update(extra)
        self.executable = executable

    def _compress(self, pool, level, left, right):
        self.used['sapling' if pool=='sapling' else 'sinsemilla',level,left,right] = None
        return super()._compress(pool,level,left,right)


def derive(root, transcript, *, executable=None):
    """Reconsume or collect only primitive gaps, never run an evidence-supplied program."""
    path = root/SUPPLEMENT
    provider = load(root/'Proofs/Build.json')['programs']['native']
    if executable is not None:
        require(not path.exists(),'query supplement already exists')
        exact(identity.info(executable),provider,'query compression provider')
        answers = []
    else:
        supplement = load(path)
        answers = supplement['answers']
    plans = {}
    with _Compressions(transcript,answers,executable) as oracle:
        for lane in t.ALL:
            if lane.name not in t.UNPAIRED and lane.prefix not in plans:
                plans[lane.prefix] = Plan(root,lane,oracle)
        exact(list(oracle.used),list(oracle._values),'unused or reordered query primitive')
    # The existing supplement was collected by the unmodified query owner.
    # Keep that immutable producer identity when consuming the retained file.
    legacy = dict(sha256='68bd466dcd08e77699ce6ae7d9c5767a7b2cce5aa30fbc591553a12077a39cd5',bytes=14252)
    collector = identity.info(Path(__file__).resolve())
    if executable is None and supplement['binding']['collector'] == legacy:
        collector = legacy
    binding = dict(provider=provider,build=identity.info(root/'Proofs/Build.json'),
                   retainedSha256=canonical_hash(transcript),collector=collector,
                   plans={k:canonical_hash(v.summary) for k,v in plans.items()},
                   scope='additional tree compressions only; not admission, proof verification or new state reads')
    if executable is not None:
        exact(identity.info(executable),provider,'changed query compression provider')
        answers = oracle.export()[len(transcript):]
        identity.dump(path,dict(binding=binding,answers=answers))
        print('Additional source-bound compression inputs:',len(answers))
    else:
        exact(supplement['binding'],binding,'query primitive provenance')
    return plans
