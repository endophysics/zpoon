"""Physical work of qualified NU8 prefixes, independent of the probed counters.

A probe labels the interval AFTER a milestone. A stopped instruction counts as
an advance; a terminal VM test does not. No native command is run by this file.
"""
from collections import Counter

from nu8_acceptance_stages import MILESTONES, coins, need, original_tx, projection, signing
from nu8_selection_scenarios import wire
from v7_legacy_reference import instructions
import v7_reference
import zip244_reference as v5
import zip229_reference as v6


def same(x, y, label):
    if type(x) is not type(y) or x != y:
        raise ValueError(f'{label}: got {str(x)[:120]}, expected {str(y)[:120]}')


def process_fields(*roles):
    return {role + key for role in roles for key in ('Processes', 'InputBytes', 'OutputBytes', 'ErrorBytes')}


def digest_fields(*families):
    return {f + key for f in families for key in ('Calls', 'Bytes', 'ExpectedBlocks')} | {f[0] + 'Blocks' if f != 'sha' else 'shaBlocks' for f in families}


# Units, replay and owner for each counter family. A counter outside its
# interval is an error, even if its sum across intervals would still be right.
SLICES = {'slices', 'sliceBytes'}
SCANS = SLICES | {'compactReads'}
VM = {'legacyCandidates', 'legacySteps', 'pqSteps', 'pqParses', 'spentVectors'}
BLAKE = digest_fields('b256')
SHA = digest_fields('sha')
STAGES = {
    'attempt': set(),
    'admitted': SCANS | SHA | BLAKE | set('transactionReads frameReads envelopeReads bundleReads deltaReads '
        'parentVisits spendVisits creationVisits rowVisits signPlans cachedSignatures suffixBuilds spentVectors'.split()),
    'prepared': SCANS | SHA | digest_fields('bEquihash') | process_fields('header') |
        {'localEquihashChecks', 'anchorVisits', 'nullifierVisits'},
    'planned': SCANS | VM | BLAKE | digest_fields('s256', 'b512') | process_fields('pq', 'shielded', 'recovery') |
        set('collections scriptExchanges scriptInputBytes scriptOutputBytes shieldedJobs pqDriveIterations '
            'bonsaiVerifies bonsaiKeyBytes bonsaiMessageBytes bonsaiCtxBytes bonsaiSignatureBytes'.split()),
    'collected': SCANS | VM | BLAKE | digest_fields('b512'),
    'authorized': {'treeExchanges', 'treeInputBytes', 'treeOutputBytes'},
    'built': {'peakReads', 'peakWrites', 'compactReads'},
    'constructed': set(),
}
# (unit, owner, multiplicity, obligation) for the developer inventory. Bootstrap
# counters are separately scoped historical observations, not NU8 attempts.
OWNERS = {
    'framing': ('reads', 'Resources.Wire/Frame', 'wire + checked projection + inspect + reached walk', 'exact'),
    'maps': ('ordered visits', 'Resources.State', 'load/consume/install and first failure', 'exact'),
    'materialization': ('fields, extracts and returned bytes', 'Resources.Vector.materialized_bound', 'per reached pass', 'source ceiling and floor'),
    'hash': ('calls, input bytes, compression blocks', 'Resources.Hash', 'per occurrence, pair and signing use', 'exact'),
    'vm': ('advance, parse, driver and candidate iterations', 'Resources.Legacy/PQ', 'collection, replay, diagnosis, authorization', 'exact'),
    'bonsai': ('calls, bytes, blocks', 'Resources.Bonsai', 'per local trial', 'full successes + failed prefix'),
    'provider': ('processes, exchanges, LF bytes', 'NU8Acceptance.collect', 'per request or mixed batch', 'exact'),
    'trees': ('requests and LF bytes', 'Resources.State/History', 'per channel, import and append', 'exact'),
    'observer': ('observations', 'NU8Prefix.observe', 'per materialized state', 'exact'),
    'controller': ('non-specialized calls', 'Acceptance.Retained', 'inlining dependent', 'observation only'),
}


def stage_schema(by_stage, stages):
    same(list(by_stage), ['attempt', *stages], 'reached stage inventory')
    for stage, c in by_stage.items():
        need(set(c) <= STAGES[stage], f'{stage} unexpected counters {set(c) - STAGES[stage]}')


def exact_counts(c, expected, scope):
    for k, v in expected.items():
        same(c[k], v, f'{scope} {k}')


def lengths(tree):
    yield len(tree['input']) // 2
    for child in tree['children']:
        yield from lengths(child)


def hash_schedule(c, family, messages, label):
    width = 64 if family == 'sha' else 128
    pad = 9 if family == 'sha' else 0
    blocks = sum(max(1, (m + pad + width - 1) // width) for m in messages)
    exact_counts(c, {family + 'Calls': len(messages), family + 'Bytes': sum(messages),
                     family + 'ExpectedBlocks': blocks}, label)


def raw_rows(raw):
    parsed = projection.block.expected({'id': 'resource', 'job': 1, 'sourceHex': raw.hex(), 'start': 0,
        'limit': len(raw), 'countBudget': len(raw) // 10, 'budget': 2000000, 'framingOnly': True})
    same(parsed['status'], 'ok', 'original framing')
    return parsed


def original_shapes(raw, occ, frames, q):
    for i, (tx, frame) in enumerate(zip(occ, frames, strict=True)):
        version, _, _, inputs, outputs, _ = frame
        body = original_tx(tx, i)
        if version == 7:
            request = coins._digest_request(q, body, 'roots')
            root = signing.expected(request)
            same(root['status'], 'ok', 'independent V7 root plan')
            env = v7_reference.observe(dict(body['source'], op='checked', queries=[],
                budget=dict.fromkeys(('entries', 'perMap', 'payload', 'totalPayload'), len(raw))))
            delta, effects, auths = (len(m['records']) for m in env['maps'])
            identity = [len(t['input']) // 2 for t in root['trace']]
            yield version, identity, [], delta, effects + auths
        else:
            lib = v5 if version == 5 else v6
            obj = lib.parse(bytes.fromhex(tx['rawHex']))
            yield version, list(lengths(lib.txid_tree(obj))), list(lengths(lib.authorization_tree(obj))), 0, 0


def prefix_inventory(frames, entries):
    # Use outpoints rather than a failure reason or observed number of visits.
    live = {(projection._display(x['hash']), x['index']) for x in entries}
    spent = made = 0
    for i, (_, txid, _, inputs, outputs, _) in enumerate(frames):
        for h, n, _ in inputs:
            spent += 1
            if (h, n) not in live:
                return i + 1, spent, made, False
            live.remove((h, n))
        made += len(outputs)
        live.update((txid, j) for j, x in enumerate(outputs) if coins._eligible(x))
    return len(frames), spent, made, True


def fields(stage, c, size, minimum, min_bytes, *, compact=0):
    # A pass over a disjoint field partition can visit at most B nonempty
    # fields. Reserve an adjacent empty field per length marker, for each of
    # the 32 decoding/projection/signing/observation passes. This bounds both
    # members of the pair without using the observed count to select a cap.
    limit = 64 * size
    need(minimum <= c['slices'] <= limit, stage + ' slices outside source interval')
    need(min_bytes <= c['sliceBytes'] <= size * min(c['slices'], limit), stage + ' sliceBytes outside source interval')
    need(compact <= c['compactReads'] <= limit, stage + ' compactReads outside source interval')


def pool_prefix(occ, frames, parent):
    anchors = 0
    keys = {p: [] for p in projection.POOLS}
    for tx, frame in zip(occ, frames, strict=True):
        if frame[0] == 7:
            source = projection._source(bytes.fromhex(tx['rawHex']))
            pools = projection.shielded.observe({**source, 'budget': dict.fromkeys(
                ('perMap', 'entries', 'payload', 'totalPayload', 'items'), '2000000')})['pools']
            items = {p: projection._modern_event(x) for p, x in zip(projection.POOLS, pools, strict=True)}
        else:
            items = projection._legacy_events(frame[-1], frame[0])
        for p, item in items.items():
            anchors += item['anchor'] is not None
            keys[p].extend(projection._display(x) for x in item['nullifiers'])
    visited = 0
    for pool in projection.POOLS:
        seen = set(parent['nullifiers'][pool])
        for key in keys[pool]:
            visited += 1
            if key in seen:
                return anchors, visited, True
            seen.add(key)
    return anchors, visited, False


def admission(raw, a, by_stage, parent, baseline, *, header_valid, occ=None, frames=None, shapes=None):
    size = len(raw)
    stage_schema(by_stage, a['stages'])
    visits = by_stage['admitted']
    reason = a.get('reason')
    # Early returns are still charged. The extra SHA in an unscoped result
    # identifies earlySource; it occurs in the last interval, not at framing.
    short = reason in ('wire', 'sigops')
    q = {'id': 'prefix', 'epoch': str(projection.BRANCH), 'job': str(a['generation']), 'budget': '2000000'}
    if occ is None:
        if reason == 'wire':
            need(raw[1487:1490] == b'\xfd\x01\x00', 'noncanonical count position')
            occ, frames = [], []
        else:
            occ = raw_rows(raw)['occurrences']
            frames = [coins._frame(q, original_tx(tx, i)) for i, tx in enumerate(occ)]
    n = len(occ)
    same(visits['transactionReads'], n, 'original admitted transactionReads')
    if short:
        walked = spent = made = 0
        complete = False
    else:
        walked, spent, made, complete = prefix_inventory(frames, parent['entries'])
        same(not complete, reason == 'missing', 'ordered missing-spend prefix')
    modern = sum(frame[0] == 7 for frame in frames) if complete else 0
    # Block projection computes root+auth, frame inspection and inventory
    # each compute identity (both roots on V7). Cached signing only adds the
    # spent sources and the selected suffixes. Padded auth pairs cost 64 B.
    messages = [64] * ((1 << (n - 1).bit_length()) - 1) if n and not short else []
    envelopes = bundles = deltas = sites = 0
    if complete and shapes is None and modern:
        _, projected, _, _ = projection._project_transactions(parent['entries'], {'occurrences': occ}, a['height'])
    for i, (version, root, auth, delta, bundle) in enumerate(original_shapes(raw, occ, frames, q)):
        if short:
            continue
        messages += root * (2 + int(i < walked)) + auth
        if version != 7:
            continue
        passes = 3 + int(i < walked)
        envelopes += passes
        deltas += passes * delta
        bundles += passes * bundle
        if complete:
            if shapes is None:
                signed = signing.expected(coins._digest_request(q, original_tx(occ[i], i), 'all', projected[i][1]))
                lengths_all = [len(t['input']) // 2 for t in signed['trace']]
                selected = len(signed['sites'])
            else:
                lengths_all = [s for _, s in shapes[i]['messages']]
                selected = shapes[i]['sites']
            same(lengths_all[:len(root)], root, 'cached roots')
            same(len(lengths_all), len(root) + 3 + selected, 'selected signing suffixes')
            messages.extend(lengths_all[len(root):])
            sites += selected
    repeated = 2 if baseline else 1
    exact_counts(visits, dict(frameReads=0 if short else n + walked, envelopeReads=envelopes,
        bundleReads=bundles, deltaReads=deltas, parentVisits=0 if short else len(parent['entries']),
        rowVisits=walked, spendVisits=spent, creationVisits=made, cachedSignatures=modern,
        spentVectors=repeated * modern, signPlans=repeated * modern, suffixBuilds=repeated * sites), 'admitted')
    hash_schedule(visits, 'b256', messages, 'admitted roots and signing')
    level = n
    sha = [] if short else [size, 1487, 32]
    while level > 1 and not short:
        level = (level + 1) // 2
        sha.extend([64, 32] * level)
    if 'earlySource' in a and 'prepared' not in by_stage:
        sha.append(size)
    hash_schedule(visits, 'sha', sha, 'admitted source and tree')
    if reason == 'wire':
        exact_counts(visits, dict(slices=0, sliceBytes=0, compactReads=2), 'truncated before loop')
    else:
        fields('admitted', visits, size, n, n if short else 1487, compact=2 + envelopes * 3)
    if 'prepared' not in by_stage:
        return
    prepared = by_stage['prepared']
    hash_schedule(prepared, 'sha', [size] if 'earlySource' in a else [], 'early fingerprint')
    anchors, fresh, duplicate = pool_prefix(occ, frames, parent) if header_valid else (0, 0, False)
    same(duplicate, 'duplicate' in (reason or ''), 'first repeated nullifier')
    exact_counts(prepared, dict(anchorVisits=anchors, nullifierVisits=fresh), 'prepared')
    # Header projection, plus the original-byte request even on a false reply.
    header_reads = 1 + int(header_valid is not None)
    local = 'localEquihash' in a
    # In the additional exact parse the solution framing is read once;
    # only the fixed prefix and solution are materialized for verification.
    if local:
        same(prepared['compactReads'], 1, 'local exact header framing')
    fields('prepared', prepared, size, header_reads + 2 * local,
           1487 * header_reads + (140 + 1344) * local)
    for name in ('planned', 'collected'):
        if name in by_stage:
            c = by_stage[name]
            same(c['spentVectors'], (2 if name == 'planned' else 1) * modern, name + ' spentVectors')
            fields(name, c, size, n, 1, compact=n - modern)
    if 'built' in by_stage:
        same(by_stage['built']['compactReads'], 5 * parent['snapshot']['history']['leafCount'].bit_count(), 'MMR peak fields')


def steps(script):
    return sum(1 for _ in instructions(bytes.fromhex(script)))


def vm_schedule(by_stage, legacy, old, pq):
    # The qualified legacy corpus either finishes both programs or fails
    # falseTop at the end of lock. Reject an unmodelled branch, never extend
    # the loop past an earlier failed instruction.
    for r in [*legacy, *old]:
        need(r['outcome'] in ('ok', 'falseTop') and not (len(r['lock']) == 46 and
            r['lock'].startswith('a914') and r['lock'].endswith('87')), 'legacy VM prefix outside measured domain')
    def work(jobs):
        return Counter(legacySteps=sum(steps(r['unlock']) + steps(r['lock']) for r in jobs),
            legacyCandidates=sum(e['kind'] == 'attempt' for r in jobs for e in r['events']))
    modern = work(legacy)
    prior = work(old)
    modern_ok = all(j['outcome'] == 'ok' for j in [*legacy, *pq])
    planned = modern + modern + prior
    if modern_ok:
        planned.update(prior)
    planned.update(collections=1, pqParses=2 * len(pq), pqDriveIterations=sum(1 + len(r['events']) for r in pq))
    replay = modern + prior
    replay.update(pqParses=len(pq))
    for r in pq:
        failure = r['failure']
        stop = failure['pc'] if failure else None
        executed = sum(1 for pc, *_ in instructions(bytes.fromhex(r['body'])) if stop is None or pc <= stop)
        # drive, Policy.finish, then on failure diagnose's replay and
        # diagnoseLoop. No final authorization is attempted on that path.
        planned['pqSteps'] += executed * (4 if failure else 2)
        replay['pqSteps'] += executed
    for name, demand in [('planned', planned), ('collected', replay)]:
        if name in by_stage:
            c = by_stage[name]
            same(c['legacyCandidates'], demand['legacyCandidates'], name + ' legacy candidate visits')
            exact_counts(c, {k: demand[k] for k in ('legacySteps', 'pqSteps', 'pqParses', 'collections', 'pqDriveIterations')}, name)


def script_lines(a, legacy, old):
    generation = a['generation']
    for items, historical in ((legacy, False), (old, True)):
        for j in items:
            for i, event in enumerate(j['events']):
                if event['kind'] == 'attempt':
                    continue
                if historical:
                    context = dict(source=a['scope'], job=generation, transaction=j['transaction'],
                        version=j['version'], branch=projection.BRANCH, input=j['input'], ordinal=i)
                else:
                    context = dict(id=a['resolution']['id'], job=str(generation), occurrence=j['occurrence'],
                        index=j['index'], event=i, message=j['message'])
                key, blank = ('output', '') if event['kind'] == 'hash' else ('result', False)
                request = dict(kind='event', context=context, event={**event, key: blank})
                yield [request], [dict(request=request, result=event[key])]


def script_io(c, a, legacy, old):
    exchanges = list(script_lines(a, legacy, old))
    exact_counts(c, dict(scriptExchanges=len(exchanges), scriptInputBytes=sum(len(wire(q)) for q, _ in exchanges),
        scriptOutputBytes=sum(len(wire(r)) for _, r in exchanges)), 'Script physical frames')
