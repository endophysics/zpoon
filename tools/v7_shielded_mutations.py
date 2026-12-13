"""Compile altered Lean codecs; require the targeted observation and a surviving positive."""

from observations import identity
import v7_mutations as shared
from v7_mutations import Fault
from v7_shielded_reference import compare

COUPLED = 'coupled-orchard-cross'
NARROW = 'coupled-proof-u16'
FAULTS = (
    Fault('effect-anchor', 'effect-anchor', 'output-only', (
        ('Exec', 'return (⟨spends, outputs⟩, n)',
         'let (_, n) ← readBytes (if spends.isEmpty then 0 else 32) n\n  return (⟨spends, outputs⟩, n)'),)),
    Fault('output-anchor', 'output-anchor', 'spend-only', (
        ('Exec', 'if spends = 0 then .ok (none, c) else do', 'if spends < 0 then .ok (none, c) else do'),)),
    Fault('empty-pair', 'empty-sapling', 'output-only', (
        ('Spec', 'def Present (e : Effects) := 0 < e.cost', 'def Present (e : Effects) := 0 ≤ e.cost'),)),
    Fault('fixed-signature', 'spend-only', 'output-only', (
        ('Exec', 'readSeries 66 spends readRecord q',
         'readSeries 64 spends (fun c => do\n    let (b, n) ← readBytes 64 c\n'
         '    return (⟨⟨c.position,c.position⟩, b⟩, n)) q'),)),
    Fault('normalize-info', 'unknown-info', 'spend-only', (
        ('Sites', 'u.record.variant u.owner.authCursor.bytes',
         '(u.record.variant u.owner.authCursor.bytes).map (fun _ => (0 : UInt8))'),)),
    Fault('zero-extra', 'zero-extra', 'unknown-info', (
        ('Exec', 'if Wrapper r.info.length (r.variant c.bytes)', 'if 0 < r.info.length'),)),
    Fault('interleaved', 'interleaved', 'spend-only', (
        ('Exec', 'let (spendProofs, q) ← readSeries 192 spends (readBytes 192) p\n'
         '  let (spendSigs, r) ← readSeries 66 spends readRecord q',
         'let (pairs, r) ← readSeries 258 spends (fun c => do\n'
         '    let (proof, q) ← readBytes 192 c\n    let (sig, n) ← readRecord q\n'
         '    return ((proof, sig), n)) p\n  let (spendProofs, spendSigs) := pairs.unzip'),)),
    Fault('ordinal', 'all-pools', 'orchard-one', (
        ('Projection', 'let o : Owner :=', 'if effect.1 != auth.1 then throw (.missingCounterpart t)\n      let o : Owner :='),)),
    Fault('foreign-auth', 'distinct', 'orchard-one', (
        ('Projection', 'match j.effect, j.auth with', 'match j.effect, (if t = 4 then (v.join 3).auth else j.auth) with'),)),
    Fault('foreign-count', 'all-pools', 'distinct', (
        ('Exec', 'def decode (pool : Pool)', 'def decode (borrow : Option Nat) (pool : Pool)'),
        ('Exec', 'readAuth e.actions.length', 'readAuth (borrow.getD e.actions.length)'),
        ('Projection', 'Protocol.decode .orchard', 'Protocol.decode none .orchard'),
        ('Projection', 'Protocol.decode .ironwood', 'Protocol.decode (o.map fun x => protocolCost x.body) .ironwood'))),
    Fault('foreign-delta', 'twins', 'orchard-one', (
        ('Projection', '⟨v,effect,auth,j.delta⟩', '⟨v,effect,auth,if t = 4 then (v.join 3).delta else j.delta⟩'),)),
    Fault('filter-disabled', 'disabled', 'orchard-one', (
        ('Sites', '(x.body.effects.actions.zip x.body.auth.actionSigs)',
         'if !Protocol.enableSpends (x.body.effects.flags.getD 0) then [] else\n  (x.body.effects.actions.zip x.body.auth.actionSigs)'),)),
    Fault('deduplicate', 'disabled', 'distinct', (
        ('Sites', 'x.body.effects.actions.zip x.body.auth.actionSigs',
         '(x.body.effects.actions.foldl (fun xs a => if xs.any (fun b => a.cmx == b.cmx) then xs else xs ++ [a]) '
         '([] : List Zcash.Pools.Orchard.WireV5.Action.View)).zip x.body.auth.actionSigs'),)),
    Fault('short-prefix', 'trailing-auth', 'spend-only', (
        ('Exec', 'if n = {c with position := c.limit}', 'if n.position ≤ c.limit'),)),
    Fault('borrow-adjacent', 'short-auth-adjacent', 'orchard-one', (
        ('ProjectionSpec', 'Envelope.payloadCursor o.envelope o.auth.2',
         '\n  let c := Envelope.payloadCursor o.envelope o.auth.2\n  if o.key.typeId = 2 then {c with limit := c.limit + 1} else c'),)),
    Fault('short-proof', 'short-proof', 'orchard-one', (
        ('Exec', 'if a.proof.length = proofSize e.actions.length', 'if a.proof.length ≤ proofSize e.actions.length'),)),
    Fault('omit-ironwood', 'twins', 'orchard-one', (
        ('Projection', 'return ⟨v, s, o, i⟩', 'return ⟨v, s, o, i.filter (fun _ => false)⟩'),)),
    # The executable and source predicate share this local rule. Re-elaborate
    # the real equivalences; only the independent oracle distinguishes the drift.
    Fault(COUPLED, 'orchard-cross', 'ironwood-cross', (
        ('Spec', 'pool = .orchard → enableCrossAddress f = false',
         'pool = .orchard → enableCrossAddress f = false ∨ enableCrossAddress f = true'),)),
    Fault(NARROW, 'orchard-proof-28', 'orchard-proof-27', (
        ('Spec', '2720 + 2272 * actions', '(2720 + 2272 * actions) % 65536'),),
        ('ironwood-proof-27', 'ironwood-proof-28', 'orchard-proof-28-wrapped', 'ironwood-proof-28-wrapped')),
)


def assemble(parts, fault=None, *, prove=None):
    sources = parts.copy()
    if fault:
        for module, before, after in fault.edits:
            if sources[module].count(before) != 1:
                raise ValueError(f'{fault.name}: invalid mutant anchor: {module}')
            sources[module] = sources[module].replace(before, after)
    modules = ['Spec', 'Exec', 'Writer', 'ProjectionSpec', 'Projection', 'Assembly', 'Sites', 'Probe']
    if prove is None:
        prove = fault is None or fault.name in (COUPLED, NARROW)
    if prove:
        modules += ['ReaderProofs', 'ProjectionProofs']
    imports, body = set(), []
    for module in modules:
        for line in sources[module].splitlines():
            if line.startswith('import '):
                if not line.startswith('import Zcash.Transaction.V7.Shielded.'):
                    imports.add(line)
            else:
                body.append(line)
    if prove:
        body.extend(['open Zcash.Transaction.V7.Shielded', 'example := Sapling.decode_iff',
                     'example := Protocol.decode_iff', 'example := decodeWithBudget_iff'])
    return '\n'.join([*sorted(imports), *body, ''])


def narrow_outcome(row, actual):
    case, expected = row['id'], row['expected']
    if case == 'ironwood-proof-27':
        return 'pools' in expected and compare(expected, actual)
    typ = '3' if case.startswith('orchard-') else '4'
    refusal = {'error': 'proofSize', 'stage': 'shape', 'pool': typ}
    if not case.endswith('-wrapped'):
        return 'pools' in expected and compare(refusal, actual)
    if not compare(refusal, expected) or 'pools' not in actual:
        return False
    # A shorter, *well-framed* proof. All original signatures must remain;
    # neither a truncation nor an unrelated acceptance distinguishes the fault.
    pool = actual['pools'][int(typ) - 2]
    raw = row['request']['bytes']
    if (actual['reconstructed'] != raw or actual['stop'] != row['request']['limit'] or
            pool['type'] != typ or pool['status'] != 'projected' or len(pool['actions']) != 28 or
            pool['proofSize'][2] != 'fd2003' or len(pool['signatures']) != 28):
        return False
    start = int(pool['auth'][3][0]) + 35
    end = start + 800
    if pool['proof'] != [str(start), str(end), raw[2*start:2*end]]:
        return False
    for i, site in enumerate([*pool['signatures'], pool['binding']]):
        pos = end + 66 * i
        if (site['type'] != typ or site['role'] != ('binding' if i == 28 else 'action') or
                site['index'] != (None if i == 28 else str(i)) or
                site['record'] != [str(pos), str(pos+66)] or
                site['signature'][2] != raw[2*(pos+2):2*(pos+66)]):
            return False
    return end + 29 * 66 == len(raw) // 2


def intended(name, row, actual):
    if name == NARROW:
        return narrow_outcome(row, actual)
    expected = row['expected']
    if compare(expected, actual):
        return False
    errors = {'ordinal': ('2', 'pair', 'missingCounterpart'),
              'foreign-count': ('4', 'auth', 'trailingBytes'),
              'fixed-signature': ('2', 'auth', 'truncated')}
    if name in errors:
        pool, stage, error = errors[name]
        return compare({'pool': pool, 'stage': stage, 'error': error}, actual)
    if 'pools' not in actual or actual['stop'] != row['request']['limit']:
        return False
    s, o, i = actual['pools']
    encoded = actual['reconstructed']
    if name == 'effect-anchor':
        return s['anchor'] is not None and int(s['effect'][3][1]) - int(s['outputs'][-1][0][1]) == 32
    if name == 'output-anchor':
        return not s['spends'] and s['anchor'] is not None and encoded is None
    if name == 'empty-pair':
        return s['spends'] == s['outputs'] == [] and encoded is None
    if name == 'zero-extra':
        return s['signatures'][0]['info'][2] == '0001' and encoded is None
    if name == 'interleaved':
        return (s['spendProofs'][0][1] == s['signatures'][0]['record'][0] and
                s['signatures'][0]['record'][1] == s['spendProofs'][1][0] and encoded is not None)
    if name == 'short-prefix':
        return int(s['auth'][3][1]) == int(s['binding']['record'][1]) + 1
    if name == 'borrow-adjacent':
        return int(s['auth'][3][1]) + 1 == int(s['binding']['record'][1]) and o['status'] == 'projected'
    if name == 'short-proof':
        return len(o['proof'][2]) == 2 * 4991 and encoded is None
    if name == COUPLED:
        return o['enableCrossAddress'] is True and encoded == row['request']['bytes']
    original_s, original_o, original_i = expected['pools']
    if name == 'foreign-auth':
        return (o == original_o and i['effect'] == original_i['effect'] and
                all(i[key] == o[key] for key in ('auth', 'anchor', 'proof')) and
                [r['signature'] for r in i['signatures']] == [r['signature'] for r in o['signatures']] and
                i['binding']['signature'] == o['binding']['signature'])
    if name == 'omit-ironwood':
        return o == original_o and i == {'type': '4', 'variant': '0', 'status': 'opaque'} and encoded is None
    if encoded != expected['reconstructed']:
        return False
    if name == 'foreign-delta':
        return o == original_o and i == dict(original_i, balance=o['balance'], delta=o['delta'])
    if name == 'normalize-info':
        return s == dict(original_s, signatures=[dict(original_s['signatures'][0], sighashVariant='0', context='0000')],
                         binding=dict(original_s['binding'], sighashVariant='0', context=''))
    if name in ('filter-disabled', 'deduplicate'):
        return o == dict(original_o, signatures=original_o['signatures'][:int(name == 'deduplicate')])
    return False


def verify(required, planned, outcomes, checked, *, context):
    return shared.verify_suite(required, planned, outcomes, checked, context, FAULTS, sources(),
                               assemble, intended, 'shielded-')


def context_units(sites):
    """Construct the original and wrapping LE16 boundary experiments."""
    target = 'if i < 65536 then some (appendLE .empty 2 i) else none'
    if sites.count(target) != 1:
        raise ValueError('invalid context fault anchor')
    mutated = sites.replace(target, 'some (appendLE .empty 2 (i % 65536))')
    driver = '''
open Zcash.Transaction.V7.Shielded
#eval IO.println (context (some 0) (some 65535) == some ⟨#[255,255]⟩)
#eval IO.println (context (some 0) (some 65536) == none)
#eval IO.println (context (some 0) (some 65536) == some ⟨#[0,0]⟩)
'''
    return {'baseline': sites + driver, 'wrap': mutated + driver}


def challenge_context(root, output, cases, artifacts, lake, sites):
    """Probe the LE16 boundary directly, without inventing a codec count cap."""
    from qualification import run_process
    results = {}
    units = context_units(sites)
    for label, want in [('baseline', ['true', 'true', 'false']),
                        ('wrap', ['true', 'false', 'true'])]:
        unit = output / f'context-{label}.lean'
        unit.write_text(units[label])
        artifacts.append(identity(unit))
        transcript, _, _ = run_process(root / 'lean', output, f'context-{label}',
                                        [lake, 'env', 'lean', str(unit)], cases, timeout=30)
        results[label] = transcript.splitlines()
        if results[label] != want:
            raise ValueError(f'{label}: unexpected LE16 boundary result')
    return results


def sources():
    root = shared.proof.ROOT
    owner = root / 'lean/Zcash/Transaction/V7/Shielded'
    parts = {p.stem: p.read_text() for p in owner.glob('*.lean')}
    parts['Probe'] = (root / 'lean/Zcash/Runtime/WireV7/ShieldedProbe.lean').read_text()
    return parts


def run(context, checked, cases, artifacts, required):
    parts = sources()
    planned, challenges, _ = shared.execute(context, checked, cases, artifacts, required, FAULTS,
                                            parts, assemble, intended, 'shielded-')
    return (verify(required, planned, challenges, checked, context=context), challenges,
            challenge_context(shared.proof.ROOT, context.directory, cases, artifacts, context.lake, parts['Sites']))
