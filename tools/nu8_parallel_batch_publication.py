#!/usr/bin/env python3
"""Capture/reconsume the opt-in NU8 publication and selection workers.

The `run` action uses freshly built workers and the supplied native actors.
`check` is offline, accepts a relocated packet and selected source, and never
runs archived binaries or accepts an archived result as a worker input.
"""
from __future__ import annotations

import argparse
from contextlib import ExitStack
from dataclasses import dataclass
from hashlib import file_digest, sha256
from itertools import chain, zip_longest
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from bonsai_session import Session
from nu8_reports import array, canonical_sha, captured, iter_wire
from report_transport import cause_schema


ROOT = Path(__file__).resolve().parents[1]
FORMAT = 'nu8-spend-batch-publication-v2'
LOCK = 'crates/bonsai-native/Cargo.lock'
SUFFIX = 'fixtures/nu8-acceptance/suffix.json'
PROFILE = 'fixtures/nu8-acceptance/configured-regtest-nu8-history.json'
CHECKER = 'tools/nu8_parallel_batch_publication.py'
SOURCE_FILES = (CHECKER, SUFFIX, PROFILE, LOCK, 'lean/lean-toolchain', 'lean/lakefile.toml',
                'lean/lake-manifest.json', 'toolchains.lock.toml',
                'lean/Zcash/Runtime/NU8Acceptance.lean', 'lean/Zcash/Runtime/NU8Selection.lean',
                'lean/Zcash/Runtime/NU8BatchOwner.lean', 'lean/Zcash/Runtime/NU8BatchWire.lean',
                'tools/nu8_header_provider.py', 'tools/nu8_recovery_exchange.py',
                'tools/nu8_transport_exchange.py')
STREAM_FILES = ('tools/bonsai_session.py', 'tools/nu8_reports.py', 'lean/Zcash/Runtime/NU8Report.lean')
SHARED_STREAM_FILES = ('tools/report_transport.py', 'lean/Zcash/Runtime/Report.lean',
                       'lean/Zcash/Runtime/ReportProducer.lean',
                       'lean/Zcash/Runtime/Historical/BranchReport.lean')


def stream_sources(source):
    if not (source / STREAM_FILES[-1]).is_file():
        return ()
    if (source / 'lean/Zcash/Runtime/Report.lean').is_file():
        return STREAM_FILES + SHARED_STREAM_FILES
    return STREAM_FILES


PINNED_ACTORS = {
    'sha': 'd99c805afda044758e3eaf5ccc985c2488145f516a22a91dc1776b16833994ea',
    'blake': '6f12f96cdcb2010d27f041f8ce4f8ef789332e7def2ba29f80651137ac8e8bdf',
    'native': '883e662fbeeec11721462e8aec87f13278e1416940b7b9406d8e57dda4a52420',
    'pq': 'e0899378b5ed7a61a2e9b3d8188385b794a23893059bbdc7d08ca367379de492',
    'shielded': '412dfe8bc8dee0a089cd748c7a38f0aa1a9106c4681271350518ca58b393057e',
}
ACTOR_NAMES = dict(acceptance='nu8_acceptance', selection='nu8_selection', sha='sha256-batch',
                   blake='blake2b256-batch', native='historical-canopy-reference',
                   pq='bonsai-native', shielded='shielded-native')
PINS = {
    'legacy/profile.json': 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e',
    'legacy/initialize.jsonl': '1f5cbda8e0e0e43d425578c078ba265feb8056af09dfa33e4c578c3300b1ec76',
    'legacy/advance.jsonl': 'd8121dfeb72beff4de4cf244e25e7039e1ae07aff373b5f1ce13a230f378a65f',
    'legacy/h600.raw': '9f19a2f41112f040a6ae4420fffb78b8c5b5af8e45f0394837581074bfd15735',
    'legacy/h601.raw': 'f6f2124ecd4e811599414650685cef2cdce518b0bf8ad5f24034bfba4eba19cc',
    'legacy/h601-invalid-member.raw': 'a8e4c2ef812c8e40127a74ef3a42e7f0cde50ee0900bd7f003000ba669562c41',
    'legacy/h601-malformed-member.raw': '57b737652f57de2fa17e7671790dba6a156937be28c5edb0c67aca007ab6428e',
    'legacy/h601-double-member.raw': 'f652fea7ba5480c94ea743909391cfbdb895fade4245218b021982f8e2577767',
    'legacy/controls.json': '8c5578081a9a2c4c12e63115ace1f2ba7664754b3a794556fce15f0a96cba0d3',
    'legacy/h602.raw': '3e8d4f9c5aeed5f01a10b10e3931517aa30db9f12139cbc619f05edd98de69bb',
    'legacy/h600-competing.raw': '5a11d2dd2e6510fed2a6063f81a585b5198d5d797f297cd63d26ff0cd8777feb',
    'legacy/h602-wrong-subsidy.raw': '6b7163908d3b5ebf06c79d545275167a0b89f5a00cb53af8f33911b20c559dc6',
    'fork/profile.json': 'f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7',
    'fork/initialize.jsonl': '593bee63dce9fc7066da480cdbaa105663ea7026dbed6e28a5ae3d3a8dd95bf1',
    'fork/advance.jsonl': 'f5ab08facb46c43957290299550098dceeb233d5a6b1194e6e8ff7615c90861d',
    'fork/light.jsonl': 'cbfaa63edfe2dcfb9acbd3a56ea7bfba507ec106d0558c79b15f621bc9dc8729',
    'fork/heavy.jsonl': '17e9d112f657b4c4fa08bc1f97f2e0ece0a463afaafca81dab9b01d2c2bbe88d',
    'fork/live-h600.raw': 'ebbffd0b2b58c276e4bd03f29abda06e1928629ec856b72eb696a996db739107',
    'fork/live-h601.raw': '5f8ff662677d5bf4665d667040ad04020c148d4002db1321f412bca8e83ce4fb',
    'fork/live-h602.raw': 'e22957a3c8463e225b53e423e89fa1f4e669963def102f3e51632e63047a343c',
    'fork/heavy600.raw': 'da601a38bcd3ea9c27f11cafdaed0ef4eea89db95ce146880a194045150e5780',
}
# Prior authentic original-byte readback: V7 transaction occurrence 3, Ironwood
# variant 0. Fix the two original site messages independently of this worker.
H601_ACTIONS = (
    (10979, 'c41d9984e29085892ba582b0c97c2da235ebe322f8d1c6868dc43f4bda2cbab0',
     '4f5ca5d8e953fe6a97386e09e512d22e00d613d91301054126f93e3e9565ef96'),
    (11045, 'd81216fece019f3f26e3094be245ea51ad15493b170a04683e2408ca2e13402f',
     'b704476434788aa3397446ac1cc6292eabd7705813a09b672e16170d19e141c2'),
)
H602_ACTIONS = (
    (10535, '9c80bbb843c6a830ab64a3fd5972df2b7be1ccea48961d3218627faa590f34a0',
     'a1dafb2846e5982f7c55acb026febc3c588b192700546a9c724d6760c49152ac'),
    (10601, '18d84588393082564c0fbccb3067fd69d2bf41e11e1b669831034be9d9c0bd0f',
     '0daae568cf39afe87113ef5ca576950f3d715342daf1ea698ffc5cb80d15a7ae'),
)
STATE_SEALS = {
    # Full consensus observations from independently qualified original
    # transactions, from the transition-queries Campaign, never worker inputs.
    ('legacy', 'root'): '9e160c6e5dbcfc4ea128d75bf903f6250ad70a479e49611509205db0ac9ce958',
    ('legacy', 'h600'): '3aafcfd52a70493884b260fd0b965461add175785380de9a780c8166948a56a4',
    ('legacy', 'h601'): '8e4b73f756063d740662b6366e59094d062e90f1bb2bb3654a10626a3943cffa',
    ('legacy', 'h602'): '2dec4cc9366e0638e7d1231e4553513739c88998553b209380a513130d3c213d',
    ('legacy', 'h600-competing'): 'acccea3d5e1f11ed401722f4ab6ee53b6549440b353099446a67d82d6e16dbc9',
    ('fork', 'live-h602'): '73ca9b9d3a6c8c641578d038c2cd60d75fe2f9ad8f23a17871103de3cafd4e4a',
    ('fork', 'heavy600'): 'e0886ed2289a8c251e47d96efc4f03438941cbee8d4de24eef0000ed4d752584',
}

CAP = 'SpendAuth batch attempt cap'
AUDIT_QUOTA = 'SpendAuth strict audit quota'
FALLBACK_QUOTA = 'SpendAuth batch fallback quota'
RECOVERY_ERROR = 'recovery error'
RECOVERY_CONTROL = 'controlled-h602-recovery-refusal'
RECOVERY_CONTROL_FILE = 'recovery-control.json'
RECOVERY_REFUSAL = {'error': RECOVERY_CONTROL}
FINAL_STAGES = ['admitted', 'prepared', 'planned', 'collected', 'authorized', 'built', 'constructed']


def require(ok, label):
    if not ok:
        raise ValueError(label)


def wire(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def equal(actual, expected, label):
    require(all(a == b for a, b in zip_longest(iter_wire(actual), iter_wire(expected))), label)


def unique(items):
    result = dict(items)
    require(len(items) == len(result), 'duplicate JSON key')
    return result


def nonfinite(value):
    raise ValueError('nonfinite JSON value: ' + value)


def decode(blob):
    return json.loads(blob, object_pairs_hook=unique, parse_constant=nonfinite)


def seal(path):
    with path.open('rb') as stream:
        return {'bytes': path.stat().st_size, 'sha256': file_digest(stream, 'sha256').hexdigest()}


def hx(raw):
    return sha256(raw).hexdigest()


def hex_bytes(text, width):
    require(type(text) is str and len(text) == 2 * width, 'encoded byte extent')
    result = bytes.fromhex(text)
    require(result.hex() == text, 'noncanonical encoded bytes')
    return result


def word(raw, start):
    return int.from_bytes(raw[start:start + 4], 'little')


def header(raw):
    # The pinned fixture solution is Equihash (200,9).
    require(raw[140:143] == b'\xfd\x40\x05' and len(raw) > 1487, 'source header framing')
    return sha256(sha256(raw[:1487]).digest()).digest()[::-1].hex()


def work(raw):
    bits = word(raw, 104)
    exponent, mantissa = bits >> 24, bits & 0x7fffff
    target = (mantissa >> (8 * (3 - exponent)) if exponent <= 3
              else mantissa << (8 * (exponent - 3)))
    require(not bits & 0x800000 and 0 < target < (1 << 256), 'source nBits')
    return (1 << 256) // (target + 1)


@dataclass(frozen=True)
class Block:
    raw: bytes
    clock: int
    parent: str = ''
    historical_frame: dict | None = None

    def frame(self, *, candidate=False):
        if candidate and self.historical_frame is not None:
            return self.historical_frame
        return {'sourceHex': self.raw.hex(), 'receivedAt': self.clock}


def make_block(raw, parent):
    return Block(raw, word(raw, 100), parent)


def walk(path, start):
    with path.open('rb') as lines:
        for h, row in enumerate(map(decode, lines), start):
            require(row['op'] == 'advance' and row['generation'] == h - 1, 'source replay order')
            one, = row['blocks']
            yield h, Block(bytes.fromhex(one['request']['sourceHex']), one['receivedAt'], historical_frame=one)


def stage_inputs(out, source, prior, fork, controls):
    legacy = source / SUFFIX
    cases = {c['id']: c for c in decode(legacy.read_bytes())['cases']}
    for domain in ('legacy', 'fork'):
        (out / domain).mkdir(parents=True)
    for name in ('profile.json', 'initialize.jsonl', 'advance.jsonl', 'h600.raw'):
        shutil.copyfile(prior / 'v7-source' / name, out / 'legacy' / name)
    shutil.copyfile(prior / '01-runtime/observed/h601.raw', out / 'legacy/h601.raw')
    for name in ('controls.json', 'h601-invalid-member.raw', 'h601-malformed-member.raw', 'h601-double-member.raw'):
        shutil.copyfile(controls / name, out / 'legacy' / name)
    for name in ('h602', 'h600-competing', 'h602-wrong-subsidy'):
        (out / f'legacy/{name}.raw').write_bytes(bytes.fromhex(cases[name]['rawHex']))
    shutil.copyfile(source / PROFILE, out / 'fork/profile.json')
    shutil.copyfile(fork / 'LivePrefix/initialize.jsonl', out / 'fork/initialize.jsonl')
    with (fork / 'LivePrefix/advance.jsonl').open('rb') as light, \
            (out / 'fork/advance.jsonl').open('wb') as prefix, (out / 'fork/light.jsonl').open('wb') as tail:
        for i, line in enumerate(light):
            (prefix if i < 505 else tail).write(line)
    with (fork / 'Deployment/fork/advance.jsonl').open('rb') as heavy, (out / 'fork/heavy.jsonl').open('wb') as tail:
        for i, line in enumerate(heavy):
            if i >= 505:
                tail.write(line)
    for h in (600, 601, 602):
        name = f'live-h{h}.raw'
        shutil.copyfile(fork / 'MixedFixtures' / name, out / 'fork' / name)
    (out / 'fork/heavy600.raw').write_bytes(bytes.fromhex((fork / 'Deployment/fork/h600.hex').read_text()))


    prepare_fork(out, controls)


# The original deployment corpus predates typed Sprout/V4 details. Keep its
# raw blocks, receipt verdicts, jobs, clock and state oracle immutable. The
# pre-NU5 authority uses the same applicability rule as nu8_funded_prefix;
# seven later native calls were refreshed against the live deployment.
FORK_QUERIES = {'requests.jsonl': 'fd6a71c5f6cea6cc071d7c4faf964b3730618fa41311e355247e05f373423d34',
                'replies.jsonl': '32370c17c87da6a8fa90c0ec3840fbe94653425f3c451d9fc588f8cb217a6121'}


def early_rules(path):
    consensus = decode(path.read_bytes())['consensus']
    consensus['activations'].pop('nu8', None)
    consensus.pop('nu7')
    streams = consensus['subsidy']['fundingStreams']
    consensus['subsidy']['fundingStreams'] = [s for s in streams if s['startHeight'] < 108]
    return consensus


def fork_replay(inputs):
    legacy, fork = inputs / 'legacy', inputs / 'fork'
    equal(early_rules(legacy / 'profile.json'), early_rules(fork / 'profile.json'), 'pre-NU5 deployment semantics')
    for name, digest in FORK_QUERIES.items():
        equal(seal(fork / name)['sha256'], digest, 'fresh historical authorization exchange')
    sent, received = (iter(map(decode, (fork / name).read_bytes().splitlines())) for name in FORK_QUERIES)

    def exchange(command, **request):
        equal(next(sent), dict(schemaVersion=2, command=command, **request), 'fork refresh request')
        got = next(received)
        equal(got['outcome'], 'closed' if command == 'close' else 'ok', 'fork refresh response')
        return got

    pin = PINS['fork/profile.json']
    equal(exchange('hello')['profileSha256'], pin, 'fork refresh profile')
    fields = {2: 'sproutSignature', 5: 'sproutProof', 6: 'saplingV4Authorization'}
    with (legacy / 'advance.jsonl').open('rb') as prior, (fork / 'advance.jsonl').open('rb') as original:
        for h, row in enumerate(map(decode, original), 1):
            frame, = row['blocks']
            old = frame['finalize']['receipts']
            selected = [r for r in old if r['job']['kind'] in fields and 'saplingAuthorization' not in r]
            if h < 108:
                base, = decode(next(prior))['blocks']
                equal(frame['request']['sourceHex'], base['request']['sourceHex'], 'pre-NU5 original block')
                jobs = [r['job'] for r in base['finalize']['receipts']]
                require(all(j['profileSha256'] == PINS['legacy/profile.json'] for j in jobs), 'original job profile')
                equal([r['job'] for r in old], [dict(j, profileSha256=pin) for j in jobs], 'pre-NU5 job schedule')
                fresh = [dict(r, job=dict(r['job'], profileSha256=pin)) for r in base['finalize']['receipts']
                         if r['job']['kind'] in fields]
            elif selected:
                raw = frame['request']['sourceHex']
                block = exchange('project', rawBlock=raw)['block']
                equal(block['rawSha256'], hx(bytes.fromhex(raw)), 'refreshed source')
                fresh = exchange('execute', jobs=[r['job'] for r in selected])['receipts']
            else:
                fresh = []
            for previous, latest in zip(selected, fresh, strict=True):
                key = fields[previous['job']['kind']]
                extra = latest.pop(key)
                equal(latest, previous, f'H{h}: changed historical verdict or context')
                previous[key] = extra
            yield wire(row)
    exchange('close')
    require(next(sent, None) is None and next(received, None) is None, 'unassociated fork exchanges')


def prepare_fork(inputs, controls):
    for name in FORK_QUERIES:
        shutil.copyfile(controls / 'fork-inputs' / name, inputs / 'fork' / name)
    with (inputs / 'fork/replay.jsonl').open('xb') as replay:
        replay.writelines(fork_replay(inputs))


def objects(inputs, domain):
    path = inputs / domain
    co = decode((path / 'profile.json').read_bytes())['consensus']
    init = decode((path / 'initialize.jsonl').read_bytes())
    equal(init['consensus'], co, domain + ' deployment')
    equal(init['profileSha256'], PINS[domain + '/profile.json'], domain + ' genesis seal')
    if domain == 'legacy':
        require(co['activations'].get('nu8') is None, 'expected explicit legacy activation overlay')
        co['activations']['nu8'] = 600
    equal(co['activations']['nu8'], 600, 'H600 activation')
    genesis = bytes.fromhex(co['genesis']['rawHex'])
    prefix = []
    total = 0
    for h, block in chain([(0, Block(genesis, word(genesis, 100)))], walk(path / 'advance.jsonl', 1)):
        raw = block.raw
        bh = header(raw)
        if prefix:
            require(raw[4:36][::-1].hex() == prefix[-1][1]['blockHash'], 'original prefix ancestry')
        else:
            equal([bh, hx(raw)], [init['block']['hash'], init['block']['rawSha256']], 'genesis original')
        total += work(raw)
        prefix.append([h, {'height': h, 'blockHash': bh, 'rawSha256': hx(raw)}])
    root_height = 599 if domain == 'legacy' else 505
    equal(len(prefix), root_height + 1, 'replay extent')
    if domain == 'legacy':
        parents = {'h600': 'root', 'h601': 'h600', 'h602': 'h601',
                   'h600-competing': 'root', 'h602-wrong-subsidy': 'h601'}
    else:
        parents = {'live-h600': 'light599', 'live-h601': 'live-h600', 'live-h602': 'live-h601',
                   'heavy600': 'heavy599'}
    blocks = {name: make_block((path / f'{name}.raw').read_bytes(), parent) for name, parent in parents.items()}
    if domain == 'legacy':
        original = blocks['h601'].raw
        scalar = H601_ACTIONS[1][0] + 32
        for label, replacement, commitment in (
            ('invalid', bytes([original[scalar] ^ 1]) + original[scalar + 1:scalar + 32],
             'e5220539c0682c8a556ab6c78cf47a826dfa8ef74b65f4d8aeed8740491a660e'),
            ('double', bytes([original[scalar] ^ 1]) + original[scalar + 1:scalar + 32],
             '134e3abe3bae1f0323147c7163f078be9674420f9adb5c657da5fb236f9662b6'),
            ('malformed', b'\xff' * 32, '401046f03be2093d3e90abe092322200b3fcf8d5f690bba749909a6c8ea9749f'),
        ):
            raw = (path / f'h601-{label}-member.raw').read_bytes()
            # Original effects, TxID root, proof and unrelated signatures are
            # untouched. Auth commitment was rebuilt, then the header mined.
            body = bytearray(original[1487:])
            body[scalar - 1487:scalar + 32 - 1487] = replacement
            if label == 'double':
                body[H601_ACTIONS[0][0] + 32 - 1487] ^= 1
            require(raw[:68] == original[:68] and raw[100:108] == original[100:108] and
                    raw[68:100].hex() == commitment and
                    raw[1487:] == body, label + ' re-mined Action control')
            blocks[label] = make_block(raw, 'h600')
    else:
        for branch in ('light', 'heavy'):
            tail = list(walk(path / (branch + '.jsonl'), 506))
            equal(len(tail), 94, branch + ' original historical suffix extent')
            for h, block in tail:
                blocks[branch + str(h)] = Block(block.raw, block.clock, 'root' if h == 506 else branch + str(h - 1),
                                               block.historical_frame)
    derived = {'root': (len(prefix) - 1, total, prefix[-1][1]['blockHash'], prefix[-1][1]['rawSha256'])}

    def derive(name):
        if name not in derived:
            block = blocks[name]
            h, score, expect, _ = derive(block.parent)
            equal(block.raw[4:36][::-1].hex(), expect, name + ' original parent')
            derived[name] = (h + 1, score + work(block.raw), header(block.raw), hx(block.raw))
        return derived[name]

    for name in blocks:
        derive(name)
    return blocks, prefix, total, co, derived


@dataclass(frozen=True)
class Group:
    members: tuple[int, ...] = (0, 1)
    aggregate: bool = True
    prefix: int = 2
    individuals: tuple[bool, ...] | None = None


@dataclass(frozen=True)
class Attempt:
    name: str
    status: str = 'ok'
    reason: str = ''
    groups: tuple[Group, ...] = ()
    omitted: bool = False  # residual proof and Binding request in place of full SpendAuth
    code: str | None = None
    category: str = 'rejected'


@dataclass(frozen=True)
class Step:
    label: str
    op: str
    status: str
    active: str
    fields: dict
    attempts: tuple[Attempt, ...] = ()
    progress: int = 0
    observe: bool = True
    reason: str = ''


@dataclass(frozen=True)
class Lane:
    worker: str
    domain: str
    mode: str | None = None
    cap: int = 0
    width: int = 2
    quota: int = 2
    recovery_control: bool = False


LANES = {
    'serial': Lane('acceptance', 'legacy'),
    'mixed': Lane('acceptance', 'legacy', 'conditional', 8, recovery_control=True),
    'quota': Lane('acceptance', 'legacy', 'audit', 2, 1, 1),
    'zero': Lane('acceptance', 'legacy', 'conditional', 0),
    'strict-cap-initial': Lane('acceptance', 'legacy', 'audit', 1, 1, 2),
    'strict-cap-depleted': Lane('acceptance', 'legacy', 'audit', 3, 1, 2),
    'strict-cap-equal': Lane('acceptance', 'legacy', 'audit', 2, 1, 2),
    'selection': Lane('selection', 'legacy', 'conditional', 3),
    'fork': Lane('selection', 'fork', 'conditional', 3),
}


def attempt(name, *, status='ok', reason='', groups=(), omitted=False, code=None, category='rejected'):
    return Attempt(name, status, reason, groups, omitted or bool(groups), code, category)


def positive(name='h601', *, audit=False):
    return attempt(name, groups=(Group(individuals=(True, True) if audit else None),))


def switch(label, active, attempts=(), detach=0, status='ok', reason=''):
    progress = sum(a.status == 'ok' for a in attempts)
    return Step(label, 'switch', status, active,
                {'detach': detach, 'blocks': [a.name for a in attempts]}, tuple(attempts), progress, reason=reason)


def mode(label, name, active, *, selection=False):
    return Step(label, 'batchMode', 'checked' if selection else 'ok', active, {'mode': name})


def acceptance_script(name):
    h600, h601, h602 = map(attempt, ('h600', 'h601', 'h602'))
    if name == 'serial':
        yield switch('activation', 'h600', (h600,))
        yield switch('original-h601', 'h601', (h601,))
        yield switch('healthy-h602', 'h602', (h602,))
        yield switch('same-height-sibling', 'h600-competing', (attempt('h600-competing'),), 3)
    elif name == 'mixed':
        for label, size in (('invalid', 2), ('malformed', 1)):
            negative = attempt(label, status='rejected', reason='Ironwood SpendAuth Action 3:1',
                               code='local-action-spend',
                               groups=(Group(aggregate=False, prefix=size, individuals=(True, False)),))
            yield switch('reject-' + label, 'root', (h600, negative), status='rejected', reason=negative.reason)
        early = attempt('h602-wrong-subsidy', status='rejected', reason='funding', code='subsidy')
        yield switch('late-abort', 'root', (h600, positive(), early), status='rejected', reason=early.reason)
        yield switch('activation', 'h600', (h600,))
        yield switch('last-but-two-positive', 'h601', (positive(),))
        yield mode('instruction-is-not-promotion', 'audit', 'h601')
        yield switch('rechecked-strict', 'h601', (positive(audit=True),), 1)
        yield mode('opt-back-in', 'conditional', 'h601')
        recoverable = positive('h602')
        refused = attempt('h602', status='provider', reason=RECOVERY_ERROR,
                          code='provider', category='operational', groups=recoverable.groups)
        yield switch('conditional-recovery-refusal', 'h601', (refused,), status='provider', reason=RECOVERY_ERROR)
        yield switch('conditional-recovery-continuation', 'h602', (recoverable,))
        yield switch('last-slot-positive', 'h601', (positive(),), 2)
        spent = attempt('h601', status='operational', reason=CAP,
                        code='spend-auth-lifetime', category='quota', omitted=True)
        yield switch('exhausted-replacement', 'h601', (spent,), 1, status='operational', reason=CAP)
        yield mode('default-keeps-prior-risk', 'individual', 'h601')
        yield switch('healthy-after-exhaustion', 'h602', (h602,))
    elif name.startswith('strict-cap-'):
        strict = attempt('h601', groups=(Group((0,), prefix=1, individuals=(True,)),
                                         Group((1,), prefix=1, individuals=(True,))))
        refuse = attempt('h601', status='operational', reason=CAP,
                         code='spend-auth-lifetime', category='quota', omitted=True)
        yield switch('activation', 'h600', (h600,))
        if name != 'strict-cap-initial':
            yield switch('funded-two-chunk-audit', 'h601', (strict,))
        if name != 'strict-cap-equal':
            depleted = name == 'strict-cap-depleted'
            active = 'h601' if depleted else 'h600'
            yield switch('strict-cap-preflight-refusal', active, (refuse,), int(depleted),
                         status='operational', reason=CAP)
            yield mode('deterministic-continuation', 'individual', active)
            yield switch('healthy-after-cap-refusal', 'h601', (h601,), int(depleted))
    else:
        reason = AUDIT_QUOTA if name == 'quota' else CAP
        code = 'spend-auth-strict-audit' if name == 'quota' else 'spend-auth-lifetime'
        refuse = attempt('h601', status='operational', reason=reason, code=code, category='quota', omitted=True)
        yield switch('preflight-refusal', 'root', (h600, refuse), status='operational', reason=reason)
        if name == 'quota':
            yield mode('conditional-after-audit-refusal', 'conditional', 'root')
            # A funded rejection must not mask a later operational refusal.
            chunks = (Group((0,), False, 1, (False,)), Group((1,), False, 1))
            late = attempt('double', status='operational', reason=FALLBACK_QUOTA,
                           code='spend-auth-fallback', category='quota', groups=chunks)
            yield switch('late-fallback-refusal', 'root', (h600, late), status='operational', reason=late.reason)
        yield mode('deterministic-continuation', 'individual', 'root')
        yield switch('healthy-activation-and-spend', 'h601', (h600, h601))
        yield switch('healthy-sibling', 'h600-competing', (attempt('h600-competing'),), 2)


def selection_script(name):
    active = 'root'
    ranks = {'root': 0}

    def event(label, op, status='checked', *, observe=True, attempts=(), progress=0, **fields):
        return Step(label, op, status, active, fields, tuple(attempts), progress, observe)

    def admit(a, parent):
        rank = ranks[a.name] = len(ranks)
        yield event('receive-' + a.name, 'receive', 'pending', observe=False, parent=ranks[parent], notice=a.name)
        yield event('check-' + a.name, 'check', observe=False, attempts=(a,), rank=rank, block=a.name, budget=1)

    def plan(label):
        return event(label, 'plan')

    def publish(label, attempts, *, plan_label, status='published', budget=1024, stale_owner=None, stale_ticket=None):
        return event(label, 'publish', status, attempts=attempts, progress=len(attempts),
                     ticket=plan_label, budget=budget, stale_owner=stale_owner, stale_ticket=stale_ticket)

    limits = {'anchor': 'research', 'retainedFrom': 0, 'maxUndo': None}
    yield event('research', 'policy', limits=limits)
    if name == 'selection':
        h600, rival, h601 = attempt('h600'), attempt('h600-competing'), positive()
        yield from admit(rival, 'root')
        yield from admit(h600, 'root')
        yield plan('same-work-tie')
        active = rival.name
        yield publish('first-seen-sibling', (rival,), plan_label='same-work-tie')
        ranks['h601'] = len(ranks)
        yield event('receive-h601', 'receive', 'pending', observe=False, parent=ranks['h600'], notice='h601')
        yield event('foreign-on-h601-notice', 'check', 'stale', rank=ranks['h601'], block='invalid', budget=1)
        yield event('check-h601', 'check', observe=False, attempts=(h601,), rank=ranks['h601'], block='h601', budget=1)
        yield event('checked-spend-state', 'inspect', rank=ranks['h601'])
        yield plan('before-retirement')
        active = 'root'
        yield event('rollback-through-activation', 'detach', rank=0)
        yield publish('old-ticket-refused', (), plan_label='before-retirement', status='stale')
        yield plan('short-rebuild')
        yield publish('rebuild-blocked-after-activation', (h600,), plan_label='short-rebuild', status='blocked', budget=1)
        yield plan('fresh-rebuild')
        yield publish('owner-aba-refused', (), plan_label='fresh-rebuild', status='stale', stale_owner='short-rebuild')
        active = 'h601'
        yield publish('installed-spend-state', (h600, h601), plan_label='fresh-rebuild')
        yield mode('retained-conditional-on-audit-mode', 'audit', active, selection=True)
        yield plan('same-checked-edge')
        yield publish('no-relabel-no-redraw', (), plan_label='same-checked-edge')
        active = 'root'
        yield event('back-to-same-root', 'detach', rank=0)
        yield plan('reissue-in-audit-mode')
        active = 'h601'
        yield publish('audit-fresh-attempt', (h600, positive(audit=True)), plan_label='reissue-in-audit-mode')
    else:
        light = tuple(attempt(f'light{h}') for h in range(506, 600))
        heavy = tuple(attempt(f'heavy{h}') for h in range(506, 600))
        # These funded originals use a V6 Ironwood bundle. The shorter
        # greater-work scenario tests activation plus exclusion, not batching.
        l600, l601, l602 = map(attempt, ('live-h600', 'live-h601', 'live-h602'))
        h600 = attempt('heavy600')
        for branch, tail in ((light, (l600, l601, l602)), (heavy, (h600,))):
            parent = 'root'
            for a in (*branch, *tail):
                yield from admit(a, parent)
                parent = a.name
            yield event('inspect-' + parent, 'inspect', rank=ranks[parent])
            if branch == light:
                yield plan('only-longer-light')
                active = l602.name
                yield publish('longer-before-heavier-arrives', (*light, *tail), plan_label='only-longer-light')
        yield event('retain-from-506', 'policy', limits={**limits, 'retainedFrom': 506})
        yield plan('heavier-pruned')
        yield event('exact-shared-cut', 'policy', limits={**limits, 'retainedFrom': 505, 'maxUndo': 97})
        yield plan('shorter-more-work')
        # The historical suffix rebuilds privately, then the modern H600
        # validator refuses before its first operation at this budget.
        yield publish('interrupt-heavier-after-private-progress', heavy, plan_label='shorter-more-work',
                      status='blocked', budget=len(heavy))
        yield plan('replan-shorter-more-work')
        yield publish('retired-cross-activation-ticket', (), plan_label='replan-shorter-more-work',
                      status='stale', stale_ticket='shorter-more-work')
        active = h600.name
        yield publish('switch-across-activation', (*heavy, h600), plan_label='replan-shorter-more-work')
        active = 'heavy599'
        yield event('rollback-winner', 'detach', rank=ranks['heavy599'])
        yield plan('reapply-winner')
        active = h600.name
        yield publish('reapplied-winner', (h600,), plan_label='reapply-winner')


def steps(name):
    return selection_script(name) if LANES[name].worker == 'selection' else acceptance_script(name)


def invocation(lane, actors, sources):
    argv = ['@' + lane.worker]
    if lane.mode is not None:
        argv += ['--spend-batch', lane.mode, str(lane.cap), str(lane.width), str(lane.quota)]
    if lane.recovery_control:
        argv += ['--recovery-worker', '@recovery-control']
    if lane.domain == 'legacy':
        argv.append('--legacy-h600')
    argv += ['inputs/' + lane.domain + '/' + f for f in ('profile.json', 'initialize.jsonl', 'advance.jsonl')]
    if lane.domain == 'fork':
        argv[-1] = 'inputs/fork/replay.jsonl'
    argv += ['@sha', '@blake', '@native', '@pq', actors['pq']['sha256'], sources[LOCK]['sha256'], '@shielded']
    if lane.worker == 'selection':
        argv.append('599' if lane.domain == 'legacy' else '505')
    return argv


def request(step, lane, blocks, previous, history):
    fields = dict(step.fields)
    if lane.worker == 'selection':
        owner = previous['owner']
        if step.op in ('receive', 'check'):
            key = 'notice' if step.op == 'receive' else 'block'
            fields[key] = blocks[fields[key]].frame(candidate=step.op == 'check')
        if step.op == 'publish':
            old = fields.pop('stale_owner')
            if old:
                owner = history[old]['owner']
            ticket = fields.pop('stale_ticket') or fields['ticket']
            fields['ticket'] = history[ticket]['ticket']['owner']
        return wire(dict(fields, op=step.op, observe=step.observe, owner=owner))
    if step.op == 'switch':
        fields['blocks'] = [blocks[name].frame() for name in fields['blocks']]
        fields['detach'] = previous['issued'][:fields['detach']]
    return wire(dict(fields, op=step.op, session=previous['session'], generation=previous['generation']))


def run_recovery_control(actor, receipt):
    """Pass through the real native exchange; control only the first H602 reply."""
    sent = sys.stdin.buffer.read()
    request = decode(sent)
    equal([request['recovery'], request['rawSha256']], ['ironwood-v3', PINS['legacy/h602.raw']],
          'controlled original H602 recovery request')
    result = subprocess.run([actor], input=sent, stdout=subprocess.PIPE, check=True, timeout=30)
    delivered = result.stdout
    if not receipt.exists():
        original = decode(delivered)
        require(original['ok'] is True and
                len(request['actions']) == len(original['ironwoodRecovery']) == len(original['recoveredOutputs']) == 2,
                'controlled nonempty genuine H602 recovery')
        refused = wire(RECOVERY_REFUSAL)
        with receipt.open('xb') as stream:
            stream.write(wire(dict(control=RECOVERY_CONTROL, request=request,
                                   originalFrame=delivered.decode(), deliveredFrame=refused.decode())))
        delivered = refused
    sys.stdout.buffer.write(delivered)


def run_lane(out, name, source, paths, argv, inputs, timeout):
    out.mkdir()
    lane = LANES[name]
    blocks = inputs[0]
    with ExitStack() as stack:
        if lane.recovery_control:
            wrapper = Path(stack.enter_context(TemporaryDirectory())) / 'recovery-control'
            command = [sys.executable, '-B', str(Path(__file__).resolve()), '--recovery-control',
                       str(paths['shielded']), str(out / RECOVERY_CONTROL_FILE)]
            wrapper.write_text('#!/bin/sh\nexec ' + shlex.join(command) + '\n')
            wrapper.chmod(0o755)
            paths = {**paths, 'recovery-control': wrapper}
        launch = [str(paths[a[1:]]) if a.startswith('@') else str(out.parent.parent / a) if a.startswith('inputs/') else a
                  for a in argv]
        sent = stack.enter_context((out / 'requests.jsonl').open('xb'))
        worker = stack.enter_context(Session(
            launch, cwd=source, timeout=None, step_timeout=timeout, env={**os.environ, 'LEAN_NUM_THREADS': '1'},
            stdout_path=out / 'replies.jsonl', stderr_path=out / 'stderr.log'))
        latest = worker.receive()
        check_start(latest, lane, inputs)
        history = {}
        for step in steps(name):
            encoded = request(step, lane, blocks, latest, history)
            sent.write(encoded)
            sent.flush()
            latest = worker.exchange(encoded)
            require(latest.get('status') == step.status,
                    f'{name}/{step.label}: expected {step.status}, got {latest.get("status")}: '
                    f'{latest.get("reason", "")}; see {out}')
            # Only small owner/ticket data are needed to build later inputs.
            history[step.label] = {k: latest.get(k) for k in ('owner', 'ticket')}
        worker.finish()
    return {'argv': argv, 'exit': 0, 'files': lane_files(out, lane)}


def keys(obj, names, label):
    require(type(obj) is dict and obj.keys() == set(names.split()), label + ' fields')


def numbers(values):
    require(array(values) and all(type(x) is int and x >= 0 for x in values), 'natural array')
    return values


def dec(value):
    if type(value) is str and value.isascii() and value.isdecimal() and str(int(value)) == value:
        return int(value)
    require(type(value) is int and value >= 0, 'noncanonical natural')
    return value


def path_to(blocks, tip):
    ordered = []
    while tip != 'root':
        ordered.append(tip)
        tip = blocks[tip].parent
    return ordered[::-1]


def common(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return i
    return min(len(a), len(b))


def observe_history(inputs, name):
    blocks, prefix, total, _, derived = inputs
    if name == 'root':
        return len(prefix) - 1, total, prefix
    height, score, _, _ = derived[name]
    ext = []
    for key in path_to(blocks, name):
        h, _, blockid, fingerprint = derived[key]
        ext.append([h, {'height': h, 'blockHash': blockid, 'rawSha256': fingerprint}])
    return height, score, prefix + ext


# Independent transition-queries historical snapshots (H599 and the fork
# parent) and checked child states. Seal just the resolver's input projection,
# ordered as on the wire, so the detached reader need not carry another copy
# of the entire UTXO set. Never take an expected coin or balance from the
# candidate's claimed resolution without authenticating that projection.
FORK_H599_INPUT = '95288dc0b5b8e02c74c441ebaa4befa5d47fc68c397a452984b605cebd0a222e'
PARENT_SEALS = {
    'root': '6f074b2e6a3fb5417917e170849c28e8d12fd462e8c8513f4a541982869e6182',
    'h600': 'cf68430eb7f0aaa5291507e86cf729aa69db767ddce854e97053ae99748876d1',
    'h601': '31ecf914ec22a443aeb6e20a27c1d09bdd8cd72f5a42aea67f2f0c49e6187ac0',
    'light599': FORK_H599_INPUT,
    'heavy599': FORK_H599_INPUT,
    'live-h600': '0215d8bf7512c59af32d80c758d95751f91eb7b1551db04edcbf6950be1bfcb0',
    'live-h601': 'd00637d272af6d76c1b06a58a86d12a2d31227a11dcfe4745eced6e092147924',
}
FORK_STATE_SEALS = {
    'root': '0fa176e9ebbb759100e14bb1895ec6aacb1dd4bf05b20f4a68cce39275d006f3',
    'heavy599': 'db9e2aca3615dd7b9dbe20fdc60fadfa9567d374c7a57855ca786ba5c06a25a9',
    'live-h600': '5cdbf398b7c786b62269e12cee1340f261da71c5ff6e2b7d8fb81dc2597f5338',
    'live-h601': '6612cc60f849d26ba23837440c6fed7a5c6149e76176fd7f871f188d640fd95c',
}

# Ordered request/reply projections from the separate transition-queries
# tree qualification, with only four checked, run-dependent owner fields
# removed. H600 siblings do not append notes. The funded siblings have the
# same original H599 trees; live H601 also does not append notes.
LEGACY_SAPLING = '0ad9354727bc070dcea2402176b133dd6f5fff556bb333d0fab2c84cdfa490a1'
FORK_SAPLING = '1291848e36786fc842f45fedc74cf01740ba84b383c54fc74a64a8c61d74858d'
LEGACY_H600_ACTION = 'bdc06cae8db9df51530bee5248dd4f62cb380461c9baba2caa2a6f371e09f02f'
FORK_H600_ACTION = '002f9498dc1ce10455f73814fca472b0ba1ddff9cf383915623c848aa368f549'
CONSTRUCTION = {
    # Sapling trace, Action trace, independently reconstructed MMR root.
    'h600': (LEGACY_SAPLING, LEGACY_H600_ACTION, '2aab0b8aa762dcc6c4e2a13ce3c7c42697378ce44a4caec8901fd04ec840c6fd'),
    'h600-competing': (LEGACY_SAPLING, LEGACY_H600_ACTION,
                       'fe2dc6d79b01564b7232d680383c62e55f3d7a6fe2aa781d8a00d6f7bb09b82b'),
    'h601': (LEGACY_SAPLING, 'b1505d62068702fbd41d2228319148e3db4e38cf41c1cc1d78d477ed844f905c',
             '84f1379b932ffa4445890b068cc0dd3574ca0dff8efea6493c8b4c5fa65ed57a'),
    'h602': (LEGACY_SAPLING, 'dfd12c3f9372102ce1e15a1f5aeab6db909bd54c7b17a42b2caa3708f80f5352',
             '3255c5da0a7685ae12f8704dfde10553b1bb80ef010bf091ad77dd047147b7b8'),
    'live-h600': (FORK_SAPLING, FORK_H600_ACTION, 'c5f7c7523f5dcaf1bd9a5983d4121c2faffcc18e76e4a176e35d6fb0fb585192'),
    'live-h601': (FORK_SAPLING, FORK_H600_ACTION, 'c86368e67f1cec1c6ee37c8c665da6f5cb835aaa14c28dcda69f23af9b22b826'),
    'live-h602': (FORK_SAPLING, '8f1394c4cb315571511c0af45cc5770d43ee8da20fc7dd72af39081580d7a7e8',
                  'e86d0347676d3024684ff6ba0f7a6df01536df58cf17d94b9d2e65e66347acff'),
    'heavy600': (FORK_SAPLING, FORK_H600_ACTION, 'aa3e555ee483d07da4189068fa9c1b96cfc8739d9ad3585d58ce210a61d1b2c7'),
}


def state_check(state, lane, inputs, name, image_cache):
    keys(state, 'historical entries fdldf decision nu8Activation stop', name + ' complete state')
    old = state['historical']
    keys(old, 'snapshot modern maps profile headerWork nsmRaw saplingActive', name + ' historical projection')
    keys(old['maps'], 'prefix utxos sproutAnchors sproutNullifiers saplingAnchors saplingNullifiers '
         'orchardAnchors orchardNullifiers ironwoodAnchors ironwoodNullifiers', name + ' full maps')
    height, total, history = observe_history(inputs, name)
    summary = old['snapshot'][0]['state']
    equal([state['nu8Activation'], state['decision'], state['stop'], old['profile']['consensus'],
           old['profile']['profileSha256'], summary['height'], summary['tip'], summary['chainWork'],
           summary['nsmValueBalance'], old['maps']['prefix']],
          [600, 'decision:nu8-conformance-2026-12-21', None, inputs[3],
           PINS[lane.domain + '/profile.json'], height, history[-1][1]['blockHash'], str(total),
           old['nsmRaw'], history], name + ' deployed full original prefix')
    if height >= 600:
        equal([summary['history']['branchId'], summary['history']['leafCount']], [1122054290, height - 599],
              name + ' NU8 history reset')
    else:
        equal(state['fdldf'], 0, 'pre-activation second lockbox')
    stamp = canonical_sha(state)
    expected = STATE_SEALS.get((lane.domain, name))
    if expected is None and lane.domain == 'fork':
        expected = FORK_STATE_SEALS.get(name)
    if expected is not None:
        equal(stamp, expected, name + ' independently recorded whole state')
    equal(image_cache.setdefault(('state', lane.domain, name), stamp), stamp, name + ' rollback/replay whole state')
    return stamp


def check_start(row, lane, inputs):
    status = 'initialized' if lane.worker == 'acceptance' else 'checked'
    height = len(inputs[1]) - 1
    equal([row['status'], row['phase'], row['height'], row['progress'], row['issued'], row['attempts']],
          [status, 'historical', height, 0, [], []], 'startup replay result')
    if lane.worker == 'selection':
        equal(numbers(row['owner'])[1:], [height, 0], 'startup selection owner')
        equal(row['ticket'], None, 'startup without a saved plan')
    else:
        equal(row['generation'], 0, 'startup acceptance generation')


def same_prefix(actual, previous, label):
    require(len(actual) >= len(previous), label + ' immutable charged rows')
    rows = iter(actual)
    for old in previous:
        equal(next(rows), old, label + ' immutable charged rows')
    return rows


def check_group(row, expected, *, gen, mode, seq, chunk, history, label):
    keys(row, 'sequence generation mode invocation group chunk members prefix history allocation '
         'randomBytes aggregate abort loss individual', label + ' batch row')
    equal([row['sequence'], row['generation'], row['mode'], row['group'], row['chunk'], row['members'],
           row['prefix'], row['history'], row['randomBytes'], row['aggregate'], row['abort'], row['loss'],
           row['individual']],
          [seq, gen, mode, 0, chunk, list(expected.members), expected.prefix, history.hex(),
           16 * expected.prefix, expected.aggregate, None, None,
           list(expected.individuals) if expected.individuals is not None else None], label + ' batch row')
    require(type(row['invocation']) is int and row['invocation'] >= 0, label + ' invocation identity')
    allocation = hex_bytes(row['allocation'], 16 * expected.prefix)
    joined = history + allocation
    words = [joined[i:i + 16] for i in range(0, len(joined), 16)]
    require(len(set(words)) == len(words) and bytes(16) not in words, label + ' coefficient screening')
    return joined


def batch_report(report, lane, session, mode, previous, planned, label):
    keys(report, 'session mode entropy cap width quota attempts pending aggregateCalls individualCalls '
         'logicalCoefficientBytes rows', label + ' batch ledger')
    rows = report['rows']
    require(array(rows) and len(rows) <= lane.cap, label + ' attempted beyond cap')
    count = len(rows)
    equal([report['session'], report['mode'], report['entropy'], report['cap'], report['width'],
           report['quota'], report['attempts'], report['pending'], report['aggregateCalls']],
          [session, mode, 'os-after-freeze', lane.cap, lane.width, lane.quota, count, 0, count],
          label + ' batch totals')
    fresh = same_prefix(rows, previous, label)
    equal(count, len(previous) + sum(len(groups) for _, groups in planned), label + ' charged extent')
    index = len(previous)
    last_invocation = previous[-1]['invocation'] if index else -1
    for gen, groups in planned:
        history = b''
        invocation = None
        for chunk, g in enumerate(groups):
            row = next(fresh)
            history = check_group(row, g, gen=gen, mode=mode, seq=index, chunk=chunk, history=history, label=label)
            if invocation is None:
                invocation = row['invocation']
                require(invocation > last_invocation, label + ' recycled group invocation')
                last_invocation = invocation
            else:
                equal(row['invocation'], invocation, label + ' chunk reparented to unrelated invocation')
            index += 1
    equal([report['individualCalls'], report['logicalCoefficientBytes']],
          [sum(len(r['individual'] or []) for r in rows), sum(16 * r['prefix'] for r in rows)],
          label + ' batch individual and coefficient work')
    return rows


def shielded(trace, expected, raw, occurrences, rows, q, cut, scope_owner):
    from nu8_acceptance_bundles import legacy_plan
    from nu8_acceptance_stages import modern_scope, original_tx
    from v7_authorization_reference import inventory

    name = expected.name
    if name not in ('h601', 'invalid', 'malformed', 'double', 'h602', 'live-h602'):
        equal(trace['shielded'], [], name + ' no original shielded job')
        return
    ordinal = 0 if name in ('h602', 'live-h602') else 3
    occurrence, row = occurrences[ordinal], rows[ordinal]
    start, stop = occurrence['span']
    original = raw[start:stop].hex()
    pool = 'ironwood'
    version = 6 if name == 'live-h602' else 7
    equal(row['version'], str(version), name + ' original shielded version')
    if version == 7:
        plan, = inventory(dict(q, transactions=[original_tx(occurrence, ordinal)],
                               entries=[{'coin': c} for c in row['spent']], context=cut), 0)
        scope = modern_scope(raw, occurrence, q, row, cut, pool)
    else:
        plan = legacy_plan(raw[start:stop], version, pool, row['spent'])
        scope = dict(cut=cut, job=int(q['job']), ordinal=ordinal, start=start, stop=stop, source=original,
                     header=bytes.fromhex(scope_owner['block'])[::-1].hex(),
                     fingerprint=bytes.fromhex(scope_owner['fingerprint'])[::-1].hex(),
                     previous=[dict(value=int(c['value']), scriptPubKey=c['script']) for c in row['spent']])
    if 'batch' in trace:
        scope['owner'] = dict(scope_owner, cut=cut, jobIndex=0, transaction=ordinal, version=version,
                              original=original, spent=row['spent'])
    request = dict(scope=scope, pool=plan['pool'], revision=plan['revision'], bundle=plan['bundle'])
    calls = plan['calls']
    payload = dict(calls=calls, derived=calls[-1]['args']['key'])
    if expected.omitted:
        request['skipSpendAuth'] = True
        payload['calls'] = [c for c in calls if c['role'] in ('aggregateProof', 'binding')]
        response = dict(request=request, residual=payload)
    else:
        response = dict(request=request, **payload)
    # Both sides must independently match original operands. In particular
    # a request/echo/call agreeing on a foreign Binding message is not enough.
    frames = trace['shielded']
    require(array(frames) and len(frames) == 1, name + ' one reached shielded bundle')
    frame, = frames
    keys(frame, 'request response', name + ' shielded')
    equal(frame['request'], request, name + ' original shielded request (scope, Actions, proof, Binding)')
    equal(frame['response'], response, name + ' reached proof instances, individual decisions and Binding key')


def check_resolution(trace, block, name, height, consensus, q, cut, occurrences):
    from nu8_acceptance_stages import check_resolution as compare_resolution
    import nu8_acceptance_projection as projection

    resolved = trace['resolution']
    parent = resolved['parent']
    keys(parent, 'context balances reserve entries', name + ' resolver parent')
    equal(canonical_sha({k: v for k, v in parent.items() if k != 'context'}), PARENT_SEALS[block.parent],
          name + ' independently checked resolver parent coins and economics')
    balances = [int(x) for x in parent['balances']]
    reserve = int(parent['reserve'])
    _, _, locks = projection.subsidy_terms(consensus, height, reserve)
    equal([trace['deferred'], trace['fdldf']], list(locks), name + ' original funding shares')
    meta = {k + 'ValueBalance': value for k, value in zip(
        ('transparent', 'sprout', 'sapling', 'orchard', 'ironwood', 'deferred'), balances[:6], strict=True)}
    meta.update(tip=block.raw[4:36][::-1].hex(), height=height - 1, nsmValueBalance=reserve)

    def entries():
        return (projection._entry(row['coin']) for row in parent['entries'])

    reference_parent = dict(historical=dict(snapshot=[dict(state=meta)], profile=dict(consensus=consensus)),
                            entries=entries(), fdldf=balances[6])
    _, frames, _, _ = projection._project_transactions(entries(), {'occurrences': occurrences}, height,
                                                        include_inventory=False)
    return compare_resolution(name, resolved, reference_parent, cut, occurrences, frames, block.raw, q, locks)


def array_wire(rows, encode):
    yield b'['
    for i, row in enumerate(rows):
        if i:
            yield b','
        yield from encode(row)
    yield b']'


def construction(trace, name, height, scope_owner):
    sapling, action, root = CONSTRUCTION[name]
    owner = {'job': trace['treeJob'], 'candidate': scope_owner['block'],
             'parent': trace['parent'], 'rawSha256': scope_owner['fingerprint']}
    for family, pin in (('sapling', sapling), ('action', action)):
        def without_owner(req):
            equal({k: req[k] for k in owner}, owner, name + ' ' + family + ' tree owner')
            return {k: v for k, v in req.items() if k not in owner}

        label = name + ' ' + family + ' tree trace'
        require(array(trace[family]), label)

        def reply_wire(reply):
            keys(reply, 'request result', label)
            yield from iter_wire(dict(request=without_owner(reply['request']), result=reply['result']), lf=False)

        def round_wire(row):
            keys(row, 'request replies', label)
            require(array(row['replies']), label)
            yield b'{"replies":'
            yield from array_wire(row['replies'], reply_wire)
            yield b',"request":'
            yield from iter_wire(without_owner(row['request']), lf=False)
            yield b'}'

        stamp = sha256()
        for data in array_wire(trace[family], round_wire):
            stamp.update(data)
        stamp.update(b'\n')
        equal(stamp.hexdigest(), pin, label + ' ordered independent operands and results')
    leaves = height - 599
    equal(trace['history'], dict(branch=1122054290, root=root, leaves=leaves, nodes=2 * leaves - leaves.bit_count()),
          name + ' independently reconstructed MMR')


def recovery(trace, name, raw, occurrences, *, refused=False):
    from nu8_acceptance_stages import check_recovery
    from nu8_recoverable import recovery_request
    from nu8_acceptance_projection import BRANCH

    exchanges = trace['recovery']
    require(array(exchanges) and len(exchanges) == int(name in ('h602', 'live-h602')),
            name + (' exact controlled recovery refusal' if refused else ' recovery exchanges'))
    records = []
    for exchange in exchanges:
        keys(exchange, 'exit request requestBytes response responseBytes responseFrame', name + ' recovery exchange')
        frame = exchange['responseFrame']
        require(type(frame) is str and frame.endswith('\n') and '\n' not in frame[:-1], name + ' recovery frame')
        equal([decode(frame), sum(map(len, iter_wire(exchange['request']))), len(frame.encode())],
              [exchange['response'], exchange['requestBytes'], exchange['responseBytes']],
              name + ' recovery framing and byte accounting')
        records.append({k: exchange[k] for k in ('exit', 'request', 'response')})
    if refused:
        source = recovery_request(BRANCH, raw, bytes.fromhex(occurrences[0]['rawHex']))
        equal(records, [dict(exit=0, request=source, response=RECOVERY_REFUSAL)],
              name + ' exact controlled recovery refusal after original nonempty input')
    else:
        check_recovery(name, name, {'recovery': records}, raw, occurrences)


def check_recovery_control(receipt, trace, raw):
    from nu8_acceptance_stages import check_recovery
    from nu8_acceptance_projection import _parsed

    label = RECOVERY_CONTROL
    keys(receipt, 'control request originalFrame deliveredFrame', label)
    equal([receipt['control'], receipt['request'], receipt['deliveredFrame']],
          [label, trace['request'], trace['responseFrame']], label + ' recorded vs delivered exchange')
    frame = receipt['originalFrame']
    require(type(frame) is str and frame.endswith('\n') and '\n' not in frame[:-1], label + ' native frame')
    original = decode(frame)
    check_recovery(label, 'h602', {'recovery': [dict(exit=0, request=receipt['request'], response=original)]},
                   raw, _parsed(raw)['occurrences'])
    return original


def check_failure(row, legacy, code, label, *, schema, category='rejected', tx=None, item=None, pool=None):
    """Check a reached outcome in the enclosing report's declared vocabulary."""
    if schema == 0:
        require('cause' not in row, label + ' unversioned cause')
        equal(row.get('reason', ''), legacy, label + ' legacy diagnostic')
        return
    require(type(schema) is int and schema == 1, label + ' unsupported cause schema')
    cause = row.get('cause')
    if code is None:
        equal(cause, None, label + ' unexpected failure cause')
        return
    require(type(cause) is dict, label + ' missing typed cause')
    expected = dict(category=category, code=code)
    if tx is not None:
        expected['txIndex'] = tx
    if item is not None:
        expected['itemIndex'] = item
    if pool is not None:
        expected['pool'] = pool
        if code.startswith('local-action-'):
            expected['revision'] = 'postNu63'
    if category == 'quota':
        for key in ('requested', 'available', 'reached'):
            if key in cause:
                count = cause[key]
                require(type(count) is int and count >= 0, label + ' invalid quota coordinate')
                expected[key] = count
    equal(cause, expected, label + ' typed cause')


def check_attempt_identity(trace, fingerprint, session, *, phase='modern', block=None):
    equal([trace.get('session'), trace.get('phase'), trace.get('raw')],
          [session, phase, fingerprint], 'attempt session, phase or raw identity')
    if block is not None:
        equal(trace.get('block'), block, 'attempt block identity')


def check_attempt(trace, expected, block, lane, session, generation, height, consensus, *, schema, local_pallas=()):
    from nu8_acceptance_scripts import charges, check_scripts
    from nu8_acceptance_stages import original_tx
    import nu8_acceptance_projection as projection
    import typed_coin_reference as coins

    name, raw = expected.name, block.raw
    fingerprint = hx(raw)
    profile = PINS[lane.domain + '/profile.json']
    parent = raw[4:36][::-1].hex()
    fields = 'generation height parent profile receivedAt status'
    equal([trace[k] for k in fields.split()],
          [generation, height, parent, profile, block.clock, expected.status],
          name + ' attempted original parent, deployment, owner or outcome')
    success = expected.status == 'ok'
    code = expected.code
    require(success == (code is None), name + ' missing or unexpected expected failure code')
    if height < 600:
        fields += ' session raw'
        if schema:
            fields += ' phase cause'
            check_attempt_identity(trace, fingerprint, session, phase='historical')
            check_failure(trace, '', code, name, schema=schema, category=expected.category)
        else:
            equal([trace['session'], trace['raw']], [session, fingerprint], name + ' historical original')
        keys(trace, fields, name + ' historical attempt')
        return
    block_id = header(raw) if schema and success else None
    if schema:
        fields += ' session phase raw block' if success else ' session phase raw cause'
        check_attempt_identity(trace, fingerprint, session, block=block_id)
    fields += ' treeJob stages sapling action'
    require(type(trace['treeJob']) is int and trace['treeJob'] > 0, name + ' allocated tree job')
    if 'batch' in trace:
        fields += ' batch redjubjub redpallas'
        equal([trace['redjubjub'], trace['redpallas']], [[], list(local_pallas)], name + ' local signature dispatch')
    refused_recovery = code == 'provider'
    fields += ' charges history' if success else ' reason'
    if success or refused_recovery:
        fields += ' recovery'
    site = {'tx': 3, 'item': 1, 'pool': 'ironwood'} if code == 'local-action-spend' else {'tx': 0} if code == 'subsidy' else {}
    check_failure(trace, expected.reason, code, name, schema=schema, category=expected.category, **site)
    if not success:
        equal([trace['sapling'], trace['action']], [[], []], name + ' construction before authorization')
    if code == 'subsidy':
        keys(trace, fields + ' earlySource', name + ' economic refusal')
        equal([trace['earlySource'], trace['stages']], [fingerprint, ['admitted']], name + ' economic refusal stage')
        # The pinned control changes the H602 coinbase's subsidy, not the
        # reserve on its independently checked H601 parent.
        first = projection._parsed(raw)['occurrences'][0]
        declared = projection.fees.declared(projection._source(bytes.fromhex(first['rawHex'])))
        subsidy = projection.fees.coinbase(declared['effects'][1])['subsidy']
        scheduled, additional, _ = projection.subsidy_terms(consensus, height, 25976)
        require(subsidy != scheduled + additional, name + ' original incorrect subsidy')
        return
    keys(trace, fields + ' scope resolution deferred fdldf revision equihash transparent old shielded',
         name + ' reached gate inventory')
    scope = dict(block=block_id or header(raw), fingerprint=fingerprint, generation=generation, session=session)
    equal(trace['scope'], scope, name + ' prepared original bytes / owner')
    equal(trace['equihash'], {'request': {'job': generation, 'n': 200, 'k': 9, 'raw': raw[:1487].hex()}, 'valid': True},
          name + ' ordinary exact header gate')
    equal(trace['stages'], FINAL_STAGES if success else FINAL_STAGES[:3], name + ' authorization/construction barrier')
    equal(trace['revision'], 'a2273ec795575a5d2e509fedec37b771c610b598', name + ' economic policy revision')
    cut = dict(profile=profile, parentId=raw[4:36].hex(), parent=str(height - 1), height=str(height),
               activation='600', maxSubsidy=str(consensus['subsidy']['maxSubsidy']), revision='fe4349d6a619e05226c261a9b2517c86a5fe18bf')
    q = dict(id=f'{session}:{generation}', epoch=str(projection.BRANCH), job=str(generation), budget='2000000')
    occurrences = projection._parsed(raw)['occurrences']
    rows = check_resolution(trace, block, name, height, consensus, q, cut, occurrences)
    frames = [coins._frame(q, original_tx(occ, i)) for i, occ in enumerate(occurrences)]
    # All selected attempts that reach this point complete every transparent
    # check, including the zero-primitive-call V7 input and the original V5
    # same-block dependency. The comparator reconstructs the full VM events.
    check_scripts(name, name, trace, occurrences, frames, rows, broad=True)
    shielded(trace, expected, raw, occurrences, rows, q, cut, scope)
    if success or refused_recovery:
        recovery(trace, name, raw, occurrences, refused=refused_recovery)
    if success:
        equal(trace['charges'], charges(frames, rows, trace['transparent']['pq']), name + ' exact script charges')
        construction(trace, name, height, scope)


def assurance_for(mode, trace, expected, rows):
    return {'generation': trace['generation'], 'parent': trace['parent'],
            'mode': ('audit' if mode == 'audit' else 'conditional') if expected.groups else 'individual',
            # Audit evidence has actual individual decisions, not conditional
            # risk tickets. Its charged attempt remains in the session ledger.
            'tickets': [r['sequence'] for r in rows if r['generation'] == trace['generation']]
            if expected.groups and mode == 'conditional' else []}


def state_for(row, lane):
    return row['state' if lane.worker == 'selection' else 'observed']


MONEY_POOLS = ('transparent', 'frozenSprout', 'sapling', 'orchard', 'ironwood', 'deferred', 'fdldf', 'storedReserve')


def monetary_balances(state):
    historical = state['historical']
    summary = historical['snapshot'][0]['state']
    return dict(height=summary['height'], tip=summary['tip'], profile=summary['profileSha256'],
                typedCoinValue=sum(coin['payload']['value'] for coin in state['entries']),
                transparent=summary['transparentValueBalance'], frozenSprout=summary['sproutValueBalance'],
                sapling=summary['saplingValueBalance'], orchard=summary.get('orchardValueBalance', 0),
                ironwood=summary.get('ironwoodValueBalance', 0), deferred=summary['deferredValueBalance'],
                fdldf=state['fdldf'], storedReserve=historical['nsmRaw'])


def monetary_image(report, root, profile, consensus, path, assurance, label, *, state=None):
    """Check source and issuance coordinates; digest the invariant monetary image."""
    from nu8_acceptance_projection import subsidy_terms

    keys(report, 'historicalRoot historicalRootHeight historicalTip historicalHeight activationPredecessor '
         'selected historicalSkippedOutputValue modernSkippedOutputValue historicalClaimLoss storedSeedCredit '
         'historicalSources modernEdges', label + ' monetary')
    root_height, root_tip = root
    height = root_height + len(path)
    tip = path[-1][2] if path else root_tip
    historical_height = min(height, 599)
    historical_count = historical_height - root_height
    historical_tip = path[historical_count - 1][2] if historical_count else root_tip
    co = consensus.get('nu7')
    cut = consensus['activations'].get('nu7')
    seed = co['initialNsmValueBalance'] if co and cut is not None and 0 < cut <= historical_height and cut > root_height else 0
    equal([report['historicalRootHeight'], report['historicalRoot'], report['historicalHeight'],
           report['historicalTip'], report['storedSeedCredit']],
          [root_height, root_tip, historical_height, historical_tip, seed], label + ' monetary historical boundary')
    require(array(report['historicalSources']) and len(report['historicalSources']) == historical_count,
            label + ' monetary historical source count')
    for observed, occurrence in zip(report['historicalSources'], path[:historical_count], strict=True):
        equal(observed, occurrence[3], label + ' monetary historical source')
    require(type(report['historicalSkippedOutputValue']) is int and report['historicalSkippedOutputValue'] >= 0
            and type(report['historicalClaimLoss']) is int, label + ' monetary historical losses')
    if not historical_count:
        equal([report['historicalSkippedOutputValue'], report['historicalClaimLoss']], [0, 0],
              label + ' monetary empty historical suffix')

    def check_balances(value, at_height, at_tip):
        keys(value, 'height tip profile typedCoinValue ' + ' '.join(MONEY_POOLS), label + ' monetary balances')
        equal([value['height'], value['tip'], value['profile']], [at_height, at_tip, profile],
              label + ' monetary balance identity')
        require(all(type(value[k]) is int for k in (*MONEY_POOLS, 'typedCoinValue')), label + ' monetary balance type')

    selected = report['selected']
    check_balances(selected, height, tip)
    if state is not None:
        equal(selected, monetary_balances(state), label + ' monetary complete-state balances')
    boundary = report['activationPredecessor']
    if height < 599:
        equal(boundary, None, label + ' monetary inactive activation')
    else:
        check_balances(boundary, 599, historical_tip)
        equal(boundary['fdldf'], 0, label + ' monetary predecessor lockbox')
        if height == 599:
            equal(boundary, selected, label + ' monetary predecessor balances')

    edges = report['modernEdges']
    require(array(edges) and len(edges) == height - historical_height, label + ' monetary modern extent')
    stamp = sha256()
    for data in iter_wire({k: v for k, v in report.items() if k != 'modernEdges'}):
        stamp.update(data)
    skipped = scheduled_total = 0
    reserve, deferred, fdldf = (boundary[k] for k in ('storedReserve', 'deferred', 'fdldf')) if boundary else (0, 0, 0)
    for edge, occurrence, auth in zip(edges, path[historical_count:], assurance, strict=True):
        h, parent, block, fingerprint, received, generation = occurrence
        keys(edge, 'height parent block fingerprint receivedAt generation attemptTickets skippedOutputValue '
             'scheduledIssuance deferredDelta fdldfDelta reserveDelta publicLedgerDelta', label + ' monetary edge')
        equal([edge[k] for k in ('height', 'parent', 'block', 'fingerprint', 'receivedAt', 'generation', 'attemptTickets')],
              [h, parent, block, fingerprint, received, generation, auth['tickets']], label + ' monetary edge and ticket owner')
        equal([auth['generation'], auth['parent']], [generation, parent], label + ' monetary assurance owner')
        scheduled, _, locks = subsidy_terms(consensus, h, reserve)
        equal([edge['scheduledIssuance'], edge['publicLedgerDelta'], edge['deferredDelta'], edge['fdldfDelta']],
              [scheduled, scheduled, *locks], label + ' monetary issuance and locks')
        require(type(edge['reserveDelta']) is int and type(edge['skippedOutputValue']) is int
                and edge['skippedOutputValue'] >= 0,
                label + ' monetary delta type')
        skipped += edge['skippedOutputValue']
        scheduled_total += scheduled
        reserve += edge['reserveDelta']
        deferred += locks[0]
        fdldf += locks[1]
        for data in iter_wire({k: v for k, v in edge.items() if k not in ('generation', 'attemptTickets')}):
            stamp.update(data)
    equal(report['modernSkippedOutputValue'], skipped, label + ' monetary summed skipped outputs')
    if edges:
        equal([selected['storedReserve'], selected['deferred'], selected['fdldf']], [reserve, deferred, fdldf],
              label + ' monetary final reserve and lockboxes')
        equal(selected['frozenSprout'], boundary['frozenSprout'], label + ' monetary frozen Sprout')
        equal(sum(selected[k] - boundary[k] for k in MONEY_POOLS), scheduled_total, label + ' monetary ledger change')
        equal((selected['transparent'] - selected['typedCoinValue']) -
              (boundary['transparent'] - boundary['typedCoinValue']), skipped, label + ' monetary typed-coin discrepancy')
    return stamp.hexdigest()


class Replay:
    """Derive expected ownership and fork plans independently from the issued originals."""

    def __init__(self, lane, inputs, startup, images, *, streamed=False):
        self.lane, self.inputs, self.images = lane, inputs, images
        self.streamed = streamed
        self.schema = cause_schema(startup, None)
        self.selection = lane.worker == 'selection'
        self.blocks, self.prefix = inputs[:2]
        self.root = len(self.prefix) - 1
        self.session = dec(numbers(startup['owner'])[0] if self.selection else startup['session'])
        self.generation = self.root if self.selection else 0
        self.tree_job = 0
        self.revision = 0
        self.mode = lane.mode
        self.rows = []
        self.active = []
        self.assurance = []
        self.ranks = {'root': 0}
        self.tips = {'root': []}
        self.admissions = {}
        self.money = {}
        self.root_balances = None
        self.limits = {'anchor': None, 'retainedFrom': 0, 'maxUndo': None}
        self.prepared_state = {}
        self.publications = 0
        self.check_public(startup, 'root', True, 'startup')
        if self.streamed and self.root == 599:
            self.root_balances = startup['monetary']['selected']
        self.check_ledger(startup, (), 'startup')
        if self.selection:
            self.ranked(startup, 'startup')

    def check_monetary(self, report, name, reached, assurance, label, state=None):
        if self.root_balances is not None:
            equal(report['activationPredecessor'], self.root_balances, label + ' monetary independently checked predecessor')
        path = []
        for source, generation in reached:
            height, _, tip, fingerprint = self.inputs[4][source]
            block = self.blocks[source]
            path.append((height, block.raw[4:36][::-1].hex(), tip, fingerprint, block.clock, generation))
        stamp = monetary_image(report, (self.root, self.prefix[-1][1]['blockHash']),
                               PINS[self.lane.domain + '/profile.json'], self.inputs[3], path,
                               reversed(assurance), label, state=state)
        equal(stamp, self.money.setdefault(name, stamp), label + ' invariant monetary image: ' + name)

    def check_public(self, row, active, observed, label):
        height, total, ancestry = observe_history(self.inputs, active)
        equal([row['height'], row['phase']], [height, 'modern' if height >= 600 else 'historical'], label + ' active cut')
        if self.selection:
            equal([row['owner'], row['work'], row['tip'], row['notices']],
                  [[self.session, self.generation, self.revision], str(total), ancestry[-1][1]['blockHash'],
                   len(self.ranks) - 1], label + ' selected state and owner')
            if observed:
                equal(row['issued'], [[self.ranks[name], self.session, gen, self.blocks[name].clock]
                                     for name, gen in self.active], label + ' active occurrence sequence')
            else:
                equal([row['state'], row['checked'], row['issued']], [None, None, None], label + ' bounded reply')
        else:
            equal([row['session'], row['generation'], row['issued']],
                  [self.session, self.generation, [gen for _, gen in reversed(self.active)]],
                  label + ' installed acceptance generations')
        if observed:
            state = state_for(row, self.lane)
            stamp = state_check(state, self.lane, self.inputs, active, self.images)
            if self.streamed:
                self.check_monetary(row['monetary'], active, self.active, self.assurance, label, state)
            if self.selection and active in self.prepared_state:
                equal(stamp, self.prepared_state[active], label + ' checked branch vs installed full state')
        elif self.streamed:
            equal(row['monetary'], None, label + ' compact monetary image')
        if self.lane.mode is None:
            require('assurance' not in row and 'batch' not in row, label + ' unchanged serial wire')
        else:
            equal(row['assurance'], self.assurance, label + ' retained original assurance and ticket provenance')

    def check_ledger(self, row, plans, label):
        if self.lane.mode is not None:
            self.rows = batch_report(row['batch'], self.lane, self.session, self.mode or 'serial', self.rows, plans, label)

    def cut(self, tip):
        return common(list(name for name, _ in self.active), path_to(self.blocks, tip))

    def eligible(self, tip):
        if self.limits['anchor'] is None:
            return 'missingAnchor'
        retained, undo = self.limits['retainedFrom'], self.limits['maxUndo']
        n = self.cut(tip)
        if retained > self.root + n:
            return 'pruned'
        return 'horizon' if undo is not None and undo < len(self.active) - n else 'checked'

    def ranked(self, row, label):
        pending = {self.ranks[name]: name for name in self.tips}
        require(array(row['checked']), label + ' retained candidate roster')
        for checked in row['checked']:
            tip = pending.pop(checked['rank'], None)
            require(tip is not None, label + ' missing, unknown or duplicate retained rank')
            height, total, blockid, _ = self.inputs[4][tip]
            assurance = self.tips[tip]
            expected = dict(rank=self.ranks[tip], height=height, tip=blockid, work=str(total),
                            phase='modern' if height >= 600 else 'historical', cut=self.root + self.cut(tip),
                            status=self.eligible(tip))
            if self.lane.mode is not None:
                expected['assurance'] = assurance
            equal({k: v for k, v in checked.items() if k != 'monetary'}, expected,
                  label + ' original rank/work/policy/provenance: ' + tip)
            if self.streamed:
                self.check_monetary(checked['monetary'], tip,
                                    ((n, self.admissions[n]) for n in path_to(self.blocks, tip)), assurance, label)
            else:
                require('monetary' not in checked, label + ' unexpected legacy contender monetary field')
        require(not pending, label + ' retained candidate roster')
        if self.limits['anchor'] is None:
            return None
        choices = [tip for tip in self.tips if self.eligible(tip) == 'checked']
        return min(choices, key=lambda tip: (-self.inputs[4][tip][1], self.ranks[tip]))

    def consume(self, step, row):
        label = step.label
        equal([row['status'], row['progress'], len(row['attempts'])],
              [step.status, step.progress, len(step.attempts)], label + ' verdict/progress/extent')
        schema = cause_schema(row, self.schema)
        if not self.selection:
            if schema and step.status != 'ok':
                equal(row['cause'], row['attempts'][-1]['cause'], label + ' acceptance failure')
            else:
                check_failure(row, step.reason, None, label, schema=schema)
        check_from = self.generation
        planned = []
        for i, (trace, expected) in enumerate(zip(row['attempts'], step.attempts, strict=True)):
            gen = check_from + i
            height = self.inputs[4][expected.name][0]
            check_attempt(trace, expected, self.blocks[expected.name], self.lane, self.session, gen, height,
                          self.inputs[3], schema=schema)
            if height >= 600:
                self.tree_job += 1
                equal(trace['treeJob'], self.tree_job, label + ' fresh tree job')
            equal('batch' in trace, self.mode is not None and height >= 600, label + ' live attempt batch report')
            if 'batch' in trace:
                # The attempt snapshot must agree with the committed prefix of
                # the outer ledger and cannot borrow a later attempt's rows.
                same_prefix(row['batch']['rows'], trace['batch']['rows'], label + ' attempt-to-session join')
                batch_report(trace['batch'], self.lane, self.session, self.mode or 'serial', self.rows,
                             [*planned, (gen, expected.groups)], label + ' attempt ledger')
            planned.append((gen, expected.groups))
        if step.op == 'batchMode':
            self.mode = None if step.fields['mode'] == 'individual' else step.fields['mode']
        self.check_ledger(row, planned, label)
        accepted = [(a.name, t['generation']) for a, t in zip(step.attempts, row['attempts'], strict=True) if a.status == 'ok']
        added = [
            assurance_for(self.mode, trace, a, self.rows)
            for a, trace in reversed(list(zip(step.attempts, row['attempts'], strict=True)))
            if a.status == 'ok' and trace['height'] >= 600
        ]
        if self.selection:
            self.install_selection(step, row, accepted, added)
        elif step.op == 'batchMode':
            self.generation += 1
        else:
            self.generation += len(step.attempts) or 1
            if row['status'] == 'ok':
                keep = len(self.active) - step.fields['detach']
                self.active = self.active[:keep] + accepted
                self.assurance = added + self.assurance[step.fields['detach']:]
                self.publications += bool(accepted)
        equal([name for name, _ in self.active], path_to(self.blocks, step.active), label + ' selected original path')
        self.check_public(row, step.active, step.observe, label)
        if self.selection and step.observe:
            winner = self.ranked(row, label)
            if step.op == 'plan':
                cut = self.cut(winner)
                wanted = self.ranks[winner]
                required = len(path_to(self.blocks, winner)) - cut
                equal([row['rank'], row['ticket'], row['detail']],
                      [wanted, dict(owner=row['owner'], rank=wanted, cut=self.root + cut, length=cut,
                                    modern=self.inputs[4][winner][0] >= 600),
                       dict(capacity=required if 'diagnostics' in row else 1024,
                            required=required, withinCapacity=True)],
                      label + ' greatest work, tie and cutoff selection')
                if label in ('shorter-more-work', 'replan-shorter-more-work'):
                    end_light, work_light, *_ = self.inputs[4]['live-h602']
                    end_heavy, work_heavy, *_ = self.inputs[4][winner]
                    require(winner == 'heavy600' and end_heavy < end_light and work_heavy > work_light and cut == 0,
                            'fork must distinguish greatest work from height across activation')

    def install_selection(self, step, row, accepted, added):
        op, fields = step.op, step.fields
        if op == 'policy':
            self.limits = fields['limits']
            self.revision += 1
        elif op == 'receive':
            name = fields['notice']
            self.ranks[name] = len(self.ranks)
            equal(row['rank'], self.ranks[name], step.label + ' stored physical rank')
            self.revision += 1
        elif op == 'check' and step.status == 'checked':
            (name, generation), = accepted
            self.admissions[name] = generation
            equal(row['rank'], fields['rank'], step.label + ' completed rank')
            self.tips[name] = added + self.tips[self.blocks[name].parent]
            self.generation += 1
            self.revision += 1
        elif op == 'inspect':
            name = next(k for k, v in self.ranks.items() if v == fields['rank'])
            equal(row['rank'], fields['rank'], step.label + ' inspected rank')
            self.prepared_state[name] = state_check(row['detail'], self.lane, self.inputs, name, self.images)
            if self.streamed:
                self.check_monetary(row['detailMonetary'], name,
                                    ((n, self.admissions[n]) for n in path_to(self.blocks, name)),
                                    self.tips[name], step.label, row['detail'])
        elif op == 'detach':
            cut = len(path_to(self.blocks, step.active))
            self.active = self.active[:cut]
            count = max(0, self.root + cut - 599)
            self.assurance = self.assurance[-count:] if count else []
            self.generation += 1
        elif op == 'publish' and step.status != 'stale':
            # Publication reruns the chosen suffix; a no-op preserves the
            # assurance already installed, independently of the current mode.
            count = len(step.attempts) + (step.status == 'blocked')
            self.generation += count or 1
            if step.status == 'published':
                keep = self.cut(step.active)
                retained = max(0, self.root + keep - 599)
                self.active = self.active[:keep] + accepted
                self.assurance = added + (self.assurance[-retained:] if retained else [])
                self.publications += bool(accepted)
        elif op == 'batchMode':
            self.generation += 1
            self.revision += 1


FILES = ('requests.jsonl', 'replies.jsonl', 'stderr.log')


def lane_files(root, lane):
    files = (*FILES, RECOVERY_CONTROL_FILE) if lane.recovery_control else FILES
    require({p.name for p in root.iterdir()} == set(files), 'lane file roster: ' + root.name)
    return {f: seal(root / f) for f in files}


def read_report(reports):
    report = next(reports, None)
    require(report is not None, 'missing worker report')
    return report


def check_publication_ticket(step, row, history):
    issued = history[step.fields['ticket']]['ticket']
    if step.fields['stale_owner'] or step.fields['stale_ticket']:
        equal([row['rank'], row['ticket']], [None, issued],
              'pre-entry refusal must preserve the fresh plan')
    else:
        # Every plan in these lanes passed capacity preflight. Once entered,
        # even a blocked rebuild, obsolete plan or no-op consumes the ticket.
        equal([row['rank'], row['ticket']], [issued['rank'], None],
              'entered publication must report the issued rank and retire the ticket')


def check_lane(out, name, inputs, images, *, control=None):
    lane = LANES[name]
    with (out / 'requests.jsonl').open('rb') as sent, (out / 'replies.jsonl').open('rb') as received:
        reports = captured(received)
        startup = read_report(reports)
        last = startup.body
        check_start(last, lane, inputs)
        replay = Replay(lane, inputs, last, images, streamed=startup.outcome is not None)
        del startup
        history = {}
        original_recovery = None
        for step in steps(name):
            equal_line = request(step, lane, inputs[0], last, history)
            require(sent.readline() == equal_line, name + '/' + step.label + ': missing or changed worker request')
            saved = last.get('ticket')
            report = read_report(reports)
            last = report.body
            try:
                if report.outcome and 'operation' in report.outcome:
                    equal(report.outcome['operation'], step.op, 'reported operation')
                if control is not None:
                    last = control(step, last)
                replay.consume(step, last)
                if step.label == 'conditional-recovery-refusal':
                    attempt_trace, = last['attempts']
                    exchange, = attempt_trace['recovery']
                    original_recovery = check_recovery_control(
                        decode((out / RECOVERY_CONTROL_FILE).read_bytes()), exchange, inputs[0]['h602'].raw)
                for expected, trace in zip(step.attempts, last['attempts'], strict=True):
                    if expected.name == 'h602' and expected.status == 'ok':
                        exchange, = trace['recovery']
                        if step.label == 'conditional-recovery-continuation':
                            equal(exchange['response'], original_recovery, 'healthy original H602 recovery result')
                        stamp = canonical_sha(exchange)
                        equal(stamp, images.setdefault(('recovery', lane.domain, 'h602'), stamp),
                              'H602 exact recovery independent of execution mode')
                if step.op == 'publish':
                    equal(saved, history[step.fields['ticket']]['ticket'], 'wrong live plan before publication')
                    check_publication_ticket(step, last, history)
                elif replay.selection and step.op != 'plan':
                    equal(last['ticket'], None if step.op == 'batchMode' else saved, 'saved plan transition')
            except (ValueError, KeyError, TypeError) as err:
                raise ValueError(f'{name}/{step.label}: {err}') from err
            history[step.label] = {k: last.get(k) for k in ('owner', 'ticket')}
        require(not sent.read(1) and next(reports, None) is None, name + ': extraneous exchanges')
    return dict(session=replay.session, installed=last['height'], publications=replay.publications,
                cap=lane.cap, attempts=len(replay.rows),
                individualCalls=sum(len(r['individual'] or []) for r in replay.rows),
                coefficientBytes=sum(16 * r['prefix'] for r in replay.rows))


def provenance(source):
    names = SOURCE_FILES + stream_sources(source)
    return {name: seal(source / name) for name in names}


def checked_inputs(out):
    extra = {'fork/replay.jsonl', *('fork/' + name for name in FORK_QUERIES)}
    require({str(p.relative_to(out)) for p in out.rglob('*') if p.is_file()} == set(PINS) | extra, 'original input roster')
    for name, pin in PINS.items():
        equal(seal(out / name)['sha256'], pin, name + ' original input seal')
    with (out / 'fork/replay.jsonl').open('rb') as f:
        for line, want in zip(f, fork_replay(out), strict=True):
            equal(line == want, True, 'deployed historical prefix outside the checked receipt extension')
    return {domain: objects(out, domain) for domain in ('legacy', 'fork')}


def actor_records(records):
    require(records.keys() == ACTOR_NAMES.keys(), 'actor roster')
    for name, row in records.items():
        keys(row, 'file bytes sha256', name + ' actor identity')
        require(row['file'] == ACTOR_NAMES[name] and type(row['bytes']) is int and row['bytes'] > 0,
                name + ' real actor identity')
        hex_bytes(row['sha256'], 32)
        if name in PINNED_ACTORS:
            equal(row['sha256'], PINNED_ACTORS[name], name + ' exact actor')


def check(root, packet=None, source=None):
    """Existing delivery lane signature `check(root, packet, source)`; no imports from the packet."""
    out = Path(root) if packet is None else Path(root) / packet
    source = ROOT if source is None else Path(root) / source
    require(seal(Path(__file__).resolve()) == seal(source / CHECKER), 'selected reader identity')
    manifest = decode((out / 'run.json').read_bytes())
    keys(manifest, 'format actors sources lanes', 'publication manifest')
    equal([manifest['format'], manifest['sources']], [FORMAT, provenance(source)], 'selected worker sources')
    actor_records(manifest['actors'])
    require(manifest['lanes'].keys() == LANES.keys(), 'missing or substituted publication lane')
    inputs = checked_inputs(out / 'inputs')
    images = {}
    report = {}
    sessions = set()
    for name, lane in LANES.items():
        path = out / 'lanes' / name
        saved = manifest['lanes'][name]
        equal(saved, dict(argv=invocation(lane, manifest['actors'], manifest['sources']), exit=0, files=lane_files(path, lane)),
              name + ' worker execution association')
        result = check_lane(path, name, inputs[lane.domain], images)
        require(result['session'] not in sessions, 'session restart reused an old owner')
        sessions.add(result['session'])
        report[name] = result
    require({p.name for p in (out / 'lanes').iterdir()} == set(LANES), 'unexpected lane directory')
    return dict(scope='configured fixture publication/retained selection; fresh sessions, observed not lifetime guarantees',
                format=FORMAT, actors=manifest['actors'], lanes=report,
                experimentCap=sum(lane.cap for lane in LANES.values()),
                conditionalGuarantee='conditional only, outside the union of charged batch bad events')


def run(args):
    source, out = args.source.resolve(), args.out.resolve()
    paths = {k: (getattr(args, k) or (source / 'lean/.lake/build/bin' / ACTOR_NAMES[k])).resolve()
             for k in ACTOR_NAMES}
    actors = {k: {'file': path.name, **seal(path)} for k, path in paths.items()}
    actor_records(actors)
    source_ids = provenance(source)
    manifest_path = out / 'run.json'
    if manifest_path.exists():
        manifest = decode(manifest_path.read_bytes())
        equal([manifest['format'], manifest['actors'], manifest['sources']], [FORMAT, actors, source_ids],
              'retry must use the same selected workers, native actors and sources')
    else:
        out.mkdir(parents=True, exist_ok=False)
        if args.inputs is not None:
            shutil.copytree(args.inputs, out / 'inputs')
        else:
            stage_inputs(out / 'inputs', source, args.prior, args.fork, args.controls)
        (out / 'lanes').mkdir()
        manifest = dict(format=FORMAT, actors=actors, sources=source_ids, lanes={})
        manifest_path.write_bytes(wire(manifest))
    inputs = checked_inputs(out / 'inputs')
    wanted = args.lanes if args.lanes is not None else (name for name in LANES if name not in manifest['lanes'])
    for name in wanted:
        require(name not in manifest['lanes'], name + ' already captured; do not repeat it')
        lane = LANES[name]
        output = out / 'lanes' / name
        # A failed lane retains exact partial streams. Move it out of the
        # packet, then ask for this named lane only; completed lanes are reused.
        require(not output.exists(), 'move incomplete lane outside the packet before retry: ' + str(output))
        receipt = run_lane(output, name, source, paths,
                           invocation(lane, actors, source_ids), inputs[lane.domain], args.timeout)
        manifest['lanes'][name] = receipt
        manifest_path.write_bytes(wire(manifest))
        check_lane(output, name, inputs[lane.domain], {})
    if manifest['lanes'].keys() == LANES.keys():
        return check(out, source=source)
    return {'captured': sorted(manifest['lanes']), 'remaining': sorted(LANES.keys() - manifest['lanes'].keys())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation', required=True)
    capture = sub.add_parser('run', help='run named worker lanes against the pinned source inputs')
    capture.add_argument('--out', type=Path, required=True)
    capture.add_argument('--source', type=Path, default=ROOT)
    capture.add_argument('--inputs', type=Path, help='reuse the inputs directory from a selected publication packet')
    for name in ('prior', 'fork', 'controls'):
        capture.add_argument('--' + name, type=Path)
    for name in PINNED_ACTORS:
        capture.add_argument('--' + name, type=Path, required=True)
    for program in ('acceptance', 'selection'):
        capture.add_argument('--' + program, type=Path)
    capture.add_argument('--lanes', nargs='+', choices=LANES)
    capture.add_argument('--timeout', type=int, default=600, help='seconds per worker reply, including initial replay')
    read = sub.add_parser('check', help='reconsume a complete, relocated publication packet')
    read.add_argument('--out', type=Path, required=True)
    read.add_argument('--source', type=Path, default=ROOT)
    args = parser.parse_args()
    if args.operation == 'run':
        staging = (args.prior, args.fork, args.controls)
        if not (all(staging) if args.inputs is None else not any(staging)):
            capture.error('use either --inputs or all of --prior, --fork and --controls')
        answer = run(args)
    else:
        answer = check(args.out, source=args.source.resolve())
    print(json.dumps(answer, sort_keys=True, indent=2, allow_nan=False))


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == '--recovery-control':
        run_recovery_control(sys.argv[2], Path(sys.argv[3]))
    else:
        main()
