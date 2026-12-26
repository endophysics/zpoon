#!/usr/bin/env python3
"""Read an issued V7 lifecycle capsule with an independent, pinned reader."""
import argparse
import contextlib
import io
import json
from pathlib import Path
import tempfile

import nu8_v7_freshness as freshness
import nu8_v7_lifecycle as funded
import nu8_v7_spend_issue as spend
import review_transport as transport

INDEX = 'index.json'
CORE = '3315984a7c3233ed4f718bf81af986952aeb04d9'
PROOF = 'ce0504e98da4d901d3d1a1d5326a2a0f3d488781'
# Portable Lake traces retain the original message digests, not host paths.
PROOF_IDENTITY = 'fef890c4f0a35b0c4fb3506a6d833e0d193ed3b668e3f981aa8a055d414ac05d'
OBSERVATION_IDENTITY = '07aeccd7c09bc622c9020374154d871e2f06e12a66732f57f14742cd506ae6ce'
PRODUCER = 'ad547f0e72d01fb56545478a0847ce02e4970a8e'
RUNTIME = 'e894e00bec63b1a3a257a6ae52f6a500bb888ab7b8556dd7366b795ab2ec6f12'
LEAN = 'Lean 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36'
MODULE = 'Zcash.Experimental.NU8.Acceptance.Lifecycle'
PREFIX = 'Zcash/Experimental/NU8/Acceptance/Lifecycle'
GROUPS = {'': ('.olean',), **{f'/{n}': ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig')
          for n in ('History','Scope','Selection','Creators')}}
READERS = ('review_transport.py','nu8_v7_lifecycle.py','nu8_v7_spend_issue.py','nu8_v7_freshness.py','nu8_v7_review.py')
INPUT_PINS = {
    'live/initialize.jsonl': funded.INIT,
    'live/advance.jsonl': '917a9a21c32d1d467e18bbc1a88c13375a48d5a86aa6ea418b5446f80a6eeb57',
    'live/profile.json': funded.PROFILE,
    'historical/initialize.jsonl': '1f5cbda8e0e0e43d425578c078ba265feb8056af09dfa33e4c578c3300b1ec76',
    'historical/advance.jsonl': 'f976bcaccde6d97deffa52a78332d7df5e831378db104052fa174f833f9de268',
    'historical/profile.json': 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e',
}
RETAINED_PINS = {
    'selection-readback.json': '68801e06ec8b54dc217427c3f4c345416e32757615bfba095c6f45bee0632225',
    'selection-seal.json': '05c2325d0ef709a8669a1419b9ca491a7f66b8a2338038a3b6f95c1f367e8fc2',
    'primitive-handoff-index.json': 'e4bfa59f416e31fb36a85c4595b6701d9774ef9091ffd6414bbe3dc742da5f7d',
    'primitive-qualification.tar.xz': 'ae34e8e587615dc0d99bdd08fbf556a4f0d2a809b97c702e08535cb94119ee41',
    'mixed-1/seal.json': '58e0af6e0b3ac966419616d8507d4d55587ce61a0dc73cb754712264eb5fda68',
}
COMMON = ('requests.jsonl','stdout.jsonl','observer.jsonl','suffix.json','stderr')
ROLES = {f'{role}/{n}' for role, files in {
    'funded-run': COMMON+('identity.json','funded.json'),
    'ironwood-positive': COMMON+('execution.json','ironwood-spend.raw','issued.json','fixture.json','signing.jsonl',
                                 'compressions.json','ironwood-spend.mining.json'),
    'orchard-positive': COMMON+('execution.json','historical-link.json','historical-creator.raw'),
    'freshness': COMMON+('execution.json','scope.json','observed.json', *[f'{n}.{e}' for n in freshness.NAMES_NEGATIVE
                                                             for e in ('raw','mining.json')]),
    'proof': ('audit.log','lifecycle-proof.log','public-client.log','model-controls.log','private-artifacts.log',
              'omitted.lean','omissions.log'),
    'retained': (*RETAINED_PINS, 'mixed-1/requests.jsonl', 'mixed-1/stdout.jsonl', 'mixed-1/identity.json'),
    'inputs': ('live/initialize.jsonl','live/advance.jsonl','live/profile.json',
               'historical/initialize.jsonl','historical/advance.jsonl','historical/profile.json'),
    'source': ('lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json','lean/Tests/NU8V7Lifecycle.lean',
               'examples/downstream/V7Lifecycle.lean','tools/ironwood/clients/V7Lifecycle.lean',
               'tools/ironwood/clients/V7LifecycleControls.lean','tools/nu8_v7_spend_fixture.rs'),
    'tools': READERS,
}.items() for n in files} | {
    f'{base}/{PREFIX}{group}{ext}' for group, arts in GROUPS.items() for base, exts in
    (('source/lean',('.lean',)), ('artifacts',(*arts,'.trace.json'))) for ext in exts
}


def encoded(data):
    return (json.dumps(data, sort_keys=True, separators=(',',':'))+'\n').encode()


def index(root):
    return encoded(dict(schema='zpoon-v7-lifecycle-v2', producer=PRODUCER, proof=PROOF, source=CORE,
        files={name:dict(bytes=(root/name).stat().st_size, sha256=transport.digest(root/name)) for name in sorted(ROLES)}))


def same_inputs(root, identity, names):
    for key, name in zip(('genesis','advance','profile'),names,strict=True):
        path=root/'inputs'/name
        sha=transport.digest(path)
        transport.require(sha==INPUT_PINS[name] and identity[key]==dict(bytes=path.stat().st_size,sha256=sha),
                          f'wrong pinned original input: {name}')


def historical_origin(root):
    link=transport.load(root/'orchard-positive/historical-link.json')
    with (root/'inputs/historical/advance.jsonl').open('rb') as f:
        record=next(line for height,line in enumerate(f,1) if height==483)
    block,=json.loads(record)['blocks']
    request=block['request']
    raw=bytes.fromhex(request['sourceHex'])[request['start']:request['limit']]
    transport.require(raw==(root/'orchard-positive/historical-creator.raw').read_bytes(), 'wrong historical source occurrence')
    receipts=block['finalize']['receipts']
    tree,=[r for r in receipts if r['job']['kind']==12]
    action,=[r for r in receipts if r['job']['kind']==11]
    auth=action['actionAuthorization']
    row=auth['actions'][link['index']]
    parent=bytes.fromhex(tree['job']['orchardFrontier'])
    child=bytes.fromhex(tree['orchardFrontier'])
    first=int.from_bytes(parent[1:9],'little')+1
    transport.require(parent[0]==child[0]==1 and first+len(auth['actions'])==int.from_bytes(child[1:9],'little')+1
        and action['ok'] and tree['ok'] and action['job']['height']==link['height']==483
        and action['job']['txIndex']==link['ordinal']==1 and (auth['format'],auth['revision'],auth['pool'])==(6,'postNu63','orchard')
        and row['ordinal']==link['index']==1 and first+row['ordinal']==link['position']
        and row['cmx']==link['commitmentWire'] and action['job']['rawSha256']==link['creatorSha256']==funded.digest(raw),
        'wrong actual mixed-history Orchard position or creator')


def branch_evidence(root):
    """Previous mixed-job tape: two live H603 nonzero siblings above the same H602 cut."""
    mixed=root/'retained/mixed-1'
    seal=transport.load(mixed/'seal.json')
    for name in ('requests.jsonl','stdout.jsonl','identity.json'):
        path=mixed/name
        transport.require(seal[name]==dict(bytes=path.stat().st_size,sha256=transport.digest(path)), 'wrong retained branch member')
    requests=funded.lines(mixed/'requests.jsonl')
    replies=funded.lines(mixed/'stdout.jsonl')
    transport.require([r['status'] for r in replies]==['initialized','ok','ok','ok','rejected','ok','ok','ok','ok'] and
        [r['height'] for r in replies]==[599,600,601,602,602,603,604,603,604] and
        [len(q['detach']) for q in requests]==[0,0,0,0,0,0,2,0], 'wrong original sibling schedule')
    def installed(i):
        return replies[i]['observed']['historical']['snapshot'][0]['state']
    for i,request in enumerate(requests):
        transport.require(request['session']==replies[i]['session']==replies[i+1]['session'] and
            request['generation']==replies[i]['generation']==i and request['op']=='switch', 'foreign retained request')
    parent=installed(3)
    transport.require(replies[4]['attempts'][0]['reason']=='RedPallas signature' and
        replies[4]['observed']==replies[3]['observed'] and installed(5)['tip']!=installed(7)['tip'],
        'rejected sibling changed state or valid branches collapsed')
    for i in (5,7):
        tx,=requests[i-1]['blocks']
        raw=bytes.fromhex(tx['sourceHex'])
        attempt,=replies[i]['attempts']
        result=installed(i)
        transport.require(raw[4:36].hex()==funded.reverse(parent['tip']) and attempt['parent']==parent['tip']
            and [r['request']['bundle']['balance'] for r in attempt['shielded']]==[717199,-3]
            and result['orchardValueBalance']==parent['orchardValueBalance']-717199
            and result['ironwoodValueBalance']==parent['ironwoodValueBalance']+3
            and replies[i+1]['attempts'][0]['parent']==result['tip'], 'wrong retained nonzero sibling or continuation')
    return dict(commonCut=parent['tip'],siblings=[installed(i)['tip'] for i in (5,7)],height=603)


def scoped_identity(records, proof):
    # Independently reviewed digests bind the *bytes*, not a mutable manifest
    # or the mere presence of companion filenames. Tools have separate trust.
    rows={name:data for name,data in records.items() if not name.startswith('tools/') and
          (name.startswith(('source/','proof/','artifacts/'))==proof)}
    return funded.digest(encoded(rows))


def semantic(root):
    trusted=Path(__file__).resolve().parent
    transport.require(trusted != (root/'tools').resolve(), 'use an independently selected reader')
    for name in READERS:
        transport.regular(root/'tools'/name)
        transport.require(transport.digest(root/'tools'/name)==transport.digest(trusted/name),f'untrusted reader: {name}')
    for name, sha in RETAINED_PINS.items():
        transport.require(transport.digest(root/'retained'/name)==sha,f'changed prior scoped qualification: {name}')
    worker=None; providers=None
    for role, file, prefix in [('funded-run','identity.json','live'),('ironwood-positive','execution.json','live'),
                                ('orchard-positive','execution.json','historical'),('freshness','execution.json','live')]:
        rid=transport.load(root/role/file)
        worker=rid['worker'] if worker is None else worker
        providers=rid['programs'] if providers is None else providers
        transport.require(rid['worker']==worker and worker['sha256']==RUNTIME and rid['programs']==providers, 'mixed execution identities')
        same_inputs(root,rid,[f'{prefix}/{n}' for n in ('initialize.jsonl','advance.jsonl','profile.json')])
    historical_origin(root)
    outcomes={}
    for label, fn in [('funded-run',funded.read),('ironwood-positive',spend.read),
                      ('orchard-positive',spend.read_historical),('freshness',freshness.read)]:
        out=io.StringIO()
        with contextlib.redirect_stdout(out):
            value=fn(root/label)
        outcomes[label]=value if value is not None else json.loads(out.getvalue())
    transport.require((root/'ironwood-positive/ironwood-spend.raw').read_bytes() ==
        bytes.fromhex(transport.load(root/'ironwood-positive/suffix.json')[funded.NAMES[-1]]['sourceHex']),
        'original Ironwood signed source differs from selected input')
    for name in freshness.NAMES_NEGATIVE:
        raw=(root/f'freshness/{name}.raw').read_bytes()
        transport.require(raw==bytes.fromhex(transport.load(root/'freshness/suffix.json')[name]['sourceHex']) and
                          transport.load(root/f'freshness/{name}.mining.json')['sha256']==funded.digest(raw),
                          f'substituted mined original: {name}')
    transport.require('five source-bound lifecycle Lake groups verified' in (root/'proof/private-artifacts.log').read_text() and
        'Build completed successfully' in (root/'proof/lifecycle-proof.log').read_text() and
        '@publishedAction :' in (root/'proof/public-client.log').read_text() and
        '@oldSuffixIronwood :' in (root/'proof/public-client.log').read_text() and
        'inventory and permissive-path model controls passed' in (root/'proof/model-controls.log').read_text(), 'missing Lean check results')
    for group, artifacts in GROUPS.items():
        trace=transport.load(root/f'artifacts/{PREFIX}{group}.trace.json')
        transport.require(all('message' not in row and 'messageSha256' in row for row in trace['log']),
                          f'nonportable compiler diagnostics: {group}')
        outputs=trace['outputs']
        descriptors=outputs['o']+([outputs['r'],outputs['rs']] if group else [])
        transport.require(trace['schemaVersion']=='2025-09-10' and trace['synthetic'] is False and
            outputs['m'] is bool(group) and {LEAN, f'lean/{PREFIX}{group}.lean'} <= {k for k,_ in trace['inputs']} and
            [d[16:] for d in descriptors]==list(artifacts),f'incomplete source/companion trace: {group}')
    negative=(root/'proof/omissions.log').read_text()
    transport.require(negative.count('error')==negative.count('Application type mismatch')==3 and
        all(marker in negative for marker in ('Parent (ProtocolSinsemilla.meaning m)','Matches ⋯ f','Exclusions f')),
        'wrong omitted-premise rejection')
    endpoints={}
    ordinary={'propext','Classical.choice','Quot.sound'}
    native={'Zcash.Snark.Keygen.certificate._native.native_decide.ax_1_1',
            'CompElliptic.Curves.Pasta.Pallas.q_nsmul_Gpt._native.native_decide.ax_1_1',
            'CompElliptic.Curves.Pasta.Vesta.p_nsmul_Gpt._native.native_decide.ax_1_1'}
    with_native={'consume','ScopeAt.alternatives','ScopeAt.excluded','ScopeAt.protocol_accounting'}
    for line in (root/'proof/audit.log').open():
        if line.startswith('IRONWOOD-AUDIT ["endpoint",'):
            record=json.loads(line[15:]); name, module, _, axioms, _ = record[1:]
            short=name.removeprefix(MODULE+'.')
            expected=native if short in with_native else set()
            transport.require(name.startswith(MODULE+'.') and module.startswith(MODULE) and short not in endpoints and
                len(axioms)==len(set(axioms)) and set(axioms)-ordinary==expected, f'unexpected proof endpoint or axioms: {name}')
            endpoints[short]=axioms
    transport.require(set(endpoints)==set('direct select localSites RowAt.concreteBytes consume ScopeAt.relation ScopeAt.alternatives ScopeAt.excluded ScopeAt.installed_balance OriginFailure origin_or_failure Creation.source historical_opening CreationRow.modern_opening InsertedAt.extend exclude_repeat exclude_same_note AnchorCut.transport currentTipHandle retiredHandle publishedParent publishedInstalled CreationRow.old_opening ScopeAt.protocol_accounting'.split()),
                      'omitted or substituted lifecycle proof closure')
    return dict(observed=outcomes, endpoints=endpoints, retainedBranch=branch_evidence(root),
                source=CORE, proof=PROOF, producer=PRODUCER, primitiveIndex=transport.load(
                    root/'retained/primitive-handoff-index.json')['sha256'])


def read(root, expected):
    transport.require(transport.archive_files(root)==ROLES|{INDEX},'missing or unexpected qualification roles')
    transport.require(transport.digest(root/INDEX)==expected,'wrong caller-pinned index')
    transport.require((root/INDEX).read_bytes()==index(root),'sealed role identity mismatch')
    result=semantic(root)
    files=transport.load(root/INDEX)['files']
    transport.require(scoped_identity(files,True)==PROOF_IDENTITY, 'unreviewed source, proof or companion bytes')
    transport.require(scoped_identity(files,False)==OBSERVATION_IDENTITY, 'changed original campaign observations')
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--index-sha256',required=True)
    src=p.add_mutually_exclusive_group(required=True)
    src.add_argument('--archive',type=Path); src.add_argument('--directory',type=Path)
    a=p.parse_args()
    if a.archive:
        transport.require(a.archive.stat().st_size<=200_000_000,'archive exceeds bound')
        with tempfile.TemporaryDirectory() as tmp:
            dst=Path(tmp).resolve()/'detached'
            transport.unpack(a.archive,dst,INDEX,a.index_sha256)
            result=read(dst,a.index_sha256)
    else:
        result=read(a.directory.resolve(),a.index_sha256)
    print(encoded(result).decode(),end='')


if __name__=='__main__':
    main()
