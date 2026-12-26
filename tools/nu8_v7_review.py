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
CORE = 'd711548a03c91e401ebd98c826fb7db53d1ddb63'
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
}
COMMON = ('requests.jsonl','stdout.jsonl','observer.jsonl','suffix.json','stderr')
ROLES = {f'{role}/{n}' for role, files in {
    'funded-run': COMMON+('identity.json','funded.json'),
    'ironwood-positive': COMMON+('execution.json','ironwood-spend.raw','issued.json','fixture.json','signing.jsonl',
                                 'compressions.json','ironwood-spend.mining.json'),
    'orchard-positive': COMMON+('execution.json','historical-link.json','historical-creator.raw'),
    'freshness': COMMON+('execution.json','scope.json','observed.json', *[f'{n}.{e}' for n in freshness.NAMES_NEGATIVE
                                                             for e in ('raw','mining.json')]),
    'proof': ('audit.log','lifecycle-proof.log','public-client.log','model-controls.log','private-artifacts.log'),
    'retained': ('selection-readback.json','selection-seal.json','primitive-handoff-index.json'),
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
    return encoded(dict(schema='zpoon-v7-lifecycle-v1', producer=PRODUCER, source=CORE,
        files={name:dict(bytes=(root/name).stat().st_size, sha256=transport.digest(root/name)) for name in sorted(ROLES)}))


def same_inputs(root, identity, names):
    for key, name in zip(('genesis','advance','profile'),names,strict=True):
        path=root/'inputs'/name
        sha=transport.digest(path)
        transport.require(sha==INPUT_PINS[name] and identity[key]==dict(bytes=path.stat().st_size,sha256=sha),
                          f'wrong pinned original input: {name}')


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
        '@consume :' in (root/'proof/public-client.log').read_text() and
        'inventory and permissive-path model controls passed' in (root/'proof/model-controls.log').read_text(), 'missing Lean check results')
    for group, artifacts in GROUPS.items():
        trace=transport.load(root/f'artifacts/{PREFIX}{group}.trace.json')
        outputs=trace['outputs']
        descriptors=outputs['o']+([outputs['r'],outputs['rs']] if group else [])
        transport.require(trace['schemaVersion']=='2025-09-10' and trace['synthetic'] is False and
            outputs['m'] is bool(group) and {LEAN, f'lean/{PREFIX}{group}.lean'} <= {k for k,_ in trace['inputs']} and
            [d[16:] for d in descriptors]==list(artifacts),f'incomplete source/companion trace: {group}')
    endpoints={}
    for line in (root/'proof/audit.log').open():
        if line.startswith('IRONWOOD-AUDIT ["endpoint",'):
            record=json.loads(line[15:]); name, module, _, axioms, _ = record[1:]
            transport.require('sorryAx' not in axioms and name.startswith(MODULE+'.') and module.startswith(MODULE),f'unexpected proof endpoint: {name}')
            endpoints[name.removeprefix(MODULE+'.')]=axioms
    transport.require(set(endpoints)==set('direct select localSites RowAt.concreteBytes consume ScopeAt.relation ScopeAt.alternatives ScopeAt.excluded ScopeAt.installed_balance OriginFailure origin_or_failure Creation.source historical_opening CreationRow.modern_opening InsertedAt.extend exclude_repeat exclude_same_note AnchorCut.transport currentTipHandle retiredHandle publishedParent'.split()),
                      'omitted or substituted lifecycle proof closure')
    branch=transport.load(root/'retained/selection-readback.json')
    transport.require(branch['commonHeight']==505 and branch['state']['late']==branch['state']['live-h601'] and
                       branch['state']['alternate-h600']!=branch['state']['live-h601'], 'retained branch facts changed')
    return dict(observed=outcomes, endpoints=endpoints, retainedBranch=branch, source=CORE, producer=PRODUCER)


def read(root, expected):
    transport.require(transport.archive_files(root)==ROLES|{INDEX},'missing or unexpected qualification roles')
    transport.require(transport.digest(root/INDEX)==expected,'wrong caller-pinned index')
    transport.require((root/INDEX).read_bytes()==index(root),'sealed role identity mismatch')
    return semantic(root)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--index-sha256',required=True)
    src=p.add_mutually_exclusive_group(required=True)
    src.add_argument('--archive',type=Path); src.add_argument('--directory',type=Path)
    a=p.parse_args()
    if a.archive:
        transport.require(a.archive.stat().st_size<=200_000_000,'archive exceeds bound')
        with tempfile.TemporaryDirectory() as tmp:
            dst=Path(tmp)/'detached'
            transport.unpack(a.archive,dst,INDEX,a.index_sha256)
            result=read(dst,a.index_sha256)
    else:
        result=read(a.directory.resolve(),a.index_sha256)
    print(encoded(result).decode(),end='')


if __name__=='__main__':
    main()
