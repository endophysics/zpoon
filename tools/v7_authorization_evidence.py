"""Per-case links and non-cryptographic controls, shared by producer and detached reader."""
import os
import subprocess
import tempfile
from pathlib import Path

from observations import sha256
from review_transport import require
import v7_authorization_mutations as mutations
from v7_digest_json import encoded, equal, load, loads

INDEX = 'le16-65535-65536'
MODEL = ['lake', 'env', 'lean', 'Tests/V7AuthorizationIndex.lean']
DRIVER = 'tools/v7_authorization_overflow.py'
LIMITS = {'stdout': 67108864, 'stderr': 1048576, 'timeout': 60}


def retain(path, value, write):
    if write:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open('xb') as out:
            out.write(encoded(value))
    else:
        require(equal(load(path), value), 'wrong case evidence: ' + path.stem)


def index_control(root, gate, write):
    path = gate / 'model' / (INDEX + '.json')
    expected = [dict(index=i, signatureContext=s, digestIndex=s if i is not None else None)
                for i, s in ((None, []), (0, [0, 0]), (65534, [254, 255]), (65535, [255, 255]), (65536, None))]
    if write:
        run = subprocess.run(MODEL, cwd=root / 'lean', capture_output=True, check=True, timeout=90)
        require(not run.stderr, 'index model emitted diagnostics')
        actual = loads(run.stdout)
    else:
        actual = load(path)['actual']
    require(equal(expected, actual), 'wrong LE16 model results')
    retain(path, dict(id=INDEX, cwd='lean', command=MODEL, exitCode=0, expected=expected, actual=actual,
        rule='protocol/protocol.tex:14088-14090; Required.Counts: count < 65536, last local index at most 65534',
        scope='context encoders only; no large transaction executed'), write)
    return dict(family='model-only', id=INDEX, outcome='checked')


def operational(root, gate, rows, targets, write, probe=None, native=None):
    requests = {r['id']: r['request'] for r in rows}
    controls = {t['id']: t for t in targets}
    ids = ['sapling', 'ironwood']
    expected = [dict(id=ids[0], parent=controls[ids[0]]['proposal']['parent'], error='provider', native=[]),
                controls[ids[1]]]
    for stream, limit in LIMITS.items():
        name = 'provider-' + stream + ('-overflow' if stream != 'timeout' else '')
        path = gate / 'operational' / (name + '.json')
        if write:
            with tempfile.TemporaryDirectory() as work:
                marker = Path(work) / 'progress'
                env = dict(os.environ, ZPOON_V7_NATIVE=str(native), ZPOON_V7_OVERFLOW=stream,
                           ZPOON_V7_MARKER=str(marker))
                actual = mutations.execute([probe, root / DRIVER], root, env, b''.join(encoded(requests[i]) for i in ids))
                progress = marker.read_text()
        else:
            data = load(path)
            actual, progress = data['actual'], data['progress']
        require(progress == ('pending' if stream == 'timeout' else 'threshold') and equal(expected, actual),
                'expected live provider cutoff and healthy continuation: ' + name)
        retain(path, dict(id=name, requests=ids, driver=DRIVER, stream=stream, limit=limit, progress=progress,
                         expected=expected, actual=actual, exitCode=0), write)
        yield dict(family='operational', id=name, outcome='provider-then-healthy')


def link(gate, controls, results, write):
    """All JSONL positions are one-based; SDK array positions are zero-based."""
    campaign = load(gate / 'campaign.json')
    selected = load(controls)
    inputs = {c['id']: dict(c, line=i) for i, c in enumerate(selected['cases'], 1)}
    pointers = {f"{m['id']}-{m['ordinal']}-{m['pool']}": (i, m['id']) for i, m in
                enumerate(load(gate / 'sdk/observed-matrices.json'))}
    faults = {m['fault']: m for m in selected['mutations']}
    lean = {m[0] for m in mutations.FAULTS}
    common = dict(campaignSha256=sha256(gate / 'campaign.json'), controlsSha256=sha256(controls),
                  sourceSha256=campaign['sourceSha256'], contractDigest=campaign['contractDigest'],
                  lineFiles=['requests.jsonl', 'expected.jsonl', 'observed.jsonl'])
    seen = set()
    linked = []
    for row in results:
        name, family = row['id'], row['family']
        require(name not in seen, 'duplicate case id: ' + name)
        seen.add(name)
        entry = campaign['probe']
        detail = {}
        if family == 'mutation':
            spec = faults[name]
            ids = [spec['witness'], spec['preserved']]
            if name in lean:
                artifact = f'lean-mutations/{name}/execution.json'
                entry = 'tools/v7_authorization_mutations.py:run'
            else:
                artifact = f'native-mutations/{name}.json'
                entry = 'tools/v7_native_mutations.py:run'
            detail['fault'] = spec
        elif family == 'consumed-matrix':
            index, case = pointers[name]
            ids = [case]
            entry = 'tools/v7_action_observer.py:observe'
            artifact = 'sdk/observed-matrices.json'
            detail.update(index=index, instrumentation='sdk/summary.json')
        elif family == 'model-only' and name == INDEX:
            ids, entry, artifact = [], MODEL, 'model/' + name + '.json'
        elif row == mutations.SCHEME_CASE:
            ids, entry, artifact = [], selected['schemeControl']['consumer'], f'lean-mutations/{name}/execution.json'
            detail['model'] = selected['schemeControl']
        elif family == 'operational':
            ids, artifact = ['sapling', 'ironwood'], 'operational/' + name + '.json'
            entry = [campaign['probe'][0], DRIVER]
        elif family == 'harness':
            ids, artifact = ['three-pool', 'absent-bundles'], 'harness/' + name + '.json'
            entry = 'tools/v7_authorization_qualification.py:compare'
        elif family == 'receipts':
            ids, artifact = ['three-pool'], 'receipts/' + name + '.json'
            entry = [campaign['probe'][0], 'tools/v7_authorization_faults.py']
            detail['ZPOON_V7_FAULT'] = name
        else:
            ids, artifact = [name], 'observed.jsonl'
        path = 'cases/' + name + '.json'
        retain(gate / path, dict(**row, **common, **detail, entrypoint=entry, artifact=artifact,
                               inputs=[inputs[i] for i in ids]), write)
        linked.append(dict(row, evidence=path))
    require({p.stem for p in (gate / 'cases').iterdir()} == seen, 'different case selection')
    return linked
