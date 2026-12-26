"""Select the small retained/new qualification slice by identity, not workstation path."""
from hashlib import file_digest, sha256
import json
from pathlib import Path
import subprocess

from nu8_route_compare import compare_attempt, digest, header, hex_bytes, require, wire

ROOT = Path(__file__).resolve().parents[2]
ISSUE = 'issued/core'
NOTES = ISSUE + '/sessions/notes/native'
OLDER = 'parallel-regression/older-native-serial'
PRODUCER = '5faf02e9e6055ea7882a69dee120a2aa8b08d034470b4da0c3bb2b97f189bdac'
PREFIX = {
    'profile': ('source', 'profiles/configured-regtest-nu7.json', 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'),
    'initialize': ('transition', 'Prefix-complete/initialize.jsonl', '1f5cbda8e0e0e43d425578c078ba265feb8056af09dfa33e4c578c3300b1ec76'),
    'advance': ('transition', 'Prefix-complete/advance.jsonl', 'f976bcaccde6d97deffa52a78332d7df5e831378db104052fa174f833f9de268'),
}
RETAINED = {
    'h600': (NOTES, 1, '6a25f386caff1c13232828c2dc7b8c2632285bd65756e92a7f24e95357de681c', 'ef70bdfe0137ff22ab8140e4fe7cc3490243586893b6b9b1994a0ad39c79c96c'),
    'h601': (NOTES, 2, '9385f50ad7f6df709c4eb15bb5be9e4521d905c39eeaee002fc69e6567783e84', 'cb7461ffd875a622f28048cd068629280acfd477992d9f7771ecf929dacb5421'),
    'h602': (NOTES, 3, '5ac6fdba38fe80667f62ebc191bbca2f30a936729974b76d4bac0d5312cf4882', '08672e72173137549a5b274d408d75d8ae62c188ca7d94f72f585c9b3f6debc8'),
    'retained-older': (OLDER, 5, '4e0c5f1a8b3816257a090150e85d45b9f4d7aff39eda6d558f766d9e181e441d', '1625b3b5a97e59af1cb9709f17098412367817e8c2c277b4dcd0aa53b4c139b0'),
    'retained-shielded': (NOTES, 5, '10702b44e8657eac0af99f14b48eab84ed54419fe5d3cd13a1d63608a1e85ef5', '45e4757a6fa2a49d0e8612ba23a2cfd42a99a53eaa17c1e2635a4e168a3cfd4d'),
}
ROLE_LAYOUT = {
    'sha': (1, 'sha256-batch'), 'blake': (1, 'blake2b256-batch'),
    'native': (2, 'historical-canopy-reference'), 'pq': (3, 'bonsai-native'), 'shielded': (4, 'shielded-native'),
}
BASE = ('h600', 'h601', 'h602')
FRESH = ('mixed', 'successor', 'replacement', 'replacement-successor', 'action-invalid',
         'binding-invalid', 'proof-invalid', 'action-repeated', 'shielded-only')
FAILURES = {'action-invalid': 'actionSignature', 'binding-invalid': 'binding',
            'proof-invalid': 'aggregateProof', 'action-repeated': 'actionSignature'}


def load(path):
    return json.loads(path.read_bytes())


def file_info(path):
    with path.open('rb') as f:
        return {'sha256': file_digest(f, 'sha256').hexdigest(), 'bytes': path.stat().st_size}


def local(root, name):
    rel = Path(name)
    require(not rel.is_absolute() and '..' not in rel.parts, 'non-relocatable input')
    path = (root / rel).resolve(strict=True)
    require(path.is_relative_to(root.resolve()) and path.is_file(), f'foreign qualification input: {name}')
    return path


def pinned(root, name, pin):
    path = local(root, name)
    require(file_info(path)['sha256'] == pin, f'identity of {name}')
    return path


def retained(broader):
    observations = {}
    cases = {}
    for name, (directory, step, q_pin, r_pin) in RETAINED.items():
        q = load(pinned(broader, f'{directory}/{step}.request.json', q_pin))
        r = load(pinned(broader, f'{directory}/{step}.json', r_pin))
        frame, = q['blocks']
        attempt, = r['attempts']
        require(r['status'] == 'ok' and r['progress'] == 1 and r['generation'] == q['generation'] + 1 and
                r['session'] == q['session'] and r['issued'][0] == q['generation'], 'retained publication')
        raw = hex_bytes(frame['sourceHex'])
        observed = compare_attempt(attempt, raw, frame['receivedAt'], q['generation'], enabled=False)
        state = r['observed']
        head = state['historical']['snapshot'][0]['state']
        require(head['tip'] == header(raw), 'retained published tip')
        observations[name] = dict(observed, block=header(raw), source=sha256(raw).hexdigest(),
                                  state=digest(state), height=r['height'], request=q_pin, response=r_pin)
        cases[name] = {'frame': frame, 'raw': raw, 'height': r['height'], 'tip': header(raw),
                       'parent': raw[4:36][::-1].hex(), 'state': digest(state)}
    require({s['version'] for s in observations['retained-older']['native']} & {5, 6}, 'missing older signature case')
    require({(s['transaction'], s['pool']) for s in observations['retained-shielded']['native']} ==
            {(1, 'orchard'), (1, 'ironwood')}, 'missing retained shielded-only case')
    return cases, observations


def setup(broader, transition, *, verify_programs=True):
    roots = {'source': ROOT, 'transition': transition}
    prefix = {role: pinned(roots[root], path, pin) for role, (root, path, pin) in PREFIX.items()}
    prior = load(pinned(broader, ISSUE + '/producer.json', PRODUCER))
    paths, use = {}, {}
    for role, (slot, basename) in ROLE_LAYOUT.items():
        identity = {k: prior['programs'][role][k] for k in ('sha256', 'bytes')}
        if verify_programs:
            p = pinned(broader, f'providers/target-{slot}/release/{basename}', identity['sha256'])
            require(p.stat().st_size == identity['bytes'], f'provider size {role}')
            paths[role] = p
        use[role] = {**identity, 'name': basename, 'architecture': prior['architecture'][role],
                     'build': prior['providerCommands'][slot - 1], 'buildLog': prior['providerLogs'][slot - 1]}
    dependencies = {}
    for path in ('Cargo.lock', '.cargo/config.toml', 'crates/offline-native/Cargo.lock',
                 'crates/bonsai-native/Cargo.lock', 'crates/shielded-native/Cargo.lock'):
        identity = prior['external']['maintained'][path]
        # The executable can be reused only at the retained identity. The
        # runtime also consumes the current Bonsai lock, which must match.
        if path == 'crates/bonsai-native/Cargo.lock':
            pinned(ROOT, path, identity['sha256'])
        dependencies[path] = identity
    cases, old = retained(broader)
    previous = {'scope': 'Previously issued native observations; not an opted-in runtime verdict',
                'producer': PRODUCER, 'base': prior['base'], 'providerClosure': prior['providers'],
                'vendor': prior['vendor'], 'rust': prior['rust'], 'programs': use,
                'dependencies': dependencies, 'initialize': PREFIX['initialize'][2], 'advance': PREFIX['advance'][2],
                'profile': PREFIX['profile'][2], 'rootHeight': 599, 'legacyH600': True, 'observations': old}
    return prefix, paths, cases, previous


def new_cases(folder, cases, manifest_pin=None):
    manifest_path = local(folder, 'manifest.json')
    ident = file_info(manifest_path)
    if manifest_pin is not None:
        require(ident['sha256'] == manifest_pin, 'fresh fixture manifest identity')
    records = load(manifest_path)['cases']
    cases = dict(cases)
    receipts = {}
    for name in FRESH:
        row = records[name]
        source = pinned(folder, row['file'], row['sha256'])
        raw = source.read_bytes()
        parent, tip = raw[4:36][::-1].hex(), header(raw)
        when = row['receivedAt']
        require(type(when) is int and when >= int.from_bytes(raw[100:104], 'little'), 'genuine receivedAt')
        require(parent == row['parent'] and tip not in {c['tip'] for c in cases.values()}, 'genuine source parent / distinct candidate')
        expected = 'rejected' if name in FAILURES else 'ok'
        require(row['status'] == ('shielded authorization' if name in FAILURES else 'ok'), 'genuine fixture disposition')
        failure = row.get('firstFailed')
        if name in FAILURES:
            require(failure == dict(transaction=2, pool='orchard', role=FAILURES[name],
                                    index=1 if FAILURES[name] == 'actionSignature' else None), 'genuine failure site')
        native = local(folder, row['native'])
        sidecar = load(native)
        require(sidecar['commitment'] == row['sha256'], 'source-qualified producer sidecar')
        receipts[name] = {'file': row['file'], 'source': file_info(source),
                          'native': {'file': row['native'], **file_info(native)}, 'height': row['height'], 'status': expected,
                          'failure': failure, 'parent': parent, 'tip': tip, 'receivedAt': when}
        cases[name] = dict(frame={'sourceHex': raw.hex(), 'receivedAt': when}, raw=raw, parent=parent,
                           tip=tip, height=row['height'], failure=failure, history=row.get('historyChild'),
                           native=sidecar['shielded'])
        if name == 'shielded-only':
            require(row.get('zeroTransparent') is True, 'missing fully shielded expectation')
            receipts[name]['zeroTransparent'] = True
    for name in FRESH:
        parent = {'successor': 'mixed', 'replacement-successor': 'replacement'}.get(name, 'h602')
        require(cases[name]['parent'] == cases[parent]['tip'] and cases[name]['height'] == cases[parent]['height'] + 1,
                f'independent continuation/replacement parent for {name}')
    return cases, {'manifest': ident, 'cases': receipts}


def write_capsule(path, cases, prior, fixtures):
    """Seal only the previous observations and case bytes used by this reader."""
    save(path, {'schema': 'nu8-redpallas-route-inputs-v1', 'provider': prior, 'fixtures': fixtures,
                'cases': {name: {k: v for k, v in case.items() if k != 'raw'} for name, case in cases.items()}})


def capsule(path, pin):
    require(file_info(path)['sha256'] == pin, 'detached input capsule identity')
    data = load(path)
    require(data['schema'] == 'nu8-redpallas-route-inputs-v1', 'detached input capsule schema')
    prior, fixtures, cases = data['provider'], data['fixtures'], data['cases']
    require(set(cases) == set(RETAINED) | (set(FRESH) if fixtures else set()), 'detached input case inventory')
    for name, case in cases.items():
        raw = hex_bytes(case['frame']['sourceHex'])
        require(header(raw) == case['tip'] and raw[4:36][::-1].hex() == case['parent'], 'detached candidate lineage')
        if name in RETAINED:
            obs = prior['observations'][name]
            require(sha256(raw).hexdigest() == obs['source'] and case['state'] == obs['state'],
                    'detached prior source and publication identities')
        else:
            obs = fixtures['cases'][name]
            require(sha256(raw).hexdigest() == obs['source']['sha256'] and
                    case['frame']['receivedAt'] == obs['receivedAt'], 'detached fresh source identity')
            if name == 'shielded-only':
                require(obs.get('zeroTransparent') is True, 'detached fully shielded expectation')
        case['raw'] = raw
    return cases, prior, fixtures


def program(exe):
    return dict(file_info(exe), name=exe.name,
                architecture=subprocess.check_output(['file', '-b', str(exe)], text=True).strip())


def build_identity():
    # Use the same Lake environment as the built binaries, from the package root.
    lean = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=ROOT / 'lean', text=True).strip()
    return {'lean': lean, 'lake': subprocess.check_output(['lake', '--version'], cwd=ROOT / 'lean', text=True).strip(),
            'dependencies': file_info(ROOT / 'lean/lake-manifest.json')}


def save(path, value):
    with path.open('xb') as f:
        f.write(wire(value))
