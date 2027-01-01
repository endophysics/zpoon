"""Fresh independent native H477 fork observations and relocatable input custody.

H0..105 are checkpoint-admitted, not semantically verified. H106..478 are
submitted independently to Zebra's semantic commit route in each session.
This observes native forward construction, not native rollback. The snapshot
is exactly what the native protocol exposes, not a claim that it exports every
internal Zebra state coordinate.
"""
from __future__ import annotations

import hashlib
from itertools import islice
import json
from pathlib import Path
import shutil

from nu8_native_controls import Native, MANIFEST_SHA256, INDEX_SHA256, MANIFEST_SHA_PROFILE, SOURCE_PIN
from source_identity import vendor_content
from branch_sessions import executables
from report_transport import array, identical
from historical_difficulty_vectors import decode_compact
from utxo_provenance_reference import read_original
from sapling_recovery_transport import load_pinned_script_frames

AUTHORITY = 'b77442ec93db2bfe8c956cb5fdcf275ae6d7b8166cc175597e3e8b48fa696b6a'
FILES = ('initialize.jsonl', 'script-history.input.jsonl', 'script-fork.input.jsonl')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def identity(path):
    with path.open('rb') as stream:
        return {'bytes': path.stat().st_size, 'sha256': hashlib.file_digest(stream, 'sha256').hexdigest()}


def put(path, obj):
    path.write_text(json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n')


def lines(path):
    with path.open('rb') as stream:
        return [json.loads(line) for line in stream]


def frame_raw(frame):
    request = frame['request']
    raw = bytes.fromhex(request['sourceHex'])
    require(request['start'] == 0 and request['limit'] == len(raw), 'frame is not an entire original block')
    return raw


def inputs(directory):
    """Independently bind every witness to the pinned capsule and corpus."""
    manifest_bytes = (directory / 'script-vm-capsule.json').read_bytes()
    require(digest(manifest_bytes) == AUTHORITY, 'wrong Script capture authority')
    authority = json.loads(manifest_bytes)
    for name in FILES:
        require(identity(directory / name) == authority['roles']['output/history/' + name], 'capture changed: ' + name)
    manifest_bytes = (directory / 'corpus/manifest.json').read_bytes()
    require(digest(manifest_bytes) == MANIFEST_SHA256, 'wrong corpus manifest')
    manifest = json.loads(manifest_bytes)
    index_bytes = (directory / 'corpus/prefix.index.jsonl').read_bytes()
    require(digest(index_bytes) == INDEX_SHA256 == manifest['indexSha256'], 'wrong corpus index')
    require(manifest['sourcePin'] == SOURCE_PIN and manifest['profileSha256'] == MANIFEST_SHA_PROFILE, 'wrong native authority')
    require(identity(directory / 'profile.json')['sha256'] == MANIFEST_SHA_PROFILE, 'wrong profile')
    rows = [json.loads(line) for line in index_bytes.splitlines()]
    require(len(rows) >= 484 and [r['height'] for r in rows[:484]] == list(range(484)), 'invalid prefix inventory')
    original = {}
    for frame in load_pinned_script_frames(directory):
        name = frame['request']['id']
        if name.startswith('original-'):
            h = int(name.removeprefix('original-'))
            require(h not in original, 'duplicate original frame')
            original[h] = frame
    fork_frames = load_pinned_script_frames(directory, 'script-fork.input.jsonl')
    forks = [f for f in fork_frames if f['request']['id'] == 'fork-valid-accepted']
    invalid = [f for f in fork_frames if f['request']['id'] == 'fork-bad-v5-vm']
    require(len(forks) == len(invalid) == 1 and all(h in original for h in range(1, 484)),
            'missing original fork witnesses')
    alternate, invalid = forks[0], invalid[0]
    received = manifest['receivedAt']
    for h in range(484):
        path = (directory / 'corpus' / rows[h]['path']).resolve()
        require(path.is_relative_to((directory / 'corpus').resolve()), 'corpus path escapes capsule')
        raw = path.read_bytes()
        require(digest(raw) == rows[h]['rawSha256'], f'wrong H{h} corpus bytes')
        if h:
            require(frame_raw(original[h]) == raw and original[h]['receivedAt'] == received, f'wrong H{h} frame')
    raw = frame_raw(alternate)
    alt = read_original(raw)
    require(alternate['receivedAt'] == received and alt.parent_hash == rows[477]['blockHash'] and
            alt.block_hash != rows[478]['blockHash'] and digest(raw) != rows[478]['rawSha256'],
            'alternative is not a distinct sibling of original H478')
    bad = read_original(frame_raw(invalid))
    require(invalid['receivedAt'] == received and bad.parent_hash == rows[477]['blockHash'] and
            bad.block_hash not in (rows[478]['blockHash'], alt.block_hash), 'wrong invalid sibling')
    init, = lines(directory / 'initialize.jsonl')
    profile = json.loads((directory / 'profile.json').read_bytes())
    require(init['profileSha256'] == MANIFEST_SHA_PROFILE and init['consensus'] == profile['consensus'] and
            init['profileId'] == profile['profileId'], 'initialization/profile mismatch')
    return rows, original, alternate, invalid, alt.block_hash


class CapturedNative(Native):
    def __init__(self, binary, corpus, profile, directory, rows):
        self.capture_path = directory.parent / (directory.name + '.jsonl')
        self.capture = self.capture_path.open('w')
        try:
            super().__init__(binary, corpus, profile, directory, rows)
        except BaseException:
            self.capture.close()
            raise

    def send(self, command, **fields):
        putline = {'direction': 'request', 'frame': {'schemaVersion': 2, 'command': command, **fields}}
        self.capture.write(json.dumps(putline, separators=(',', ':')) + '\n')
        self.capture.flush()
        super().send(command, **fields)

    def receive(self):
        result = super().receive()
        self.capture.write(json.dumps({'direction': 'response', 'frame': result}, separators=(',', ':')) + '\n')
        self.capture.flush()
        return result

    def close(self):
        try:
            super().close()
        finally:
            self.capture.close()

    def snapshot_full(self):
        self.send('snapshot')
        frames = [self.receive()]
        while frames[-1].get('outcome') != 'snapshot_end':
            frames.append(self.receive())
        return decode_snapshot(frames)


def decode_snapshot(frames):
    require(len(frames) >= 2 and frames[0].get('outcome') == 'snapshot_begin' and
            frames[0].get('schemaVersion') == 2 and frames[-1].get('outcome') == 'snapshot_end' and
            set(frames[-1]) == {'schemaVersion', 'outcome', 'counts'} and frames[-1]['schemaVersion'] == 2,
            'incomplete native snapshot')
    pages, ordinals = {}, {}
    for frame in islice(frames, 1, len(frames) - 1):
        require(set(frame) == {'schemaVersion', 'outcome', 'component', 'ordinal', 'entries'} and
                frame['schemaVersion'] == 2 and frame['outcome'] == 'snapshot_page' and
                isinstance(frame['component'], str) and type(frame['ordinal']) is int and
                array(frame['entries']) and 0 < len(frame['entries']) <= 256, 'bad snapshot page')
        key = frame['component']
        require(frame['ordinal'] == ordinals.get(key, 0), 'bad snapshot ordinal')
        ordinals[key] = frame['ordinal'] + 1
        pages.setdefault(key, []).extend(frame['entries'])
    counts = frames[-1]['counts']
    require(isinstance(counts, dict) and all(isinstance(k, str) and type(n) is int and n >= 0
                                             for k, n in counts.items()) and
            set(pages) <= set(counts) and all(len(pages.get(k, [])) == n for k, n in counts.items()),
            'bad snapshot counts')
    return {'begin': frames[0], 'components': {k: pages.get(k, []) for k in counts}, 'end': frames[-1]}


def replay_capture(path, rows, alternate, alternate_hash, branch):
    """Reconsume every recorded request, response and full snapshot in order."""
    events = iter(lines(path))
    def event(direction):
        item = next(events, None)
        require(item is not None and item['direction'] == direction, 'truncated or reordered native capture')
        return item['frame']
    def exchange(command, **fields):
        require(event('request') == {'schemaVersion': 2, 'command': command, **fields}, 'native request mismatch')
        reply = event('response')
        require(reply.get('schemaVersion') == 2, 'native reply schema')
        return reply
    hello = exchange('hello')
    require(hello.get('outcome') == 'ok' and hello.get('profileSha256') == MANIFEST_SHA_PROFILE and
            hello.get('sourcePin') == SOURCE_PIN and hello.get('parent') ==
            {'height': 105, 'hash': rows[105]['blockHash']}, 'wrong native initialization')
    directory = path.parent / 'corpus'
    for h in range(106, 478):
        raw = (directory / rows[h]['path']).read_bytes()
        reply = exchange('validate', rawBlock=raw.hex(), commit=True)
        require(reply == {'schemaVersion': 2, 'outcome': 'accepted', 'stage': 'commit', 'reasonCode': 'ok',
                          'height': h, 'blockHash': rows[h]['blockHash']}, f'H{h} native commit failed: {reply}')
    def snapshot(height, tip):
        require(event('request') == {'schemaVersion': 2, 'command': 'snapshot'}, 'missing snapshot request')
        frames = [event('response')]
        while frames[-1].get('outcome') != 'snapshot_end':
            frames.append(event('response'))
        result = decode_snapshot(frames)
        state = result['begin']['state']
        require(state['height'] == height and state['tip'] == tip, 'wrong snapshot tip')
        return result
    ancestor = snapshot(477, rows[477]['blockHash'])
    raw = ((directory / rows[478]['path']).read_bytes() if branch == 'original' else frame_raw(alternate))
    tip = rows[478]['blockHash'] if branch == 'original' else alternate_hash
    reply = exchange('validate', rawBlock=raw.hex(), commit=True)
    require(reply == {'schemaVersion': 2, 'outcome': 'accepted', 'stage': 'commit', 'reasonCode': 'ok',
                      'height': 478, 'blockHash': tip}, f'{branch} H478 native commit failed: {reply}')
    child = snapshot(478, tip)
    require(exchange('close').get('outcome') == 'closed' and next(events, None) is None, 'incomplete native close')
    return ancestor, child


def run(root, output, authority, corpus):
    root, output, authority, corpus = map(lambda p: Path(p).resolve(), (root, output, authority, corpus))
    output.mkdir(parents=True, exist_ok=False)
    for source, name in [(authority / 'script-vm-capsule.json', 'script-vm-capsule.json'),
                         *((authority / 'output/history' / n, n) for n in FILES),
                         (root / 'profiles/configured-regtest-nu7.json', 'profile.json')]:
        shutil.copyfile(source, output / name)
    dest = output / 'corpus'
    dest.mkdir()
    for name in ('manifest.json', 'prefix.index.jsonl'):
        shutil.copyfile(corpus / name, dest / name)
    require(identity(dest / 'prefix.index.jsonl')['sha256'] == INDEX_SHA256, 'wrong corpus index')
    rows = lines(dest / 'prefix.index.jsonl')
    for row in rows[:484]:
        relative = Path(row['path'])
        require(not relative.is_absolute() and '..' not in relative.parts, 'unsafe corpus path')
        target = dest / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(corpus / relative, target)
    rows, original, alternate, invalid, alt_hash = inputs(output)
    put(output / 'original-frames.json', [original[h] for h in range(1, 484)])
    put(output / 'alternative-frame.json', alternate)
    put(output / 'invalid-frame.json', invalid)
    binary = output / 'historical-canopy-reference'
    shutil.copy2(executables(root)[-1], binary)
    source = output / 'native-source'
    source.mkdir()
    for name in ('Cargo.toml', 'Cargo.lock'):
        shutil.copyfile(root / 'crates/offline-native' / name, source / name)
    shutil.copytree(root / 'crates/offline-native/src', source / 'src')
    shutil.copytree(root / 'crates/validation-core', source / 'validation-core',
                    ignore=shutil.ignore_patterns('target', '.git'))
    for name in ('rust-toolchain.toml', 'toolchains.lock.toml', 'requirements/vendor-zebra.json'):
        target = source / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / name, target)
    vendor = json.loads((source / 'requirements/vendor-zebra.json').read_bytes())
    require(vendor == {'schemaVersion': 1, 'revision': SOURCE_PIN, 'fileCount': 1642,
                       'contentSha256': '54298fbdcc7923954d28ff78a3d29dfbd85c8b365d090d7c5285997c5490b44c'},
            'unexpected Zebra vendor pin')
    require(vendor_content(root / 'vendor/zebra') == (vendor['fileCount'], vendor['contentSha256']),
            'actual Zebra source differs from pinned vendor')
    metadata = {'scope': 'two fresh native constructions; H0..105 checkpoint admission, H106..478 semantic commit; native snapshot is the available observation, not native rollback; supplied historical Sapling recovery traces are supplemental independent reference results, not fresh native evidence',
                'sourcePin': SOURCE_PIN, 'vendorTreeObserved': vendor, 'binary': identity(binary),
                'sourceFiles': {p.relative_to(source).as_posix(): identity(p) for p in sorted(source.rglob('*')) if p.is_file()},
                'binarySourceBinding': 'binary identity observed; build reproducibility is not established by this capture'}
    put(output / 'custody.json', metadata)
    for branch in ('original', 'alternative'):
        native = CapturedNative(binary, dest, output / 'profile.json', output / ('native-' + branch), rows)
        try:
            for h in range(106, 478):
                reply = native.validate((dest / rows[h]['path']).read_bytes().hex())
                require(reply.get('outcome') == 'accepted' and reply.get('height') == h and
                        reply.get('blockHash') == rows[h]['blockHash'], f'H{h} native commit failed: {reply}')
            native.snapshot_full()
            raw = (dest / rows[478]['path']).read_bytes() if branch == 'original' else frame_raw(alternate)
            reply = native.validate(raw.hex())
            require(reply.get('outcome') == 'accepted' and reply.get('height') == 478 and
                    reply.get('blockHash') == (rows[478]['blockHash'] if branch == 'original' else alt_hash),
                    f'{branch} native commit failed: {reply}')
            native.snapshot_full()
        finally:
            native.close()
    for branch in ('original', 'alternative'):
        ancestor, child = replay_capture(output / ('native-' + branch + '.jsonl'), rows, alternate, alt_hash, branch)
        put(output / (branch + '-h477.json'), ancestor)
        put(output / (branch + '-h478.json'), child)
    return check(output)


def check(output):
    output = Path(output).resolve(strict=True)
    rows, original, alternate, invalid, alt_hash = inputs(output)
    require(json.loads((output / 'original-frames.json').read_bytes()) == [original[h] for h in range(1, 484)] and
            json.loads((output / 'alternative-frame.json').read_bytes()) == alternate and
            json.loads((output / 'invalid-frame.json').read_bytes()) == invalid, 'derived input witnesses changed')
    metadata = json.loads((output / 'custody.json').read_bytes())
    require(metadata['sourcePin'] == SOURCE_PIN and identity(output / 'historical-canopy-reference') == metadata['binary'], 'binary custody changed')
    source = output / 'native-source'
    observed = {p.relative_to(source).as_posix(): identity(p) for p in sorted(source.rglob('*')) if p.is_file()}
    require(observed == metadata['sourceFiles'], 'native source custody changed')
    vendor = json.loads((source / 'requirements/vendor-zebra.json').read_bytes())
    require(vendor == {'schemaVersion': 1, 'revision': SOURCE_PIN, 'fileCount': 1642,
                       'contentSha256': '54298fbdcc7923954d28ff78a3d29dfbd85c8b365d090d7c5285997c5490b44c'} and
            metadata['vendorTreeObserved'] == vendor, 'unexpected Zebra vendor pin')
    snapshots = {}
    for branch in ('original', 'alternative'):
        ancestor, child = replay_capture(output / ('native-' + branch + '.jsonl'), rows, alternate, alt_hash, branch)
        for height, state in ((477, ancestor), (478, child)):
            path = output / f'{branch}-h{height}.json'
            require(json.loads(path.read_bytes()) == state, 'derived native snapshot changed')
            snapshots[f'{branch}_h{height}'] = str(path)
    require(json.loads(Path(snapshots['original_h477']).read_bytes()) ==
            json.loads(Path(snapshots['alternative_h477']).read_bytes()), 'fresh native common cuts differ')
    return {'initialize': str(output / 'initialize.jsonl'), 'original_frames': str(output / 'original-frames.json'),
            'alternative_frame': str(output / 'alternative-frame.json'), 'invalid_frame': str(output / 'invalid-frame.json'),
            'snapshots': snapshots,
            'original_tip': rows[478]['blockHash'], 'alternative_tip': alt_hash,
            'custody': str(output / 'custody.json'), 'scope': metadata['scope']}


def compare(native_dict, states, *, names=None):
    """Compare the actor's complete observations to every available native field.

    Native's Sprout/Sapling hash collections are sets, so their independently
    observed map value is the key itself. Native does not export arbitrary
    dormant-pool payloads, and its history metadata exposes root/counts/peaks,
    not every internal history cache coordinate.
    """
    if names is None:
        names = ('original_h477', 'alternative_h477', 'original_h478', 'alternative_h478')
    require(isinstance(states, dict) and set(states) == set(names), 'wrong comparison state inventory')
    initial, = lines(Path(native_dict['initialize']))
    expected_profile = {'profileId': initial['profileId'], 'profileSha256': initial['profileSha256'],
                        'zebraCompatible': initial['zebraCompatible'], 'consensus': initial['consensus']}

    def canonical(value):
        return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)

    def equal(actual, expected, label):
        require(identical(actual, expected), label + ': native/actor difference')

    def keyed(rows, label):
        require(array(rows), label + ': missing map')
        result = {}
        for pair in rows:
            require(isinstance(pair, list) and len(pair) == 2, label + ': malformed map entry')
            key = canonical(pair[0])
            require(key not in result, label + ': duplicate map key')
            result[key] = pair[1]
        return result

    def native_pairs(name, entries):
        if name == 'utxos':
            return [[[item['hash'], item['index']], item] for item in entries]
        if name == 'sproutAnchors':
            return [[item['root'], item] for item in entries]
        if name == 'prefix':
            return [[item['height'], item] for item in entries]
        if name in ('orchardAnchors', 'orchardNullifiers', 'ironwoodAnchors', 'ironwoodNullifiers'):
            return [[item['key'], item['value']] for item in entries]
        return [[item, item] for item in entries]

    maps = ('utxos', 'sproutAnchors', 'sproutNullifiers', 'saplingAnchors', 'saplingNullifiers',
            'orchardAnchors', 'orchardNullifiers', 'ironwoodAnchors', 'ironwoodNullifiers', 'prefix')
    results = {}
    for name in names:
        actor = states[name]
        require(isinstance(actor, dict) and set(actor) ==
                {'snapshot', 'modern', 'saplingActive', 'nsmRaw', 'profile', 'maps', 'headerWork'},
                name + ': incomplete actor state')
        equal(actor['profile'], expected_profile, name + '.profile')
        native = json.loads(Path(native_dict['snapshots'][name]).read_bytes())
        observed = decode_snapshot(actor['snapshot'])
        equal(observed['begin'], native['begin'], name + '.snapshot metadata and stored reserve')
        equal(observed['end'], native['end'], name + '.snapshot counts')
        meta, components = native['begin']['state'], native['components']
        equal(actor['nsmRaw'], native['begin']['storedNsmValueBalance'], name + '.stored reserve')
        activation = expected_profile['consensus']['activations']['sapling']
        equal(actor['saplingActive'], activation is not None and meta['height'] >= activation, name + '.Sapling activation')
        require(isinstance(actor['maps'], dict) and set(actor['maps']) == set(maps), name + ': map inventory')
        for component in ('headers', 'historyPeaks'):
            equal(observed['components'][component], components[component], name + '.' + component)
        equal(actor['headerWork'], [(1 << 256) // (decode_compact(h['nBits']) + 1)
                                    for h in components['headers']], name + '.derivedHeaderWork')
        for component in maps:
            if component not in components:
                continue
            native_map = keyed(native_pairs(component, components[component]), name + '.native.' + component)
            actor_map = keyed(actor['maps'][component], name + '.actor.' + component)
            snapshot_map = keyed(native_pairs(component, observed['components'][component]),
                                 name + '.snapshot.' + component)
            equal(actor_map, native_map, name + '.maps.' + component)
            equal(snapshot_map, native_map, name + '.snapshot.' + component)

        modern = actor['modern']
        require(isinstance(modern, dict) and set(modern) ==
                {'schemaVersion', 'height', 'tip', 'profileSha256', 'pools', 'counts', 'pages'},
                name + ': malformed modern observation')
        equal([modern['schemaVersion'], modern['height'], modern['tip'], modern['profileSha256']],
              [2, meta['height'], meta['tip'], meta['profileSha256']], name + '.modern identity')
        require(set(modern['pools']) == {'orchard', 'ironwood'}, name + ': modern pool inventory')
        modern_frames = [{'schemaVersion': 2, 'outcome': 'snapshot_begin'}, *modern['pages'],
                         {'schemaVersion': 2, 'outcome': 'snapshot_end', 'counts': modern['counts']}]
        modern_pages = decode_snapshot(modern_frames)['components']
        expected_modern = {'orchardAnchors', 'orchardNullifiers', 'ironwoodAnchors', 'ironwoodNullifiers'}
        require(set(modern_pages) == expected_modern, name + ': modern page inventory')
        for pool in ('orchard', 'ironwood'):
            pool_meta = modern['pools'][pool]
            require(set(pool_meta) == {'active', 'root', 'frontier', 'leafCount', 'valueBalance'},
                    name + ': malformed modern pool')
            active = pool not in meta['inactiveComponents']
            equal(pool_meta['active'], active, name + '.' + pool + '.active')
            if active:
                for field in ('root', 'frontier', 'leafCount', 'valueBalance'):
                    equal(pool_meta[field], meta[pool + field[0].upper() + field[1:]], name + '.' + pool + '.' + field)
            for suffix in ('Anchors', 'Nullifiers'):
                component = pool + suffix
                page_map = keyed(native_pairs(component, modern_pages[component]), name + '.modern.' + component)
                equal(page_map, keyed(actor['maps'][component], name + '.maps.' + component),
                      name + '.modern map consistency.' + component)
                if active:
                    equal(page_map, keyed(native_pairs(component, components[component]), name + '.native.' + component),
                          name + '.modern native map.' + component)
        results[name] = {'height': meta['height'], 'tip': meta['tip'],
                         'snapshotSha256': digest(canonical(native).encode()),
                         'comparedMapEntries': {k: len(components[k]) for k in maps if k in components}}
    return {'status': 'passed', 'states': results,
            'scope': 'native exported snapshot metadata, ordered headers and history peaks, and all available exact map keys and values',
            'limitations': [f"H0..105 checkpoint admitted, H106..{max(x['height'] for x in results.values())} semantically committed",
                            'native forward reconstruction does not test native rollback',
                            'dormant modern pool metadata and maps have no native observation',
                            'native history export omits internal cache coordinates; Sapling activation is derived from the pinned profile']}
