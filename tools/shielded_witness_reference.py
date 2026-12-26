"""Check retained historical comparison metadata, not the omitted component bytes."""

from hashlib import sha256
import json
import re

from historical_capture import require
from historical_review_capsule import (
    COMPARABLE_WHOLE_RECEIPTS,
    HISTORICAL_HEADER_CACHE_CAPACITY,
    HISTORICAL_IDENTITY_FIELDS,
    HISTORICAL_SNAPSHOT_COMPONENTS,
    SNAPSHOT_RECEIPT_FIELDS,
)


# Actor-to-source and binary bindings from historical_replay.rs, with the
# revision and archive pins enforced by validation-core/src/historical.rs.
_REFERENCE_PINS = {
    'legacy-reference': ('phgr', 'legacy', '0512e9eb00f97172346e0fac854625d59771e4f7',
                         '715b82587097c760fb0d491bfe3e1f4717215ceadabe7598807d44fc9081119f'),
    'era-reference': ('historical', 'era', '6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d',
                      'f821bdd35612b030c977798cbd13038cc6972eca925d9a66b979f0eb6993ca54'),
    'canopy-reference': ('canopy', 'canopy', '534549fe6b4c851b4785515fd03380cbea9e1a23',
                         '2735cb6ea8c1118cfb96ae29498aa22872f0a04f80bf8dfcc8abc403ec8b93a3'),
}
_SOURCE_ROLES = {pin[0] for pin in _REFERENCE_PINS.values()}
_UPGRADES = ('overwinter', 'sapling', 'blossom', 'heartwood', 'canopy', 'nu5',
             'nu6', 'nu6_1', 'nu6_2', 'nu6_3', 'nu7')

# Ironwood adds the last three identity fields at NU6.3.
_BASE_IDENTITY = HISTORICAL_IDENTITY_FIELDS[:-3]
_HASH32 = re.compile(r'[0-9a-f]{64}')
_EMPTY_SHA256 = sha256(b'').hexdigest()
_HEX_BYTES = re.compile(r'(?:[0-9a-f]{2})*')
_CHAIN_WORK = re.compile(r'0|[1-9][0-9]{0,127}')
_U64_MAX = (1 << 64) - 1
_I64_MAX = (1 << 63) - 1


def _fields(value, expected, path):
    require(type(value) is dict, f'{path}: expected an object')
    if value.keys() != expected:
        missing = expected - value.keys()
        extra = value.keys() - expected
        raise ValueError(f'{path}: missing fields {sorted(missing)}, unexpected fields {sorted(extra)}')


def _same(value, expected, path):
    if type(value) is not type(expected) or value != expected:
        raise ValueError(f'{path}: expected {expected!r}, got {value!r}')


def _uint(value, path, limit=_U64_MAX):
    require(type(value) is int and 0 <= value <= limit, f'{path}: expected an unsigned integer at most {limit}')
    return value


def _text(value, pattern, path, kind):
    require(type(value) is str and pattern.fullmatch(value) is not None, f'{path}: expected canonical {kind}')


def _named(items, key, fields, names, path):
    require(type(items) is list, f'{path}: expected a list')
    found = {}
    for i, item in enumerate(items):
        _fields(item, fields, f'{path}[{i}]')
        name = item[key]
        require(type(name) is str and name in names, f'{path}[{i}].{key}: unregistered {name!r}')
        require(name not in found, f'{path}: duplicate {name!r}')
        found[name] = item
    if len(found) != len(names):
        raise ValueError(f'{path}: missing {sorted(set(names) - found.keys())}')
    return found


def _check_pins(profile, provenance, actors, profile_id, digest, path):
    prior = provenance.get('prior')
    require(type(prior) is dict, f'{path}.prior: expected an object')
    _same(prior.get('profileId'), profile_id, f'{path}.prior.profileId')
    _same(prior.get('profileSha256'), digest, f'{path}.prior.profileSha256')
    pin_fields = {'role', 'revision', 'archiveSha256'}
    for binding, sources in (('profile', profile.get('sources')), ('prior', prior.get('sources'))):
        source_path = f'{path}.{binding}.sources'
        pinned = _named(sources, 'role', pin_fields, _SOURCE_ROLES, source_path)
        for role, _, revision, archive_hash in _REFERENCE_PINS.values():
            _same(pinned[role]['revision'], revision, f'{source_path}.{role}.revision')
            _same(pinned[role]['archiveSha256'], archive_hash, f'{source_path}.{role}.archiveSha256')
    archives = prior.get('sourceArchives')
    archive_path = f'{path}.prior.sourceArchives'
    _fields(archives, _SOURCE_ROLES, archive_path)
    for role, _, revision, archive_hash in _REFERENCE_PINS.values():
        entry = archives[role]
        label = f'{archive_path}.{role}'
        _fields(entry, {'revision', 'sha256', 'bytes'}, label)
        _same(entry['revision'], revision, f'{label}.revision')
        _same(entry['sha256'], archive_hash, f'{label}.sha256')
        require(_uint(entry['bytes'], f'{label}.bytes') > 0, f'{label}.bytes: expected a positive byte count')
    binaries = prior.get('binaries')
    require(type(binaries) is dict, f'{path}.prior.binaries: expected an object')
    for actor in actors:
        name = 'worker' if actor == 'candidate' else _REFERENCE_PINS[actor][1]
        label = f'{path}.prior.binaries.{name}'
        entry = binaries.get(name)
        _fields(entry, {'bytes', 'sha256'}, label)
        _text(entry['sha256'], _HASH32, f'{label}.sha256', 'SHA-256 digest')
        require(_uint(entry['bytes'], f'{label}.bytes') > 0, f'{label}.bytes: expected a positive byte count')


def _state(state, height, tip, digest, profile_id, era, active, path):
    pools = ('sprout', 'sapling') + tuple(pool for pool in ('orchard', 'ironwood') if active[pool])
    fields = {'profileId', 'profileSha256', 'era', 'history', 'inactiveComponents', 'transparentValueBalance', *_BASE_IDENTITY}
    fields.update(pool + suffix for pool in pools for suffix in ('Root', 'Frontier', 'LeafCount', 'ValueBalance'))
    _fields(state, fields, path)
    for key, expected in (('height', height), ('tip', tip), ('profileId', profile_id),
                          ('profileSha256', digest), ('era', era),
                          ('inactiveComponents', [pool for pool in ('orchard', 'ironwood') if not active[pool]])):
        _same(state[key], expected, f'{path}.{key}')
    _text(state['chainWork'], _CHAIN_WORK, f'{path}.chainWork', 'decimal chain work')
    for key in ('transparentValueBalance', 'deferredValueBalance', 'nsmValueBalance'):
        _uint(state[key], f'{path}.{key}', _I64_MAX)
    if not active['deferred']:
        _same(state['deferredValueBalance'], 0, f'{path}.deferredValueBalance')
    if not active['nsm']:
        _same(state['nsmValueBalance'], 0, f'{path}.nsmValueBalance')
    for pool in pools:
        _text(state[pool + 'Root'], _HASH32, f'{path}.{pool}Root', '32-byte hex root')
        _text(state[pool + 'Frontier'], _HEX_BYTES, f'{path}.{pool}Frontier', 'frontier hex bytes')
        _uint(state[pool + 'LeafCount'], f'{path}.{pool}LeafCount')
        _uint(state[pool + 'ValueBalance'], f'{path}.{pool}ValueBalance')
    history = state['history']
    if not active['history']:
        _same(history, None, f'{path}.history')
        return 0
    _fields(history, {'branchId', 'root', 'leafCount', 'nodeCount'}, f'{path}.history')
    _uint(history['branchId'], f'{path}.history.branchId', (1 << 32) - 1)
    _text(history['root'], _HASH32, f'{path}.history.root', '32-byte hex root')
    leaves = _uint(history['leafCount'], f'{path}.history.leafCount')
    _uint(history['nodeCount'], f'{path}.history.nodeCount')
    _same(history['nodeCount'], 2 * leaves - leaves.bit_count(), f'{path}.history.nodeCount')
    return leaves.bit_count()


def _counts(counts, components, path):
    require(type(counts) is list and len(counts) == len(components), f'{path}: expected counts for {components!r}')
    for name, count in zip(components, counts, strict=True):
        _uint(count, f'{path}.{name}')


def _receipt(receipt, state, identity, components, counts, path):
    _fields(receipt, SNAPSHOT_RECEIPT_FIELDS, path)
    fields = receipt['identity']
    _fields(fields, set(identity), f'{path}.identity')
    for key in identity:
        _same(fields[key], state[key], f'{path}.identity.{key}')
    entries = receipt['componentSha256']
    label = f'{path}.componentSha256'
    by_name = _named(entries, 'component', {'component', 'sha256'}, components, label)
    require(tuple(by_name) == components, f'{label}: noncanonical component order')
    _counts(receipt['counts'], components, f'{path}.counts')
    for (name, entry), reported, expected in zip(by_name.items(), receipt['counts'], counts, strict=True):
        _same(reported, expected, f'{path}.counts.{name}')
        _text(entry['sha256'], _HASH32, f'{label}.{name}', 'SHA-256 digest')
        if not reported:
            _same(entry['sha256'], _EMPTY_SHA256, f'{label}.{name} (zero entries)')
    for key in ('stateSha256', 'completionSha256'):
        _text(receipt[key], _HASH32, f'{path}.{key}', 'SHA-256 digest')
    require(_uint(receipt['bytes'], f'{path}.bytes') > 0, f'{path}.bytes: expected a positive byte count')
    return by_name


def _snapshot_json(value):
    # The runner writes serde_json's sorted-map, two-space pretty JSON plus LF.
    return (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()


def check_reference(row, profile, provenance, height, tip, digest):
    """Check one accepted primary comparison at the selected original-chain cut."""
    path = f'H{height} reference'
    _uint(height, f'{path}.height')
    _text(tip, _HASH32, f'{path}.selectedTip', '32-byte hex hash')
    _text(digest, _HASH32, f'{path}.selectedProfileSha256', 'SHA-256 digest')
    _fields(row, {'kind', 'lane', 'label', 'height', 'comparisonOutcome', 'snapshotRetention', 'snapshots',
                  'storedNsmValueBalances', 'canopyPresent', 'legacyPresent', 'state', 'counts'}, path)
    for key, expected in (('lane', 'primary'), ('kind', 'complete_state_equal'), ('label', 'accepted'),
                          ('comparisonOutcome', 'identical'), ('snapshotRetention', 'fullRawSnapshots'), ('height', height)):
        _same(row[key], expected, f'{path}.{key}')

    profile_id = profile.get('profileId')
    _same(profile_id, 'configured-regtest-nu63', f'{path}.profile.profileId')
    _same(profile['network'].get('zebraCompatible'), True, f'{path}.profile.network.zebraCompatible')
    activations = profile['consensus']['activations']
    reached = {name: height >= _uint(activations.get(name), f'{path}.profile.consensus.activations.{name}')
               for name in _UPGRADES}
    era = next((name for name in reversed(_UPGRADES) if reached[name]), 'sprout')
    active = dict(orchard=reached['nu5'], ironwood=reached['nu6_3'], history=reached['heartwood'],
                  deferred=reached['nu6'], nsm=reached['nu7'])
    # The accepted row at Sapling+1 precedes legacy retirement. Canopy starts
    # before its activation block; the era reference retires before NU5.
    actors = ['candidate']
    if not reached['nu5']:
        actors.append('era-reference')
    if height <= activations['sapling'] + 1:
        actors.append('legacy-reference')
    if reached['canopy']:
        actors.append('canopy-reference')
    wrappers = _named(row['snapshots'], 'source', {'source', 'snapshot'}, actors, f'{path}.snapshots')
    require(list(wrappers) == actors, f'{path}.snapshots: noncanonical actor order')
    _same(row['legacyPresent'], 'legacy-reference' in actors, f'{path}.legacyPresent')
    _same(row['canopyPresent'], 'canopy-reference' in actors, f'{path}.canopyPresent')
    _check_pins(profile, provenance, wrappers, profile_id, digest, path)

    state = row['state']
    peaks = _state(state, height, tip, digest, profile_id, era, active, f'{path}.state')
    stored = row['storedNsmValueBalances']
    _fields(stored, set(actors), f'{path}.storedNsmValueBalances')
    for actor, value in stored.items():
        expected = state['nsmValueBalance'] if actor in ('candidate', 'canopy-reference') else None
        _same(value, expected, f'{path}.storedNsmValueBalances.{actor}')

    # The runner appends two components for each activated modern pool.
    components = HISTORICAL_SNAPSHOT_COMPONENTS[:8 + 2 * (active['orchard'] + active['ironwood'])]
    identity = HISTORICAL_IDENTITY_FIELDS if active['ironwood'] else _BASE_IDENTITY
    counts = row['counts']
    _counts(counts, components, f'{path}.counts')
    _same(counts[0], min(height + 1, HISTORICAL_HEADER_CACHE_CAPACITY), f'{path}.counts.headers')
    _same(counts[6], peaks, f'{path}.counts.historyPeaks')
    _same(counts[7], height + 1, f'{path}.counts.prefix')
    candidate = wrappers['candidate']['snapshot']
    base_components = _receipt(candidate, state, identity, components, counts, f'{path}.candidate')

    # Both scalar files are recoverable from the row. FullRawSnapshots records
    # the original retention policy, not availability of the component files.
    state_bytes = _snapshot_json(state)
    completion_bytes = _snapshot_json(dict(schemaVersion=2, outcome='snapshot_end',
                                           counts=dict(zip(components, counts, strict=True))))
    require(candidate['stateSha256'] == sha256(state_bytes).hexdigest(),
            f'{path}.candidate.stateSha256: digest disagrees with the retained scalar state')
    require(candidate['completionSha256'] == sha256(completion_bytes).hexdigest(),
            f'{path}.candidate.completionSha256: digest disagrees with the retained completion counts')
    require(candidate['bytes'] >= len(state_bytes) + len(completion_bytes),
            f'{path}.candidate.bytes: fewer bytes than the scalar state and completion alone')
    for actor, entry in wrappers.items():
        if actor == 'candidate':
            continue
        label = f'{path}.{actor}'
        receipt = entry['snapshot']
        actor_components = _receipt(receipt, state, identity, components, counts, label)
        for name in components:
            _same(actor_components[name]['sha256'], base_components[name]['sha256'], f'{label}.componentSha256.{name}')
        for key in COMPARABLE_WHOLE_RECEIPTS:
            _same(receipt[key], candidate[key], f'{label}.{key}')
