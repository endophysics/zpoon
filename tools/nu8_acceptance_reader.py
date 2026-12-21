"""Applicability of the reviewed, immutable campaign to a reader-only revision."""
import tarfile

import nu8_acceptance_identity as identity
from nu8_acceptance_exact import exact
import nu8_acceptance_trees as runtime

PRODUCER = '80c9f2c368037cd3999b52d635c22226acedaa89'
ARCHIVE = {'bytes': 18360348, 'sha256': 'b5f70f7bb1c92bf2272d5ed44fd7108aeabcc28c01f885cc44ab01e3745d840b'}
BUILD = 'b84887579d4a38604e81a5ce7e0835beaeb2d6c4a59dd8c0d86cf9edc699f225'
QUALIFICATION = 'e34678679b52c6990c5541577b252d25f9832aaf1d4a6fbc872a950b0b69b496'
# No fixture, provider, worker, supervisor, audit root or compiled input may change.
CHANGES = {'tools/' + name + '.py' for name in (
    'nu8_acceptance_campaign', 'nu8_acceptance_identity', 'nu8_acceptance_stages',
    'nu8_acceptance_bundles', 'nu8_acceptance_scripts', 'nu8_acceptance_exact',
    'nu8_acceptance_reader', 'nu8_acceptance_reader_controls', 'nu8_acceptance_trees',
    'ironwood_recovery_reference', 'v7_state_tree_reference')}


def _original(evidence):
    build, seal = evidence / 'Proofs/Build.json', evidence / 'Proofs/Qualification.json'
    identity.require(identity.info(build)['sha256'] == BUILD and identity.info(seal)['sha256'] == QUALIFICATION,
                     'foreign reviewed producer receipts')
    return identity.load(build)['sources']


def _delta(original, current):
    changed = {k for k in original.keys() | current.keys() if original.get(k) != current.get(k)}
    identity.require(changed == CHANGES and original.keys() <= current.keys(), 'outside reader-only changes')
    return {k: {'produced': original.get(k), 'consumed': current[k]} for k in sorted(changed)}


def _record(revision, evidence, original, current):
    return {'format': 'nu8-reader-applicability-v1', 'producer': PRODUCER, 'consumer': revision,
            'originalArchive': ARCHIVE, 'build': BUILD, 'qualification': QUALIFICATION,
            'campaign': identity.info(evidence / 'Campaign/files.json'), 'changes': _delta(original, current),
            'supplement': identity.info(evidence / runtime.SUPPLEMENT),
            'reuse': 'Original clean production build, audit, workers, histories, fixtures and observations. '
                     'The reader changes no compiled input, declared deployment, primitive meaning or original run.',
            'fresh': 'Only missing compression inputs on the original native provider, detached Python checks and controls.'}


def _check(record, expected):
    for key in ('producer', 'consumer', 'changes', 'supplement'):
        exact(record.get(key), expected[key], 'reader identity: ' + key)
    exact(record, expected, 'reader applicability')


def bind(root, evidence, revision, archive, native):
    """Export the actual reviewed source closure, not a reconstruction from the current reader."""
    identity.revision(root, revision)
    identity.require(revision != PRODUCER, 'reader revision equals producer')
    exact(identity.info(archive), ARCHIVE, 'original archive identity')
    original = _original(evidence)
    current = identity.source_inventory(root)
    _delta(original, current)
    producer = evidence / 'Proofs/Producer'
    producer.mkdir()
    with tarfile.open(archive, 'r|xz') as source:
        for member in source:
            if member.name.startswith('source/') and member.name[7:] in original:
                identity.require(member.isfile(), 'non-file producer input')
                path = producer / member.name[7:]
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open('xb') as f:
                    f.write(source.extractfile(member).read())
    manifest = evidence / 'Proofs/Qualification.json'
    identity.verify(producer, evidence, manifest, PRODUCER)
    # Validate fixture pins, both deployments and the original corpus before issuing any queries.
    from nu8_acceptance_campaign import inputs
    inputs(evidence)
    runtime.collect(evidence, native)
    identity.revision(root, revision)
    exact(identity.source_inventory(root), current, 'consumer input drift')
    identity.dump(evidence / 'Proofs/Reader.json', _record(revision, evidence, original, current))


def verify(root, evidence, revision=None, excluded=None, *, controls=False):
    manifest = evidence / 'Proofs/Qualification.json'
    reader = evidence / 'Proofs/Reader.json'
    producing = identity.load(manifest)['revision']
    if producing != PRODUCER and not reader.exists():
        # A newly executed campaign still needs the entire same-revision build seal.
        identity.verify(root, evidence, manifest, revision, excluded)
        if controls:
            identity.controls(root, evidence, manifest, producing)
        return root, producing
    original = _original(evidence)
    producer = evidence / 'Proofs/Producer'
    identity.verify(producer, evidence, manifest, PRODUCER, excluded)
    record = identity.load(reader)
    if revision is None:
        revision = record['consumer']
        if (root / '.git').exists():
            identity.revision(root, revision)
    identity.require(revision != PRODUCER, 'reader revision equals producer')
    current = identity.source_inventory(root)
    expected = _record(revision, evidence, original, current)
    _check(record, expected)
    if controls:
        identity.controls(producer, evidence, manifest, PRODUCER)
        for key, value in [('producer', revision), ('consumer', PRODUCER), ('changes', {}),
                           ('supplement', {'bytes': 1, 'sha256': '0' * 64})]:
            identity.expect('reader identity: ' + key, lambda: _check({**record, key: value}, expected))
        for path in ('lean/Zcash/Experimental/NU8/Acceptance/Ready.lean', 'tools/sapling_tree_component.py'):
            altered = {**current, path: {'bytes': 1, 'sha256': '0' * 64}}
            identity.expect('outside reader-only changes', lambda: _delta(original, altered))
    return producer, revision
