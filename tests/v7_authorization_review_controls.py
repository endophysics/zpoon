"""Exercise the delivery reader on temporary copies of a genuine, pinned campaign."""
import argparse
from contextlib import contextmanager
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import review_transport as transport
import v7_authorization_review as review
import v7_authorization_source as source
from v7_digest_json import encoded, load


@contextmanager
def rejected(label, reason):
    try:
        yield
    except (ValueError, FileNotFoundError) as error:
        if reason not in str(error):
            raise
        print(label + ': rejected (' + reason + ')')
    else:
        raise AssertionError('accepted ' + label)


def controls(temp, args):
    issued, original = temp / 'issued', temp / 'original'
    transport.unpack(args.archive, issued, review.MANIFEST, args.manifest_sha256)
    selected = review.delivery_manifest(issued)
    gate = issued / 'gate'
    (issued / 'reports').rename(temp / 'reports')
    with rejected('gate alone', 'a gate alone'):
        review.delivery_manifest(issued)
    (temp / 'reports').rename(issued / 'reports')
    with rejected('unrelated source tarball', 'wrong source archive'):
        source.unpack(args.archive, original, selected)
    transport.unpack(args.source_archive, original, source.MANIFEST, selected['source']['manifestSha256'])
    root = original / 'source'
    for name in ('crates/shielded-native/src/protocol.rs', 'requirements/current-contract.json',
                 'profiles/configured-regtest-nu7.json', 'vendor/zebra/Cargo.toml'):
        path = root / name
        path.rename(temp / 'removed')
        with rejected('missing ' + name, 'missing or surplus source member'):
            source.inspect(original, selected)
        (temp / 'removed').rename(path)
    # Even if the file manifest has been rehashed, the original Git blob must match.
    manifest = original / source.MANIFEST
    before = manifest.read_bytes()
    tracked = load(manifest)
    name = 'crates/shielded-native/src/sapling.rs'
    adapter = root / name
    clean = adapter.read_bytes()
    adapter.write_bytes(clean + b'\n')
    tracked['files'][name] = review.q.review.content(adapter)
    manifest.write_bytes(encoded(tracked))
    with rejected('dirty native adapter', 'dirty source: ' + name):
        source.inspect(original, selected)
    manifest.write_bytes(before)
    adapter.write_bytes(clean)
    source.inspect(original, selected)
    receipt = (gate / 'receipt.json').read_bytes()
    record = gate / 'cases/plan-only-success.json'
    saved = record.read_bytes()
    record.unlink()
    with rejected('omitted case', 'plan-only-success.json'):
        review.check(root, gate)
    record.write_bytes((gate / 'cases/ignore-false.json').read_bytes())
    with rejected('substituted case', 'wrong case evidence: plan-only-success'):
        review.check(root, gate)
    record.write_bytes(saved)
    experiment = gate / 'lean-mutations/redpallas-scheme-separation/execution.json'
    original_trace = experiment.read_bytes()
    model = load(experiment)
    model['mutant']['stdout'] = model['mutant']['stdout'].replace('scheme-check: binding extraction', 'unrelated error')
    experiment.write_bytes(encoded(model))
    with rejected('unrelated scheme failure', 'unexpected scheme diagnostic'):
        review.check(root, gate)
    experiment.write_bytes(original_trace)
    if (gate / 'receipt.json').read_bytes() != receipt:
        raise AssertionError('case challenge changed the selected receipt')
    review.check(root, gate)
    print('restored original: accepted')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--source-archive', type=Path, required=True)
    parser.add_argument('--manifest-sha256', required=True)
    with tempfile.TemporaryDirectory() as work:
        controls(Path(work).resolve(), parser.parse_args())
