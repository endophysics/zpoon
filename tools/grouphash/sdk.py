"""Locked crate provenance, literal ledgers, and a narrow SDK observation overlay."""

from difflib import unified_diff
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import tarfile
import tomllib

from . import reference as ref

HERE = Path(__file__).resolve().parent
PRODUCTION_LOCK = 'crates/offline-native/Cargo.lock'
PACKAGES = {
    'pasta_curves': ('0.6.1', 'a0ed53ba43531a06e1f82020907cf192fc3c25d7c0baf5c49c547b74e7103b62',
                     '674bf82910d19fefdcad323d7dd05e8c77baa0bd'),
    'orchard': ('0.16.0', '4ae7ceb7b5387bd76cf3c0712f57708795c925cecf097036cedb60b5c3706e8f',
                '8190e4d9b7e9c0140964e88b71f95276d2b50470'),
    'sinsemilla': ('0.2.0', '72744738b764bb3bb7bb5dcf71b62d19c2de8a09f850a7388f6088f244037299',
                   '63ac2bb65cf71e3781351feef6fa9458eb55178e'),
}
REGISTRY = 'registry+https://github.com/rust-lang/crates.io-index'
ORCHARD_BASES = {
    'value': ('fixed_bases/value_commit_v.rs', 'GENERATOR'),
    'randomness': ('fixed_bases/value_commit_r.rs', 'GENERATOR'),
    'spend-auth': ('fixed_bases/spend_auth_g.rs', 'GENERATOR'),
    'nullifier': ('fixed_bases/nullifier_k.rs', 'GENERATOR'),
    'note-r': ('fixed_bases/note_commit_r.rs', 'GENERATOR'),
    'ivk-r': ('fixed_bases/commit_ivk_r.rs', 'GENERATOR'),
    'merkle-q': ('sinsemilla.rs', 'Q_MERKLE_CRH'),
    'note-q': ('sinsemilla.rs', 'Q_NOTE_COMMITMENT_M_GENERATOR'),
    'ivk-q': ('sinsemilla.rs', 'Q_COMMIT_IVK_M_GENERATOR'),
}


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def package_stem(name):
    return f'{name}-{PACKAGES[name][0]}'


def package_file(name):
    return package_stem(name) + '.crate'


def locks(production, observer):
    prod = tomllib.loads(production.read_text())['package']
    obs = tomllib.loads(observer.read_text())['package']
    for name, (version, check, _) in PACKAGES.items():
        expected = [(version, REGISTRY, check)]
        for path, rows in ((production, prod), (observer, obs)):
            got = [(p['version'], p['source'], p['checksum']) for p in rows if p['name'] == name]
            ref.require(got == expected, f'{path}: wrong locked SDK {name}: {got}')
    native_pins = {(p['name'], p['version'], p['source'], p['checksum']) for p in prod
                   if p.get('source') == REGISTRY}
    for p in obs:
        if p.get('source') == REGISTRY:
            key = p['name'], p['version'], p['source'], p['checksum']
            ref.require(key in native_pins, f'observer-only SDK resolution: {key}')
        else:
            ref.require(p['name'] == 'grouphash-observer', f'unexpected observer dependency: {p}')


def retain_archives(directory, cargo_home):
    directory.mkdir()
    for name, (_, expected, _) in PACKAGES.items():
        valid = [path for path in sorted(cargo_home.glob('registry/cache/*/' + package_file(name)))
                 if digest(path) == expected]
        ref.require(valid, f'pinned {package_file(name)} missing from {cargo_home}; provision Cargo cache')
        shutil.copyfile(valid[0], directory / package_file(name))


class Archive:
    def __init__(self, directory, name):
        self.path = directory / package_file(name)
        self.stem = package_stem(name)
        self.expected = PACKAGES[name][1]
        self.revision = PACKAGES[name][2]

    def __enter__(self):
        ref.require(digest(self.path) == self.expected, f'incorrect crate bytes: {self.path}')
        self.tar = tarfile.open(self.path)
        try:
            vcs = json.loads(self.text('.cargo_vcs_info.json'))
            ref.require(vcs['git']['sha1'] == self.revision, f'incorrect crate revision: {self.path}')
        except BaseException:
            self.tar.close()
            raise
        return self

    def __exit__(self, *_):
        self.tar.close()

    def text(self, path):
        with self.tar.extractfile(f'{self.stem}/{path}') as f:
            return f.read().decode('utf-8')


def cargo_home(path=None):
    return (path or Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo'))).resolve()


def little_limbs(text):
    limbs = re.findall(r'0x[0-9a-f_]+', text)
    ref.require(len(limbs) == 4, 'expected four upstream little-endian limbs')
    point_coord = sum(int(s, 16) << (64 * j) for j, s in enumerate(limbs))
    ref.require(point_coord < ref.Q, 'noncanonical field coordinate in SDK source')
    return point_coord


def upstream_vectors(directory):
    frozen = json.loads((HERE / 'vectors.json').read_bytes())
    name = 'pasta_curves'
    version, expected, revision = PACKAGES[name]
    src = frozen['source']
    ref.require((src['package'], src['archiveSha256'], src['revision'], src['path']) ==
                (f'{name}@{version}', expected, revision, 'src/pallas.rs'), 'frozen vector source identity')
    with Archive(directory, name) as sdk:
        text = sdk.text(src['path'])
    offsets = {m.group(1): m.end() for m in re.finditer(r'fn (test_\w+)\(\) \{', text)}

    def body(vector):
        i = offsets[vector['test']]
        return text[i:text.index('\n}', i)]

    def output(vector):
        return re.findall(r'== "0x([0-9a-f]+)"', body(vector))

    h = frozen['hash']
    domain = re.search(r'Point::hash_to_curve\("([^\"]+)"\)', body(h))[1].encode().hex()
    message = re.search(r'let p: Point = hash\(b"([^\"]+)"\)', body(h))[1].encode().hex()
    ref.require((domain, message, output(h)) == (h['domain'], h['message'], h['jacobian']), 'frozen hash vector')
    m = frozen['map']
    ref.require(output(m) == m['0'] + m['1'], 'frozen map vectors')
    i = frozen['isogeny']
    raw_input = [f'{little_limbs(s):064x}' for s in re.findall(r'Base::from_raw\(\[([^\]]+)\]', body(i))]
    ref.require(output(i) == i['jacobian'] and raw_input == i['inputJacobian'], 'frozen isogeny vector')
    return frozen


def literal_ledger(directory):
    """Extract exact precomputed SDK coordinates, never call a hash to compute them."""
    points = {}
    with Archive(directory, 'orchard') as sdk:
        for name, (path, label) in ORCHARD_BASES.items():
            text = sdk.text('src/constants/' + path)
            arrays = re.search(rf'pub const {label}: \(\[u8; 32\], \[u8; 32\]\) = \(\s*'
                               r'\[([^\]]+)\],\s*\[([^\]]+)\],\s*\);', text).groups()
            byte_coords = [bytes(map(int, re.findall(r'\d+', s))) for s in arrays]
            ref.require(all(len(s) == 32 for s in byte_coords), f'{name}: bad coordinate width')
            points[name] = tuple(int.from_bytes(s, 'little') for s in byte_coords)
    with Archive(directory, 'sinsemilla') as sdk:
        text = sdk.text('src/sinsemilla_s.rs')
        row = r'pallas::Base::from_raw\(\[([^\]]+)\]\)'
        pair = rf'\(\s*{row},\s*{row},\s*\)'
        entries = re.findall(pair, text)
        ref.require(len(entries) == 1024, 'Sinsemilla S literal ledger must have all 1024 rows')
        points.update((f's-{j:04d}', tuple(map(little_limbs, entry))) for j, entry in enumerate(entries))
    ref.require(len(set(points.values())) == len(points), 'duplicate precomputed generator')
    for name, point in points.items():
        ref.require(all(0 <= c < ref.Q for c in point) and ref.on_curve(point, 0, 5), f'{name}: bad SDK point')
    return points


def replace(text, old, new, count=1):
    ref.require(text.count(old) == count, f'unexpected SDK hook count: {old}')
    return text.replace(old, new)


def overlay(directory, work=None):
    """Return the exact overlay as a diff (and optionally materialize it).

    Keep crate version, feature and dependency resolution unchanged. Adapt only
    the private XMD domain input to raw bytes, retain the exact applied DST and
    digest values, and expose calls to the existing SDK field/map routines.
    """
    with Archive(directory, 'pasta_curves') as sdk:
        if work is not None:
            sdk.tar.extractall(work, filter='data')
        lib = sdk.text('src/lib.rs')
        h2c = sdk.text('src/hashtocurve.rs')
    lib_after = replace(lib, 'mod hashtocurve;\n', '''mod hashtocurve;

#[cfg(feature = "alloc")]
#[allow(missing_docs)]
pub mod grouphash_observe;
''')
    h2c_after = replace(h2c, '    assert!(domain_prefix.len() < 256);', '''    let _ = hash_to_field_bytes(curve_id, domain_prefix.as_bytes(), message, buf);
}

pub(crate) fn hash_to_field_bytes<F: FromUniformBytes<64>>(
    curve_id: &str,
    domain_prefix: &[u8],
    message: &[u8],
    buf: &mut [F; 2],
) -> (alloc::vec::Vec<u8>, [[u8; 64]; 3]) {
    assert!(domain_prefix.len() < 256);''')
    h2c_after = replace(h2c_after, '    let personal = [0u8; 16];', '''    let dst = [domain_prefix, b"-", curve_id.as_bytes(), b"_XMD:BLAKE2b_SSWU_RO_"].concat();
    let personal = [0u8; 16];''')
    for indent, count in (('        ', 2), ('            ', 1)):
        old_tag = '\n'.join(indent + line for line in (
            '.update(domain_prefix.as_bytes())', '.update(b"-")', '.update(curve_id.as_bytes())',
            '.update(b"_XMD:BLAKE2b_SSWU_RO_")', '.update(&[(22 + curve_id.len() + domain_prefix.len()) as u8])'))
        h2c_after = replace(h2c_after, '\n' + old_tag, '\n' + indent + '.update(&dst)\n' + indent +
                            '.update(&[dst.len() as u8])', count)
    h2c_after = replace(h2c_after, '        *buf = F::from_uniform_bytes(&little);\n    }\n}', '''        *buf = F::from_uniform_bytes(&little);
    }
    (dst, [*b_0.as_array(), *b_1.as_array(), *b_2.as_array()])
}''')
    tap = (HERE / 'native/sdk_tap.rs').read_text()
    files = [('src/lib.rs', lib, lib_after), ('src/hashtocurve.rs', h2c, h2c_after),
             ('src/grouphash_observe.rs', '', tap)]
    diff = []
    for path, before, after in files:
        if work is not None:
            (work / package_stem('pasta_curves') / path).write_text(after)
        diff.extend(unified_diff(before.splitlines(keepends=True), after.splitlines(keepends=True),
                                 'a/' + path if before else '/dev/null', 'b/' + path))
    return ''.join(diff).encode()
