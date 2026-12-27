"""Locked archive checks and a scoped observation of the private SDK helper."""
from difflib import unified_diff
from hashlib import file_digest
from pathlib import Path
import shutil
import tarfile
import tomllib

VERSIONS = {'sapling-crypto': '0.9.0', 'jubjub': '0.11.1', 'redjubjub': '0.9.0',
            'reddsa': '0.6.1', 'blake2s_simd': '1.0.5'}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(path):
    with path.open('rb') as f:
        return file_digest(f, 'sha256').hexdigest()


def registry(lock):
    return {(p['name'], p['version']): p['checksum'] for p in tomllib.loads(lock.read_text())['package']
            if p.get('source') == 'registry+https://github.com/rust-lang/crates.io-index'}


def pins(production, observer):
    lock = registry(observer)
    selected = registry(production)
    require(all(lock.get((p,v)) is not None for p,v in VERSIONS.items()), 'missing SDK lock entry')
    require(all(selected.get(k) == v for k,v in lock.items()), 'observer selected a different registry archive')
    return {f'{p}-{v}': key for (p,v), key in lock.items()}


def archives(production, observer, archive, cargo_home=None):
    result = pins(production, observer)
    for name in (f'{p}-{v}' for p,v in VERSIONS.items()):
        file = archive / (name + '.crate')
        if cargo_home is not None:
            source, = (p for p in (cargo_home / 'registry/cache').glob('*/' + file.name)
                       if digest(p) == result[name])
            shutil.copyfile(source, file)
        require(digest(file) == result[name], 'SDK archive identity: ' + name)
    return result


def build_sources(log, checksums, patched=None):
    """Authenticate actual Cargo sources and retain each selected feature set."""
    import json
    selected = {}
    for line in log.splitlines():
        row = json.loads(line)
        if row.get('reason') != 'compiler-artifact':
            continue
        manifest = Path(row['manifest_path'])
        identity = row['package_id']
        if not identity.startswith('registry+'):
            if patched is not None and manifest.parent == patched:
                selected['sapling-crypto-exposure'] = {'features': row['features'], 'manifest': digest(manifest)}
            continue
        name = manifest.parent.name
        if name in selected:
            require(selected[name]['features'] == row['features'], 'SDK features differ between targets')
            continue
        cache = manifest.parents[3] / 'cache' / manifest.parents[1].name / (name + '.crate')
        require(digest(cache) == checksums[name], 'SDK build archive identity: ' + name)
        files = {}
        with tarfile.open(cache, 'r:gz') as package:
            for member in package:
                if member.isdir():
                    continue
                require(member.isfile(), 'untrusted archive member: ' + member.name)
                path = Path(member.name).relative_to(name)
                h = digest(manifest.parent / path)
                require(file_digest(package.extractfile(member), 'sha256').hexdigest() == h,
                        'SDK Cargo source differs: ' + member.name)
                files[path.as_posix()] = h
        selected[name] = {'crate': checksums[name], 'features': row['features'], 'files': files}
    require(all(f'{p}-{v}' in selected or (p == 'sapling-crypto' and 'sapling-crypto-exposure' in selected)
                for p, v in VERSIONS.items()), 'not all requested SDK dependencies compiled')
    return selected


def exposure(archive, output=None):
    stem = 'sapling-crypto-0.9.0'
    relative = 'src/constants.rs'
    with tarfile.open(archive / (stem + '.crate'), 'r:gz') as package:
        original = package.extractfile(f'{stem}/{relative}').read().decode()
        if output is not None:
            for member in package:
                path = Path(member.name).relative_to(stem)
                require('..' not in path.parts and not path.is_absolute(), 'unsafe SDK archive route')
                if member.isdir():
                    continue
                require(member.isfile(), 'indirect SDK archive member')
                p = output / path
                p.parent.mkdir(parents=True, exist_ok=True)
                with p.open('xb') as f:
                    shutil.copyfileobj(package.extractfile(member), f)
    # Copy the exact private helper into a public qualification namespace in
    # the scratch SDK. Only visibility/name resolution changes; the original
    # test source and the actual library group_hash are byte-identical.
    start = original.index('    fn find_group_hash(')
    stop = original.index('\n    #[test]', start)
    helper = original[start:stop].strip('\n')
    require(helper.endswith('    }') and helper.count('group_hash(&tag, personalization)') == 1,
            'unexpected locked helper')
    exposed = original + '\npub use qualification_observer::find_group_hash as observe_find_group_hash;\n' \
        'mod qualification_observer {\n    use jubjub::SubgroupPoint;\n    use crate::group_hash::group_hash;\n' \
        + helper.replace('    fn ', '    pub fn ', 1) + '\n}\n'
    if output is not None:
        (output / relative).write_text(exposed)
    return ''.join(unified_diff(original.splitlines(True), exposed.splitlines(True),
                                'a/' + relative, 'b/' + relative)).encode()