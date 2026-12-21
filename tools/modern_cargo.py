"""Fresh-only Cargo origin for the standalone modern component process."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess

from observations import canonical_hash, sha256

CRATE = Path('crates/modern-oracle')
CONFIG = '1dfb90e897257eecc6421a7eee18785e7600dd85cf84ef70b01c85103015cf8c'
INDEX = 'index.crates.io-1949cf8c6b5b557f'
TOOLCHAIN = '1.100.0'
PROFILE = dict(opt_level='0', debuginfo=0, debug_assertions=True, overflow_checks=True, test=False)
ARGS = ['build', '--locked', '--offline', '--profile', 'dev', '--bins', '--message-format=json-render-diagnostics']


def configuration(root, home=None):
    """All Cargo discovery sites, including the higher-precedence extensionless form."""
    cwd = (root / CRATE).resolve()
    if cwd != root.resolve() / CRATE:
        raise ValueError('redirected adapter directory')
    approved = root.resolve() / '.cargo/config.toml'
    directories = [p / '.cargo' for p in (cwd, *cwd.parents)]
    if home is not None:
        directories.append(home)
    for directory in directories:
        for name in ('config', 'config.toml'):
            path = directory / name
            if path == approved:
                if path.is_symlink() or directory.is_symlink() or sha256(path) != CONFIG:
                    raise ValueError('unreviewed repository Cargo configuration')
            elif path.exists() or path.is_symlink():
                raise ValueError(f'unselected Cargo configuration: {path}')
    return CONFIG


def select(root, pin, packages=None):
    manifest, lock, graph = pin
    if sha256(root / CRATE / 'Cargo.toml') != manifest or sha256(root / CRATE / 'Cargo.lock') != lock:
        raise ValueError('adapter manifest or lock changed')
    if packages is not None and canonical_hash(packages) != graph:
        raise ValueError('unreviewed dependency features or sources')
    return dict(manifest=manifest, lock=lock, graph=graph, config=configuration(root))


def _index_entry(name):
    name = name.lower()
    if len(name) < 3:
        return Path(str(len(name)), name)
    if len(name) == 3:
        return Path('3', name[0], name)
    return Path(name[:2], name[2:4], name)


def provision(cache, home, locked):
    # Never import config, credentials, unpacked sources or compiled products.
    # Cargo unpacks the verified archives itself, before the second content check.
    dst = home / 'registry'
    index = Path('index', INDEX)
    (dst / index).mkdir(parents=True)
    (dst / index / 'config.json').write_text('{"dl":"https://static.crates.io/crates","api":"https://crates.io"}')
    for (name, version, source), checksum in locked.items():
        if source is None:
            continue
        if source != 'registry+https://github.com/rust-lang/crates.io-index' or not checksum:
            raise ValueError(f'unreviewed registry: {name}')
        archive = Path('cache', INDEX, f'{name}-{version}.crate')
        for rel in (archive, index / '.cache' / _index_entry(name)):
            dest = dst / rel
            if not dest.exists():
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(cache / rel, dest)
        if sha256(dst / archive) != checksum:
            raise ValueError(f'unselected archive: {name}')


def environment(work, compiler):
    return dict(HOME=str(work / 'user'), CARGO_HOME=str(work / 'cargo'), TMPDIR=str(work / 'tmp'),
                PATH=f'{compiler.parent}:/usr/bin:/bin:/usr/sbin:/sbin', RUSTC=str(compiler),
                RUSTC_WRAPPER='', RUSTC_WORKSPACE_WRAPPER='', CARGO_ENCODED_RUSTFLAGS='',
                CARGO_TARGET_DIR=str(work / 'target'), CARGO_INCREMENTAL='0')


def prepare(output):
    work = output / 'compile'
    work.mkdir(mode=0o700)
    for directory in ('user', 'tmp', 'cargo', 'target'):
        (work / directory).mkdir()
    return work


def tool_info(compiler, env):
    result = {}
    for tool in (compiler, compiler.with_name('cargo')):
        version = subprocess.check_output([tool, '-vV'], env=env, text=True)
        if not version.startswith(f'{tool.name} {TOOLCHAIN} '):
            raise ValueError(f'wrong {tool.name} version')
        result[tool.name] = dict(sha256=sha256(tool), version=version)
    return result


def policy(cwd, env, tools):
    compiler = Path(env['RUSTC'])
    work = Path(env['CARGO_TARGET_DIR']).parent
    host, = (line[6:] for line in tools['rustc']['version'].splitlines() if line.startswith('host: '))
    return dict(origin='fresh-empty-target-v1', cwd=str(cwd), environment=environment(work, compiler),
                command=[str(compiler.with_name('cargo')), *ARGS], target=host, profile=PROFILE,
                config={'repository': CONFIG, 'otherDiscoverySites': 'absent'},
                trusted=['rustup installation', 'host SDK, linker, system tools and libraries', 'local filesystem'])


def events(output, decision, bins=('modern-oracle',)):
    """Validate the selected rustc invocations, not just the executable filenames."""
    target = Path(decision['environment']['CARGO_TARGET_DIR'])
    compiled = 0
    adapters = {}
    finished = False
    with (output / 'build.jsonl').open('rb') as stream:
        for line in stream:
            event = json.loads(line)
            if finished:
                raise ValueError('surplus Cargo event')
            if event['reason'] == 'build-finished':
                finished = event['success'] is True
            if event['reason'] != 'compiler-artifact':
                continue
            if event['fresh'] is not False:
                raise ValueError('cached artifact without qualified origin')
            compiled += 1
            if event.get('executable') is None:
                continue
            name = event['target']['name']
            if (name not in bins or name in adapters or event['target']['kind'] != ['bin']
                    or event['manifest_path'] != str(Path(decision['cwd']) / 'Cargo.toml')
                    or event['features'] != [] or event['profile'] != PROFILE
                    or Path(event['executable']) != target / 'debug' / name):
                raise ValueError('unreviewed adapter target, profile, features or executable')
            adapters[name] = event['executable']
    if not finished or set(adapters) != set(bins):
        raise ValueError('missing successful fresh adapter compilation')
    return dict(compilerArtifacts=compiled, adapters=adapters, reused=0)


def validate(root, output, closure, pin):
    decision = closure['configuration']
    expected = policy(decision['cwd'], decision['environment'], closure['tools'])
    if (decision != expected or closure['selection'] != select(root, pin, closure['packages'])
            or closure['compilation'] != events(output, decision)):
        raise ValueError('unselected modern build provenance')
