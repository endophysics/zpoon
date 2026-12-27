"""Run the scoped Sapling GroupHash qualification and bind its raw streams."""
import argparse
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess as sp
import sys

import controls
import sdk
import vectors as v

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = '2c5995a75aa2caab05aa4b3def478b6b65f31891'
PUBLIC_REV = 'd535e09cf894b5675d1db4685aa5994c8c73e16c'
ENV = {'LEAN_NUM_THREADS': '3', 'CARGO_BUILD_JOBS': '2', 'PYTHONDONTWRITEBYTECODE': '1'}
CARGO = ['cargo', '+1.91.0', 'build', '--offline', '--message-format=json', '--target-dir']


def identity(path):
    return {'sha256': sdk.digest(path), 'bytes': path.stat().st_size}


def machine(path):
    return identity(path) | {'format': sp.check_output(['file', '-b', path], text=True).strip()}


def capture(directory, inputs):
    raw = directory / 'raw'
    work = directory / 'build'
    dataset = directory / 'inputs'
    raw.mkdir(parents=True)
    work.mkdir()
    dataset.mkdir()
    for name in ('h429.jsonl', 'planning.json'):
        shutil.copyfile(inputs / name, dataset / name)
    (dataset / 'sdk').mkdir()
    observer = HERE / 'native'
    prod = ROOT / 'crates/offline-native/Cargo.lock'
    cargo_home = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo')).resolve()
    checksums = sdk.archives(prod, observer / 'Cargo.lock', dataset / 'sdk', cargo_home)
    exposed = work / 'exposed'
    patched = exposed / 'sapling-crypto'
    (dataset / 'sdk/expose-find.patch').write_bytes(sdk.exposure(dataset / 'sdk', patched))
    shutil.copytree(observer / 'src', exposed / 'src')
    shutil.copyfile(observer / 'Cargo.lock', exposed / 'Cargo.lock')
    (exposed / 'Cargo.toml').write_text((observer / 'Cargo.toml').read_text() +
        '\n[patch.crates-io]\nsapling-crypto = { path = "sapling-crypto" }\n')
    lean = ROOT / 'lean'
    rust_tool = Path(sp.check_output(['rustup', 'which', '--toolchain', '1.91.0', 'rustc'], text=True).strip())
    lean_tool = Path(sp.check_output(['lake', 'env', 'which', 'lean'], cwd=lean, text=True).strip()).resolve()
    paths = [(directory, '$QUALIFICATION'), (ROOT, '$SOURCE'), (cargo_home, '$CARGO_HOME'),
             (rust_tool.parent.parent, '$RUST_TOOLCHAIN'), (lean_tool.parent.parent, '$LEAN_TOOLCHAIN')]

    def portable(text):
        for path, label in paths:
            text = text.replace(str(path), label)
        v.require(re.search(r'/Users/|/(?:private/)?var/folders/', text) is None, 'private path in observation record')
        return text

    def run(lane, args, *, cwd, stdin=b'', normalize=False, program=None):
        result = sp.run(list(map(str, args)), cwd=cwd, input=stdin, env=os.environ | ENV, capture_output=True)
        if result.returncode:
            sys.stderr.buffer.write(result.stdout + result.stderr)
            result.check_returncode()
        streams = {}
        for kind, data in [('stdin', stdin), ('stdout', result.stdout), ('stderr', result.stderr)]:
            path = raw / f'{lane}.{kind}'
            path.write_bytes(portable(data.decode()).encode() if normalize else data)
            streams[kind] = identity(path)
        meta = {'argv': [portable(str(a)) for a in args], 'cwd': portable(str(cwd)),
                'exit': result.returncode, 'streams': streams, 'pathNormalization': normalize}
        if program is not None:
            meta['program'] = program
        (raw / (lane + '.json')).write_bytes(v.wire(meta))
        return result.stdout

    request = list(v.cases(dataset))
    frozen = v.selected_rows(dataset)
    ledgers = {'lean': request, 'sdk': [q for q in request if q['op'] != 'search-model'],
               'sdk-search': [q for q in request if q.get('fixed')]}
    for name, rows in ledgers.items():
        (dataset / (name + '.expected')).write_bytes(b''.join(v.wire(v.expect(q, dataset, frozen, name)) for q in rows))
    (dataset / 'controls.jsonl').write_bytes(b''.join(v.wire(q) for q in controls.observations(dataset)))

    host = {'architecture': platform.machine(), 'system': platform.system(), 'release': platform.release(),
            'env': ENV, 'tools': {k: machine(p) for k,p in {'rustc': rust_tool, 'cargo': rust_tool.with_name('cargo'),
                'lean': lean_tool, 'lake': lean_tool.with_name('lake'), 'python': Path(sys.executable).resolve()}.items()}}
    (raw / 'host.json').write_bytes(v.wire(host))
    run('rustc-version', [rust_tool, '-Vv'], cwd=ROOT, program=host['tools']['rustc'])
    run('cargo-version', [rust_tool.with_name('cargo'), '-Vv'], cwd=ROOT, program=host['tools']['cargo'])
    run('lean-version', ['lake','env','lean','--version'], cwd=lean, program=host['tools']['lean'])
    source = HERE / 'Observe.lean'
    run('lean', ['lake','env','lean','--run',source], cwd=lean, stdin=b''.join(map(v.wire,request)),
        program=host['tools']['lean'] | {'entry': identity(source)})
    for name, manifest, flags, patch in [('sdk', observer / 'Cargo.toml', ['--locked'], None),
            ('sdk-search', exposed / 'Cargo.toml', ['--features','sdk-search'], patched)]:
        target = work / 'native'
        build = run(name + '-build', [*CARGO,target,*flags,'--manifest-path',manifest], cwd=manifest.parent,
                    normalize=True, program=host['tools']['cargo'])
        (raw / (name + '.sources.json')).write_bytes(v.wire(sdk.build_sources(build,checksums,patch)))
        binary = target / 'debug/sapling-grouphash-observe'
        run(name, [binary], cwd=manifest.parent, stdin=b''.join(map(v.wire,ledgers[name])), program=machine(binary))
    env = os.environ | ENV | {'PYTHONPATH': str(ROOT / 'tools')}
    proof = sp.run([sys.executable,'-B',HERE / 'audit.py'], cwd=ROOT, env=env, capture_output=True, check=True)
    (raw / 'proof-audit.json').write_bytes(proof.stdout)
    (raw / 'proof-audit.stderr').write_bytes(proof.stderr)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', type=Path, help='planning.json and original h429.jsonl')
    parser.add_argument('output', type=Path, help='fresh qualification directory')
    args = parser.parse_args()
    capture(args.output.resolve(), args.inputs.resolve())
