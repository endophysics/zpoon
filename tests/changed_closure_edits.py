#!/usr/bin/env python3
"""Extend the existing tiny changed-closure campaign without replaying its old cases."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

import changed_closure_fixture as fixture
import changed_closure_edits_read as reader
import changed_closure as closure
import closure_manifest as manifest
import integrity
import review_transport as transport


def produce(output):
    output.mkdir()
    stage = output / 'material'
    stage.mkdir()
    store = manifest.Objects(stage)
    results = {'schema': reader.SCHEMA, 'legacy': reader.LEGACY_FIXTURE, 'phases': {}}
    with tempfile.TemporaryDirectory(prefix='zpoon-closure-edits-producer-') as tmp:
        scratch = Path(tmp).resolve()
        root = scratch / 'incremental'
        fixture.initialize(root)
        config = root / 'lean/lakefile.toml'
        config.write_text(fixture.FILES['lean/lakefile.toml'].split('[[lean_exe]]\nname = "second"')[0])
        (root / reader.PROOF).write_bytes(reader.WARNING)
        (root / reader.COMPARATOR).write_bytes(b'text-eq\n')
        fixture.write(root / 'case.json', {'first': 13, 'afterExecutableEdit': 23})
        base = None
        for phase in reader.PHASES:
            if phase in reader.EDITS:
                path, data = reader.EDITS[phase]
                (root / path).write_bytes(data)
            sources = {p.relative_to(root).as_posix(): store.retain(p, reader.identity(p))
                       for p in root.rglob('*') if p.is_file() and '.lake' not in p.relative_to(root).parts}
            case = {'source': sources}
            paths = reader.inputs(sources, store)
            source = integrity.digest(sources)
            modes = ('clean',) if phase == 'base' else ('cached',) if phase == 'comparator-only' else ('clean', 'cached')
            for mode in modes:
                key = phase + '-' + mode
                parent = base if mode == 'cached' else None
                work = root
                if mode == 'clean' and phase != 'base':
                    work = scratch / key
                    shutil.copytree(root, work, ignore=shutil.ignore_patterns('.lake'))
                logs = stage / 'producer' / key
                logs.parent.mkdir(exist_ok=True)
                folder = scratch / ('selection-' + key)
                result = closure.update(work, closure.Request(folder, source, base=parent, retained=True, logs=logs),
                                        reader.LIBRARY, [reader.APP], targets=[reader.TARGET], isolated_fixture=True)
                base_args = {} if parent is None else dict(base=parent[0], base_seal=parent[1])
                record, export, objects, local = manifest.read(folder / manifest.MANIFEST, result.seal,
                                                               require_retained=True, **base_args)
                fixture.require(export == result.export, 'different emitted export')
                for obj in objects:
                    file = local.find(obj)
                    store.retain(file, {'sha256': obj, 'bytes': file.stat().st_size})
                (folder / manifest.MANIFEST).rename(stage / (key + '.json'))
                run = None
                if mode == 'clean' or phase == 'executable':
                    raw = stage / 'runtime' / key
                    raw.parent.mkdir(exist_ok=True)
                    expected = 23 if phase == 'executable' else 13
                    run = fixture.observe(work, [reader.TARGET], [expected], raw)[reader.TARGET]
                    architecture = subprocess.run(['/usr/bin/file', '-b', run['argv'][0]], capture_output=True,
                                                  text=True, timeout=5, check=True)
                    run.update(architecture=architecture.stdout.strip(), architectureArgv=architecture.args,
                               architectureExit=architecture.returncode, architectureStdout=architecture.stdout,
                               architectureStderr=architecture.stderr)
                use = 'execute' if run is not None else 'reconsume'
                case[mode] = {'seal': result.seal, 'execution': run, 'qualification': reader.qualifier(paths, record, use)}
                if mode == modes[-1]:
                    # Fill the compact base from the authenticated materialization;
                    # raw producers still name their original base seal.
                    result_path = stage / (key + '.json')
                    compact_path = stage / (phase + '-compact.json')
                    fixture.write(compact_path, {**manifest.read_manifest(result_path, result.seal), 'base': None})
                    case['compact'] = transport.digest(compact_path)
                    base = (compact_path, case['compact'])
                if work != root:
                    shutil.rmtree(work)
                print(key, result.seal, flush=True)
            results['phases'][phase] = case
    fixture.write(stage / 'cases.json', results)


def issue(stage, output):
    paths = {p.relative_to(stage).as_posix(): p for p in stage.rglob('*')
             if p.is_file() and p.relative_to(stage).parts[0] != 'reader' and p.name != reader.INDEX}
    paths.update(reader.reader_members())
    files = {path: reader.identity(file) for path, file in paths.items()}
    index = integrity.canonical_json({'schema': reader.SCHEMA, 'files': files})
    (output / 'reader').mkdir()
    for path, file in reader.reader_members().items():
        shutil.copyfile(file, output / path)
    archive = output / 'closure-edits.tar.xz'
    pin = transport.pack(archive, paths, reader.INDEX, index)
    fixture.require(archive.stat().st_size <= 185_000_000, 'evidence exceeds packet budget')
    fixture.write(output / 'issuer.json', {'archive': reader.identity(archive), 'manifest': pin,
                                          'reader': {p: files[p] for p in sorted(reader.reader_members())}})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--issue-only', type=Path, help='use retained material without recompiling')
    args = parser.parse_args()
    out = args.output.resolve()
    if args.issue_only is None:
        produce(out)
        stage = out / 'material'
    else:
        stage = args.issue_only.resolve()
        out.mkdir()
    issue(stage, out)
