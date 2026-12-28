#!/usr/bin/env python3
"""Join §6 observations with exactly the deployed actor sources and portable reader."""
import argparse
import importlib
from pathlib import Path
import subprocess as sp
import sys
import tempfile

from nu8_local_recovery_cases import emit, identity, load, need, same
from nu8_local_recovery_run import copy
from nu8_script_read import REUSED_COMPONENTS, files
from nu8_script_run import HERE, HISTORY_LANES, VECTOR_ACTOR
from nu8_script_vectors import FLAGS

MAX_ARCHIVE = 185_000_000
TARGETS = ('nu8_acceptance', 'nu8_selection', VECTOR_ACTOR)
BASE = 'a0dcad6642d8b491ce51f9ad1dff33508e7c5fd9'
BOOTSTRAP = '''from pathlib import Path
import sys
root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / "reader"))
sys.argv.insert(1, str(root))
from nu8_script_read import main
main()
'''


def reader_dependencies():
    # The unchanged check_scripts comparator loads this one owner lazily.
    importlib.import_module('nu8_resource_old')
    return sorted({Path(m.__file__).stem for m in tuple(sys.modules.values()) if getattr(m, '__file__', None)
                   and Path(m.__file__).parent == HERE})


def join(packet, prior, deployment, build=None):
    info = load(deployment / 'measured.json')
    same(set(TARGETS) <= set(info['workers']), True, 'actually built all §6 probe targets')
    for lane in (*FLAGS, *HISTORY_LANES):
        actor = load(packet / 'lanes' / lane / 'command.json')['actor']
        same({k: actor[k] for k in ('sha256', 'bytes')}, info['workers'][actor['name']]['binary'], 'observed actor build association')
    for f, pin in REUSED_COMPONENTS.items():
        dest = packet / 'inputs/reused-components' / f
        if prior is not None:
            copy(prior / 'evidence' / f, dest, pin)
        else:
            same(identity(dest)['sha256'], pin, 'authenticated reused component: ' + f)
    for n in ('measured.json', *(f'{t}.{s}' for t in TARGETS for s in ('rsp', 'trace'))):
        copy(deployment / n, packet / 'actors' / n)
    for path in (deployment / 'source').rglob('*'):
        if path.is_file():
            copy(path, packet / 'actors' / path.relative_to(deployment))
    # The normalized link metadata and raw parent build observations serve
    # distinct roles. Keep the original raw linker files, not object binaries.
    link = deployment.parent / 'link' if build is None else build
    original = load(link / 'build.json')
    same(original['revision'], info['sourceRevision'], 'same build source revision')
    for n in ('build.json', 'exit.json', 'build.log', 'selection.json'):
        copy(link / n, packet / 'actors/build' / n)
    launches = [load(packet / 'lanes' / lane / 'command.json') for lane in (*FLAGS, *HISTORY_LANES)]
    captured = {row['actor']['name']: Path(row['paths']['@actor']) for row in launches}
    for n in TARGETS:
        for ext, key in [('trace', 'trace'), ('rsp', 'response')]:
            copy(captured[n].with_suffix('.' + ext), packet / 'actors/build' / (n + '.' + ext),
                 original['programs'][n][key])
    for name in reader_dependencies():
        copy(HERE / (name + '.py'), packet / 'reader' / (name + '.py'))
    (packet / 'read.py').write_text(BOOTSTRAP)
    emit(packet / 'roles.json', {
        'scope': '01 §6 scoped execution, not a proof audit or native verification theorem',
        'startingBranch': BASE,
        'present': ['original block and vector inputs', 'actual actor stdout/stderr and launch commands',
                    'native Script worker pipes', 'selected deployed Lean source and link receipts',
                    'authenticated earlier state and primitive readback slices'],
        'reconstructible': ['independent VM and message expectations', 'mixed fixture construction (without mining)'],
        'retainedElsewhere': ['deployed arm64 actors and Lean logical artifact groups', 'complete prior component campaigns',
                              'full historical native build and signature/proof provider source provenance'],
        'notClaimed': ['universal native equivalence', 'security or availability of whole validator',
                       'new execution during detached readback', 'compiled source mutants in this packet'],
        'rebuild': 'Lean 4.37.1 and package pins, selected Zebra/Rust workers, native SDK and embedded helpers; no rebuild on detached readback',
        'read': 'PATH= /absolute/python3 -I -S -B read.py --pin EXTERNAL_SHA256',
        'controls': 'PATH= /absolute/python3 -I -S -B read.py --pin EXTERNAL_SHA256 --controls',
    })
    emit(packet / 'seal.json', files(packet))
    return identity(packet / 'seal.json')['sha256']


def detached(packet, archive, pin):
    need(not archive.exists(), 'do not overwrite evidence archive')
    sp.run(['tar', '--no-xattrs', '-cJf', str(archive), '-C', str(packet.parent), packet.name], check=True,
           env={'PATH': '/usr/bin:/bin', 'COPYFILE_DISABLE': '1', 'XZ_OPT': '-T2 -6'})
    need(archive.stat().st_size <= MAX_ARCHIVE, 'archive exceeds scoped evidence byte bound')
    with tempfile.TemporaryDirectory(prefix='nu8-script-detached-') as t:
        where = Path(t)
        sp.run(['tar', '-xf', str(archive), '-C', str(where)], check=True)
        root = where / packet.name
        for label, flags in [('readback', []), ('controls', ['--controls'])]:
            cmd = [sys.executable, '-I', '-S', '-B', 'read.py', '--pin', pin, *flags]
            proc = sp.run(cmd, cwd=root, env={'PATH': ''}, capture_output=True, timeout=180)
            (archive.parent / (archive.name + '.' + label + '.json')).write_bytes(proc.stdout)
            (archive.parent / (archive.name + '.' + label + '.stderr')).write_bytes(proc.stderr)
            emit(archive.parent / (archive.name + '.' + label + '.launch.json'),
                 {'argv': cmd, 'cwd': str(root), 'environment': {'PATH': ''}, 'exit': proc.returncode})
            same(proc.returncode, 0, 'detached positive/control execution: ' + label)
    emit(archive.parent / (archive.name + '.pin.json'), {'archive': identity(archive), 'sealSha256': pin})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ('packet', 'deployment', 'archive'):
        p.add_argument('--' + k, type=lambda s: Path(s).resolve(), required=True)
    p.add_argument('--prior', type=lambda s: Path(s).resolve(), help='required only without authenticated reused inputs')
    p.add_argument('--build', type=lambda s: Path(s).resolve(), help='matching original build receipt; defaults to sibling link directory')
    a = p.parse_args()
    pin = join(a.packet, a.prior, a.deployment, a.build)
    detached(a.packet, a.archive, pin)


if __name__ == '__main__':
    main()
