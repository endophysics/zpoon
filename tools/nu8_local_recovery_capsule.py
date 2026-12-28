#!/usr/bin/env python3
"""Issue or reconsume the standalone, regular-file NU8 recovery runtime capsule."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import review_transport as transport

ROLE = 'nu8-ironwood-runtime'
MAX_COMPRESSED = 200_000_000
READER = 'nu8_local_recovery_read.py'


def issue(root, archive):
    from nu8_local_recovery_cases import HELPERS, emit, identity, need, wire
    from nu8_local_recovery_read import files

    need(archive.name == ROLE+'.tar.xz' and not (root/'manifest.json').exists(), 'fresh exact runtime role')
    reader = root/'reader'
    reader.mkdir()
    for name in (Path(__file__).name, READER, 'nu8_local_recovery_cases.py', 'nu8_local_recovery_run.py',
                 'review_transport.py', *HELPERS):
        shutil.copyfile(HERE/name, reader/name)
    roster = files(root)
    data = wire(dict(role=ROLE,schemaVersion=1,siblings=[],files=roster))
    seal = transport.pack(archive,{k:root/k for k in roster},'manifest.json',data)
    need(archive.stat().st_size <= MAX_COMPRESSED, 'compressed runtime capsule too large')
    record = dict(role=ROLE,schemaVersion=1,siblings=[],archive=identity(archive),manifest=seal,
                  files=len(roster),reader='reader/'+READER,transport=identity(HERE/'review_transport.py'),
                  launcher=identity(Path(__file__)))
    emit(archive.with_name(ROLE+'.pin.json'),record)
    print(wire(record).decode(),end='')


def read(archive, pin, expected, controls):
    transport.require(archive.name == ROLE+'.tar.xz', 'wrong role archive')
    transport.require(transport.digest(pin) == expected, 'runtime pin identity')
    meta = transport.load(pin)
    transport.require([meta['role'], meta['schemaVersion'], meta['siblings'], meta['reader']] ==
                      [ROLE,1,[],'reader/'+READER], 'wrong standalone role')
    transport.require(0 < archive.stat().st_size == meta['archive']['bytes'] <= MAX_COMPRESSED
                      and transport.digest(archive) == meta['archive']['sha256'], 'runtime archive identity')
    transport.require(transport.digest(Path(__file__)) == meta['launcher']['sha256'] and
                      transport.digest(HERE/'review_transport.py') == meta['transport']['sha256'], 'detached bootstrap identity')
    with tempfile.TemporaryDirectory() as work:
        bundle = Path(work).resolve()/'checked'
        transport.unpack(archive,bundle,'manifest.json',meta['manifest'])
        raw = transport.load(bundle/'manifest.json')
        transport.require(len(raw['files']) == meta['files'], 'runtime member count')
        argv = [sys.executable,'-I','-S','-B',str(bundle/meta['reader']),str(bundle)]
        if controls:
            argv.append('--controls')
        # The reader is data-only. Disable user/module lookup and do not inherit producer paths.
        child = sp.run(argv,cwd=bundle,env={k:os.environ[k] for k in ('TMPDIR',) if k in os.environ},
                       capture_output=True,timeout=60)
        transport.require(child.returncode == 0 and not child.stderr,
                          'ordinary runtime reader refused: '+child.stderr.decode(errors='replace'))
        sys.stdout.buffer.write(child.stdout)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='op',required=True)
    create = sub.add_parser('issue')
    create.add_argument('root',type=Path)
    create.add_argument('archive',type=Path)
    consume = sub.add_parser('read')
    consume.add_argument('archive',type=Path)
    consume.add_argument('pin',type=Path)
    consume.add_argument('pin_sha256')
    consume.add_argument('--controls',action='store_true')
    a = p.parse_args()
    if a.op == 'issue':
        issue(a.root.resolve(),a.archive.resolve())
    else:
        read(a.archive.resolve(),a.pin.resolve(),a.pin_sha256,a.controls)


if __name__ == '__main__':
    main()
