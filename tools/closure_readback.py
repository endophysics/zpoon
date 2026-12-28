#!/usr/bin/env python3
"""Verify or compact a changed-closure export with an independent manifest seal."""
import argparse
import json
from pathlib import Path
import sys

# Isolated mode must load the independently selected adjacent reader, never
# modules from a producer checkout, ambient PYTHONPATH, or the capsule.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_manifest as closure
import integrity
import review_transport as transport


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    for name in ('verify', 'compact', 'pack', 'extract'):
        command = commands.add_parser(name)
        command.add_argument('input', type=Path)
        command.add_argument('--sha256', required=True)
        command.add_argument('--base', type=Path)
        command.add_argument('--base-sha256')
        command.add_argument('--require-retained', action='store_true')
        if name != 'verify':
            command.add_argument('output', type=Path)
        else:
            command.add_argument('--export', type=Path, help='write the exact complete environment JSON to a fresh file')
    args = parser.parse_args()
    if bool(args.base) != bool(args.base_sha256):
        parser.error('base manifest and independent base seal must be provided together')
    options = dict(base=args.base.absolute() if args.base else None, base_seal=args.base_sha256)
    path = args.input.absolute()
    if args.command == 'extract':
        closure.require(path.name.endswith('.tar.xz') and path.stat().st_size <= closure.ARCHIVE_LIMIT,
                        'invalid compressed closure transport')
        folder = args.output.absolute()
        transport.unpack(path, folder, closure.MANIFEST, closure.seal(args.sha256))
        path = folder / closure.MANIFEST
    if args.command == 'compact':
        seal = closure.compact(path, args.sha256, args.output.absolute(), **options,
                               require_retained=args.require_retained)
        print(json.dumps({'manifest': str(args.output / closure.MANIFEST), 'sha256': seal, 'base': None}, sort_keys=True))
    elif args.command == 'pack':
        seal = closure.pack(path, args.sha256, args.output.absolute(), **options)
        print(json.dumps({'archive': str(args.output), 'manifest_sha256': seal, 'bytes': args.output.stat().st_size},
                         sort_keys=True))
    else:
        record, exported, objects, _ = closure.read(path, args.sha256, **options, require_retained=args.require_retained)
        if args.command == 'extract':
            expected = {closure.MANIFEST, *(closure.object_path(key).as_posix() for key in objects)}
            if args.base is not None:
                expected -= {(closure.object_path(key)).as_posix() for key in objects
                             if (args.base.absolute().parent / closure.object_path(key)).exists()}
            closure.require(transport.archive_files(path.parent) == expected, 'archive contains undeclared closure objects')
        elif args.export:
            with args.export.open('xb') as stream:
                stream.write(integrity.canonical_json(exported))
        print(json.dumps({'manifest_sha256': args.sha256, 'source_sha256': record['source'],
                          'effective_sha256': record['effective'], 'objects': len(objects),
                          'roots': record['metrics']['selection'], 'tombstones': record['tombstones'],
                          'readback': 'detached closure semantics; no compiler or worker execution'}, sort_keys=True))


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError) as exc:
        sys.exit(f'closure readback blocked: {exc}')
