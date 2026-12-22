#!/usr/bin/env python3
"""Build the pinned transition observer or check a retained build record."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess

import nu8_acceptance_identity as identity

import modern_build

ROOT = Path(__file__).resolve().parents[1]


def test_command(closure):
    return [closure['configuration']['command'][0], 'test','--locked','--offline','--release',
            '--bin','modern-transition','-j','6']


def test_receipt(output, evidence):
    closure = identity.load(output/'closure.json')
    modern_build.validate(ROOT,output,closure)
    config = closure['configuration']
    cmd = test_command(closure)
    evidence.mkdir(parents=True,exist_ok=True)
    log = evidence/'reference-tests.log'
    with log.open('xb') as stream:
        result = subprocess.run(cmd,cwd=config['cwd'],env=config['environment'],stdout=stream,stderr=subprocess.STDOUT,check=True)
    binary, = re.findall(r'Running unittests src/main.rs \(([^)]+)\)',log.read_text())
    identity.dump(evidence/'receipt.json',dict(command=cmd,exit=result.returncode,closure=identity.info(output/'closure.json'),
                  log=identity.info(log),testExecutable=identity.info(Path(binary))))
    print(log.read_text().split('running 5 tests')[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    build = commands.add_parser('build', help='build in a new private workspace')
    build.add_argument('output', type=Path)
    build.add_argument('--root', type=Path, default=ROOT)
    build.add_argument('--zebra', type=Path, required=True)
    build.add_argument('--zips', type=Path, required=True)
    tests = commands.add_parser('test', help='exercise typed failures and delayed callbacks against the staged overlay')
    tests.add_argument('output',type=Path)
    tests.add_argument('evidence',type=Path)
    verify = commands.add_parser('verify', help='verify retained build evidence without upstream sources or Git')
    verify.add_argument('output', type=Path)
    verify.add_argument('--root', type=Path, default=ROOT)
    args = parser.parse_args()
    if args.command == 'test':
        test_receipt(args.output,args.evidence)
    elif args.command == 'build':
        args.output.mkdir(parents=True, exist_ok=True)
        if any(args.output.iterdir()):
            raise ValueError('output directory must be empty')
        binary, closure = modern_build.build(args.root, args.output, args.zebra, args.zips)
        with (args.output / 'closure.json').open('x') as stream:
            json.dump(closure, stream, sort_keys=True, indent=2)
            stream.write('\n')
        print(binary)
    else:
        closure = json.loads((args.output / 'closure.json').read_bytes())
        modern_build.validate(args.root, args.output, closure)
        print('build evidence verified; executable presence and execution are separate claims')


if __name__ == '__main__':
    main()
