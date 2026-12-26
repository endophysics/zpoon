#!/usr/bin/env python3
"""Issue or verify a scoped Poseidon distribution beside an unchanged SQNP index."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

PARENT = '01ccd632d27b8a5ead5eefeed8eb6b62f0a9e295f7a20c6e4de74b35860c05a9'
SCOPE = 'sqnp.poseidon-nu8-port.v1'
BOOTSTRAP = ('readback.py', 'qualification_roles.py', 'review_transport.py')
P_SIDECARS = ('poseidon-receipt.json', 'poseidon-controls.json')
PRESENT = 'present'
RETAINED = 'retained elsewhere'
BLOCKED = 'not executed/blocked'
ROLES = ('poseidon', 'nu8-poseidon-source', 'nu8-poseidon-observations')
CLAIMS = {
    'original-main-poseidon': {
        'roles': ['poseidon'], 'sidecars': list(P_SIDECARS),
        'requires': ['28 exact arithmetic cases and round cuts', 'four SDK authorization inputs and results',
                     'two deterministic note openings', 'indexed lifecycle, rejected publication and healthy continuation',
                     'original private closure, positive dependency-only client and mutation challenges'],
        'status': PRESENT,
    },
    'nu8-port': {
        'roles': list(ROLES), 'sidecars': list(P_SIDECARS),
        'requires': ['same original inputs and independent arithmetic reference',
                     'fresh interpreted and linked arithmetic and dependent native output',
                     'arithmetic and historical private audits with source and build bindings',
                     'fresh external ordinary and opt-in historical consumers',
                     'unchanged and altered executable, source and compiler controls'],
        'status': PRESENT,
    },
    'full-selected-pair': {'status': RETAINED, 'index': PARENT},
    'post-activation-v7-adoption': {'status': BLOCKED, 'reason': 'outside this synchronization scope'},
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def checked(path):
    need(path.is_file() and path.absolute() == path.resolve() and path.stat().st_nlink == 1,
         f'missing or indirect distribution member: {path.name}')
    return path


def identity(path):
    with checked(path).open('rb') as stream:
        return {'bytes': path.stat().st_size, 'sha256': hashlib.file_digest(stream, 'sha256').hexdigest()}


def authenticated(path, expected):
    need(identity(path)['sha256'] == expected, 'untrusted distribution index')
    return json.loads(path.read_bytes())


def bootstrap(directory, parent):
    for name in BOOTSTRAP:
        need(identity(directory/name) == parent['readers'][name], 'untrusted bootstrap reader: ' + name)
    sys.path.insert(0, str(directory))
    import readback
    import review_transport
    return readback, review_transport


def statuses(parent):
    return {
        'archives': {name: PRESENT if name == 'poseidon' else RETAINED for name in parent['archives']} |
                    {name: PRESENT for name in ROLES[1:]},
        'bootstrap': {name: PRESENT for name in (*BOOTSTRAP, 'delivery.py')},
        'originalSidecars': {name: PRESENT if name in P_SIDECARS else RETAINED for name in parent['sidecars']},
        'semanticProjection': 'reconstructible from present data',
        'rebuild': RETAINED,
        'v7-adoption': BLOCKED,
    }


def create(original, source, observations, output):
    parent = authenticated(original/'index.json', PARENT)
    readback, transport = bootstrap(original, parent)
    output.mkdir()
    shutil.copyfile(original/'index.json', output/'original-index.json')
    shutil.copyfile(Path(__file__), output/'delivery.py')
    for name in (*BOOTSTRAP, *P_SIDECARS, 'poseidon.tar.xz'):
        shutil.copyfile(checked(original/name), output/name)
    archives = {'poseidon': parent['archives']['poseidon']}
    selection = transport.load(source/'selection.json')
    for name, root in zip(ROLES[1:], (source, observations), strict=True):
        files = {path: root/transport.relative(path) for path in transport.archive_files(root)}
        exclusions = (transport.load(root/'excluded-executables.json') if root == observations else [])
        archives[name] = readback.pack_role(output/(name+'.tar.xz'), files, exclusions)
    names = ('original-index.json', 'delivery.py', *BOOTSTRAP, *P_SIDECARS)
    index = {'schema': SCOPE, 'parent': PARENT, 'claims': CLAIMS, 'roles': statuses(parent),
             'archives': archives, 'sidecars': {name: identity(output/name) for name in names},
             'portSelection': selection}
    path = output/'index.json'
    path.write_text(json.dumps(index, indent=2, sort_keys=True) + '\n')
    return identity(path)


def verify(directory, work, expected, require_full):
    need(Path(__file__).absolute().parent == directory, 'use the distribution-local reader')
    path = directory/'index.json'
    index = authenticated(path, expected)
    need(index['schema'] == SCOPE and not require_full, 'partial distribution is not full selected-pair qualification')
    parent_path = directory/'original-index.json'
    parent = authenticated(parent_path, PARENT)
    readback, transport = bootstrap(directory, parent)
    index, parent = transport.load(path), transport.load(parent_path)
    need(index['parent'] == PARENT and index['claims'] == CLAIMS and index['roles'] == statuses(parent),
         'unapproved qualification scope or role status')
    need(index['portSelection']['baselineContract'] == parent['selected']['nu8']['contract'],
         'foreign baseline contract selection')
    need(set(index['archives']) == set(ROLES), 'missing required archive role')
    need(index['archives']['poseidon'] == parent['archives']['poseidon'], 'different original P archive identity')
    sidecars = {'original-index.json', 'delivery.py', *BOOTSTRAP, *P_SIDECARS}
    need(index['sidecars'].keys() == sidecars, 'missing or unknown reader dependency')
    need({p.name for p in directory.iterdir()} == {'index.json', *sidecars, *(x + '.tar.xz' for x in ROLES)},
         'incomplete or unexpected distribution membership')
    for name, wanted in index['sidecars'].items():
        need(identity(directory/name) == wanted, 'wrong sidecar identity: ' + name)
    need(all(index['sidecars'][name] == parent['sidecars'][name] for name in P_SIDECARS), 'different original P sidecar')
    work.mkdir()
    roles = readback.check_archives(index, directory, work)
    from qualification_roles import registry
    original = registry['poseidon'](roles, directory, work, parent)
    need(readback.semantic_hash(original) == parent['checks']['poseidon'], 'changed original P semantic projection')
    source, observations = (roles[name] for name in ROLES[1:])
    need(transport.load(source/'selection.json') == index['portSelection'], 'foreign selected port source or contract')
    runner = checked(source/'tools/poseidon/port_review.py')
    replay = readback.reader_process(source, ['-I', runner, observations, roles['poseidon']], scratch=work)
    return {'scope': SCOPE, 'fullSelectedPair': False, 'original': original, 'nu8Port': json.loads(replay)}


def full(directory, work, expected):
    need(expected == PARENT, 'full selected-pair requires the independent original index identity')
    index = authenticated(directory/'index.json', expected)
    bootstrap(directory, index)
    need(set(p.name for p in directory.iterdir()) == {
        'index.json', *index['readers'], *index['sidecars'], *(name+'.tar.xz' for name in index['archives'])},
        'full selected-pair requirements unavailable')
    subprocess.run([sys.executable, '-I', '-B', directory/'readback.py', directory, work,
                    '--index-sha256', expected], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='mode', required=True)
    issue = sub.add_parser('create')
    for name in ('original', 'source', 'observations', 'output'):
        issue.add_argument(name, type=Path)
    for name in ('verify', 'full'):
        reader = sub.add_parser(name)
        reader.add_argument('directory', type=Path)
        reader.add_argument('work', type=Path)
        reader.add_argument('--index-sha256', required=True)
        if name == 'verify':
            reader.add_argument('--require-full', action='store_true')
    opts = parser.parse_args()
    if opts.mode == 'create':
        result = create(*(getattr(opts, n).resolve() for n in ('original', 'source', 'observations', 'output')))
    elif opts.mode == 'full':
        full(opts.directory.resolve(strict=True), opts.work.absolute(), opts.index_sha256)
        return
    else:
        result = verify(opts.directory.resolve(strict=True), opts.work.absolute(), opts.index_sha256, opts.require_full)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    try:
        main()
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
