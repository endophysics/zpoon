"""Launch configured workers only from explicit roles, never from a saved argv."""
from pathlib import Path
import re

from nu8_acceptance_campaign import PINS, SOURCES
from observations import identity, sha256

ROOT = Path(__file__).resolve().parents[1]
PROFILE = 'profiles/configured-regtest-nu7.json'
LOCK = ROOT / 'crates/bonsai-native/Cargo.lock'
NATIVE = {'sha': 'sha256-batch', 'blake': 'blake2b256-batch',
          'native': 'historical-canopy-reference', 'pq': 'bonsai-native', 'shielded': 'shielded-native'}
LEAN = {'worker': 'nu8_acceptance', 'selection': 'nu8_selection',
        'vm': 'v7_pq_probe', 'probe': 'bonsai_concrete_probe'}


def add_arguments(parser):
    for role, name in NATIVE.items():
        parser.add_argument('--' + role, type=Path, required=True, help=name + ' executable')


def programs(paths):
    result = {}
    for key, path in paths.items():
        item = identity(path, executable=True)
        result[key] = {'path': item['path'], 'sha256': item['sha256']}
    return result


def validate_ids(ids):
    if not isinstance(ids, dict) or set(ids) != NATIVE.keys() | LEAN.keys():
        raise ValueError('Bonsai program role inventory')
    for role, record in ids.items():
        if (not isinstance(record, dict) or record.keys() != {'path', 'sha256'}
                or not isinstance(record['path'], str) or not Path(record['path']).is_absolute()
                or '\0' in record['path'] or not isinstance(record['sha256'], str)
                or not re.fullmatch('[a-f0-9]{64}', record['sha256'])):
            raise ValueError('Bonsai program identity: ' + role)


def check_prefix(prefix):
    for name in ('initialize.jsonl', 'advance.jsonl'):
        if sha256(prefix / name) != PINS['Prefix-complete/' + name]:
            raise ValueError('configured prefix identity: ' + name)
    if sha256(ROOT / PROFILE) != SOURCES[PROFILE]:
        raise ValueError('configured profile identity')


def _argv(ids, profile, prefix, mode, selection):
    role = 'selection' if selection else 'worker'
    args = [ids[role]['path']]
    if mode == 'local':
        args.append('--local-bonsai')
    args.extend(['--legacy-h600', str(profile), str(prefix / 'initialize.jsonl'),
                 str(prefix / 'advance.jsonl'), *(ids[k]['path'] for k in ('sha', 'blake', 'native', 'pq')),
                 ids['pq']['sha256'], sha256(LOCK), ids['shielded']['path']])
    if selection:
        args.append('599')
    return args


def command(args, prefix, *, selection=False):
    check_prefix(prefix)
    paths = {key: getattr(args, key) for key in NATIVE}
    paths['selection' if selection else 'worker'] = args.worker
    return _argv(programs(paths), ROOT / PROFILE, prefix.resolve(strict=True), 'native', selection)


def check_argv(argv, mode, ids, *, selection=False):
    """Recorded paths are labels; do not resolve or open any of them."""
    if (mode not in ('native', 'local') or not isinstance(argv, list) or len(argv) < 6
            or not all(isinstance(s, str) and '\0' not in s for s in argv)):
        raise ValueError('Bonsai command shape')
    start = 3 if mode == 'local' else 2
    profile = Path(argv[start])
    prefix = Path(argv[start + 1]).parent
    if (not profile.is_absolute() or profile.parts[-2:] != Path(PROFILE).parts
            or not prefix.is_absolute() or prefix.name != 'Prefix-complete'
            or argv != _argv(ids, profile, prefix, mode, selection)):
        raise ValueError('Bonsai worker command, role or mode')
