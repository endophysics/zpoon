"""Bind lifecycle actor descriptors to captured commands without opening binaries."""

from pathlib import Path, PurePosixPath
import posixpath
import re
import shlex


class ActorError(ValueError):
    """The lifecycle actor evidence cannot be associated unambiguously."""


TARGETS = {
    'branch': 'historical_branch_probe', 'sha': 'sha256-batch', 'blake': 'blake2b256-batch',
    'native': 'historical-canopy-reference', 'sdk': 'shielded_witness',
}
SCRIPT = ('tools', 'lifecycle_history.py')
SHA256 = re.compile(r'[0-9a-f]{64}')
HASH_RECORD = re.compile(r'([0-9a-f]{64}) [ *](.+)')
FILE_RECORD = re.compile(r'(.+?):\s+(Mach-O 64-bit executable arm64)')


def require(condition, stage):
    if not condition:
        raise ActorError(f'actor binding: {stage}')


def word(value):
    return isinstance(value, str) and bool(value) and not any(c in value for c in '\0\n\r')


def path(value, stage, root=None):
    require(word(value), stage)
    if not posixpath.isabs(value):
        require(root is not None, stage)
        value = str(root / value)
    return PurePosixPath(posixpath.normpath(value))


def words(value, stage):
    require(word(value), stage)
    try:
        return shlex.split(value)
    except ValueError as exc:
        raise ActorError(f'actor binding: {stage}') from exc


def read(run, name):
    try:
        return (run / name).read_text(encoding='utf-8')
    except (OSError, UnicodeError) as exc:
        raise ActorError(f'actor binding: {name}') from exc


def logged_command(run, name):
    lines = read(run, name).splitlines()
    require(bool(lines), name)
    return words(lines[0], name)


def is_python(command):
    return re.fullmatch(r'python(?:3(?:\.\d+)?t?)?', PurePosixPath(command).name, re.I) is not None


def launch_slots(launch):
    require(isinstance(launch, dict) and launch.get('architecture') == 'arm64', 'launch architecture')
    commands = launch.get('commands')
    require(isinstance(commands, dict) and commands.keys() == {'branch', 'native', 'sdk'}, 'command roles')
    for role, size in (('branch', 6), ('native', 6), ('sdk', 1)):
        argv = commands[role]
        require(isinstance(argv, list) and len(argv) == size and all(map(word, argv)), f'{role} command')
    branch, sha, blake, wrapper, init, mode = commands['branch']
    native, primitives, profile_option, profile, prefix_option, prefix = commands['native']
    require(mode == 'native', 'branch child mode')
    require((primitives, profile_option, prefix_option) == ('--primitives', '--profile', '--prefix-index'),
            'native primitive command')
    slots = dict(branch=branch, sha=sha, blake=blake, native=native, sdk=commands['sdk'][0])
    paths = {role: path(value, f'{role} command slot') for role, value in slots.items()}
    inputs = path(init, 'branch input').parent
    require(path(init, 'branch input') == inputs / 'initialize.jsonl'
            and path(profile, 'native profile') == inputs / 'profile.json'
            and path(prefix, 'native prefix index') == inputs / 'prefix.index.jsonl', 'command inputs')
    wrapper = path(wrapper, 'branch wrapper slot')
    require(wrapper not in paths.values(), 'branch wrapper aliases executable')

    tap = words(launch.get('tapCommand'), 'native tap command')
    require(len(tap) == 6 and tap[1] == '-B' and tap[3] == '_native-tap', 'native tap command')
    require(is_python(path(tap[0], 'native tap interpreter')), 'native tap interpreter')
    script = path(tap[2], 'native tap script')
    require(script.parts[-2:] == SCRIPT, 'native tap script')
    require(path(tap[4], 'native tap child') == paths['native'], 'native tap child slot')
    output = path(tap[5], 'native tap output')
    return paths, wrapper, inputs, script, output


def check_invocation(run, slots, wrapper, inputs, script, output):
    stage = 'run-command.log'
    lines = read(run, stage).splitlines()
    require(len(lines) == 1, stage)
    command = words(lines[0], stage)
    require(len(command) >= 4 and is_python(command[0]) and command[1] == '-B' and command[3] == 'run', stage)
    root = script.parents[1]
    require(path(command[2], stage, root) == script, 'run script vs native tap script')
    options = command[4:]
    expected = slots | dict(wrapper=wrapper, inputs=inputs, output=output)
    require(len(options) == 2 * len(expected) and set(options[::2]) == {'--' + key for key in expected}, stage)
    for option, value in zip(options[::2], options[1::2], strict=True):
        role = option[2:]
        require(path(value, stage, root) == expected[role], f'{role} run-command slot')
    return root


def check_builds(run, slots, root):
    branch = logged_command(run, 'branch-build-command.log')
    require(branch == ['lake', 'build', TARGETS['branch']], 'branch build target')
    for log, kind, roles in (
        ('hash', '--bin', ('sha', 'blake')),
        ('native', '--bin', ('native',)),
        ('sdk', '--example', ('sdk',)),
    ):
        stage = f'{log} build command'
        command = logged_command(run, f'{log}-build-command.log')
        require(command[:3] == ['cargo', '+stable', 'build'], stage)
        pairs = {}
        flags = set()
        it = iter(command[3:])
        for option in it:
            if option in ('--locked', '--release'):
                require(option not in flags, stage)
                flags.add(option)
            else:
                require(option in ('--target-dir', '-p', '--manifest-path', kind), stage)
                value = next(it, None)
                require(word(value) and not value.startswith('-'), stage)
                require(option == kind or option not in pairs, stage)
                pairs.setdefault(option, []).append(value)
        require(flags == {'--release', '--locked'} and '--target-dir' in pairs, stage)
        if log == 'hash':
            require(pairs.get('-p') == ['zebra-oracle'] and '--manifest-path' not in pairs, stage)
        else:
            require('-p' not in pairs and '--manifest-path' in pairs
                    and path(pairs['--manifest-path'][0], stage, root) == root/'crates/offline-native/Cargo.toml', stage)
        require(sorted(pairs.get(kind, [])) == sorted(TARGETS[r] for r in roles), f'{log} build targets')
        base = path(pairs['--target-dir'][0], stage, root) / 'release'
        if kind == '--example':
            base /= 'examples'
        for role in roles:
            require(slots[role] == base / TARGETS[role], f'{role} build output slot')


def check_identities(run, slots, descriptors, root):
    checksums = {}
    architectures = set()
    for line in read(run, 'identities.log').splitlines():
        if match := HASH_RECORD.fullmatch(line):
            sha, filename = match.groups()
            key = path(filename, 'checksum record', root)
            require(key not in checksums, 'duplicate checksum record')
            checksums[key] = sha
        elif match := FILE_RECORD.fullmatch(line):
            key = path(match[1], 'architecture record', root)
            require(key not in architectures, 'duplicate architecture record')
            architectures.add(key)
        else:
            raise ActorError('actor binding: malformed identities.log record')
    for role, key in slots.items():
        require(key in architectures, f'{role} architecture record')
        require(checksums.get(key) == descriptors[role]['sha256'], f'{role} checksum record')


def check_actors(launch, run: Path | None = None) -> None:
    """Check launch slots and, when available, the captured invocation and build records."""
    slots, wrapper, inputs, script, output = launch_slots(launch)
    descriptors = launch.get('executables')
    require(isinstance(descriptors, dict) and descriptors.keys() == slots.keys(), 'descriptor roles')
    for role, executable in slots.items():
        desc = descriptors[role]
        require(isinstance(desc, dict) and desc.get('path') == executable.name == TARGETS[role]
                and type(desc.get('bytes')) is int and desc['bytes'] > 0
                and isinstance(desc.get('sha256'), str) and SHA256.fullmatch(desc['sha256']),
                f'{role} executable descriptor')
    if run is not None:
        root = check_invocation(run, slots, wrapper, inputs, script, output)
        check_builds(run, slots, root)
        check_identities(run, slots, descriptors, root)
