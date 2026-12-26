"""Validate retained worker records without claiming to re-identify the binaries."""
import re

from nu8_route_compare import require


VERSION = r'[0-9]+\.[0-9]+\.[0-9]+(?:-[A-Za-z0-9.-]+)?'


def field(record, key):
    return record.get(key) if isinstance(record, dict) else None


def match(pattern, value):
    return re.fullmatch(pattern, value) if isinstance(value, str) else None


def is_sha256(value):
    return match(r'[a-f0-9]{64}', value) is not None


def positive_int(value):
    return type(value) is int and value > 0


def validate(identity: dict, entry: str, compiled: dict | None = None) -> None:
    """Check one lane and, when selected, its unchanged-build anchor."""
    require(entry in ('acceptance', 'selection'), 'worker entrypoint')
    name = 'nu8_' + entry
    worker = field(identity, 'worker')
    require(isinstance(worker, dict) and worker and worker.keys() <= {'name', 'bytes', 'sha256', 'architecture'},
            'worker identity record')
    require(worker.get('name') == name, 'worker executable role')
    require(positive_int(worker.get('bytes')), 'worker byte length')
    require(is_sha256(worker.get('sha256')), 'worker SHA-256')

    architecture = worker.get('architecture')
    machine = match(r'Mach-O 64-bit executable (arm64|x86_64)', architecture)
    require(machine is not None, 'worker architecture')
    providers = field(identity.get('provider'), 'programs')
    require(isinstance(providers, dict) and 'shielded' in providers and
            all(field(p, 'architecture') == architecture for p in providers.values()),
            'worker/provider architecture mismatch')

    tools = identity.get('tools')
    require(isinstance(tools, dict) and tools.keys() == {'lean', 'lake', 'dependencies'}, 'worker build tools record')
    lean = match(rf'Lean \(version ({VERSION}), ([A-Za-z0-9_.-]+), commit [a-f0-9]{{40}}, [A-Za-z]+\)',
                 tools['lean'])
    require(lean is not None, 'worker compiler identity')
    require(match(rf'{machine[1]}-apple-darwin(?:[0-9]+(?:\.[0-9]+)*)?', lean[2]) is not None,
            'worker/compiler architecture mismatch')
    lake = match(rf'Lake version {VERSION}(?:\+[A-Za-z0-9.-]+)? \(Lean version ({VERSION})\)', tools['lake'])
    require(lake is not None and lake[1] == lean[1], 'worker Lake identity')
    deps = tools['dependencies']
    require(isinstance(deps, dict) and deps.keys() == {'bytes', 'sha256'} and
            positive_int(deps['bytes']) and is_sha256(deps['sha256']), 'worker dependency identity')

    if compiled is None:
        return
    require(field(compiled, 'differences') == [], 'compiled worker build differences')
    build = field(compiled.get('programs'), name)
    require(isinstance(build, dict) and build and build.keys() <= {'atCapture', 'finalBuild', 'bytes'},
            'compiled worker record')
    require(is_sha256(build.get('atCapture')), 'compiled worker capture SHA-256')
    require(is_sha256(build.get('finalBuild')), 'compiled worker final-build SHA-256')
    require(build['atCapture'] == build['finalBuild'], 'compiled worker capture/final-build mismatch')
    require(positive_int(build.get('bytes')), 'compiled worker byte length')
    require(worker['sha256'] == build['atCapture'], 'worker/build capture SHA-256 mismatch')
    require(worker['bytes'] == build['bytes'], 'worker/build byte length mismatch')
