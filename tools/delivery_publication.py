"""Join actual NU8 publication observations to the selected pair's build inputs."""

from os.path import normpath
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from delivery_historical import linked
from delivery_read import identity, load, require, selected_path, selection
from nu8_parallel_batch_publication import check as publication


def check(root, packet, source):
    report = publication(root, packet, source)
    actors = report['actors']
    shared = selected_path(root, selection(root)['checkpoint']['main']['packet'], directory=True)
    providers = load(shared / 'runtime.json')['providers']
    for key, role in (('sha', 'sha'), ('blake', 'blake'), ('native', 'note')):
        require({k: actors[key][k] for k in ('bytes', 'sha256')} == providers[role],
                'different shared provider: ' + key)

    builds = selected_path(root, 'evidence/nu8-links', directory=True)
    report['workers'] = {}
    for key in ('acceptance', 'selection'):
        actor = actors[key]
        report['workers'][key] = linked(builds / actor['file'], source, {'actor': actor}, identity,
                                        target=actor['file'], lanes=())
    shielded = builds / 'shielded'
    inv = (shielded / 'invocation.txt').read_text().splitlines()[-1]
    require(inv == 'cargo +1.91.0 build --release --locked --offline --manifest-path crates/shielded-native/Cargo.toml',
            'different shielded build')
    lines = (shielded / 'identities.sha256').read_text().splitlines()
    lines.extend((shielded / 'imports.sha256').read_text().splitlines())
    hashes = {path: digest for digest, path in (line.split('  ', 1) for line in lines)}
    require(len(hashes) == len(lines) and
            [digest for path, digest in hashes.items() if Path(path).name == 'shielded-native'] ==
            [actors['shielded']['sha256']], 'residual executable identity')
    dependencies = (shielded / 'shielded-native.d').read_text().split(': ', 1)[1].split()
    inputs = {'crates/shielded-native/Cargo.lock', 'crates/shielded-native/Cargo.toml'}
    origin = Path((shielded / 'invocation.txt').read_text().splitlines()[0].removeprefix('cwd='))
    for dep in dependencies:
        # The producer's dep-info includes a relative #[path] import of
        # offline-native's recovery code. Never consult the producer's checkout.
        inputs.add(Path(normpath(dep)).relative_to(origin).as_posix())
    for name in inputs:
        require(identity(selected_path(source, name))['sha256'] == hashes[name], 'residual build input: ' + name)
    report['residual'] = dict(invocation=inv, inputs=sorted(inputs), evidence=identity(shielded / 'identities.sha256'))
    return report
