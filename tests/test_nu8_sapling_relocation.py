"""Exercise the activation supplement's path and identity checks, not the campaign."""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import nu8_local_sapling_supplement as activation


class ActivationRelocation(unittest.TestCase):
    def test_relocated_selection_matches_every_original_actor(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            prior = root / 'fork'
            prior.mkdir()
            old = root / 'old binaries'
            old.mkdir()
            paths = {k: old / name for k, name in activation.c.ACTOR_NAMES.items() if k != 'acceptance'}
            for k, path in paths.items():
                path.write_bytes(k.encode())
            relays = [activation.c.wrapper(root, prior, role, paths, True) for role in activation.PROBES]
            argv = [str(paths['selection']), '--local-sapling', *activation.STARTUP, str(paths['sha']),
                    str(paths['blake']), relays[0], str(paths['pq']), activation.f.seal(paths['pq'])['sha256'],
                    '0' * 64, relays[1], '505']
            actors = {k: activation.f.seal(path) for k, path in paths.items()}
            activation.f.save(prior / 'launch.json', dict(argv=argv, actors=actors))
            bins = old.rename(root / 'new binaries')
            original, moved = activation.selected_launch(prior, str(bins))
            self.assertEqual(original['argv'], argv)
            self.assertEqual(moved, {k: bins / path.name for k, path in paths.items()})
            moved['shielded'].write_bytes(b'new provider')
            with self.assertRaisesRegex(ValueError, 'executables changed'):
                activation.selected_launch(prior, str(bins))

    def test_guard_does_not_use_the_recorded_interpreter_or_log_directory(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            paths = dict(python=sys.executable, source=str(root), output=str(root / 'new capture'),
                         bins=str(root / 'new binaries'))
            command = activation._guard_argv(root, root / 'old capture', 'historical', ['--primitives'], paths)
            self.assertEqual(command, [sys.executable, '-I', '-S', '-B',
                             str(root / 'tools/nu8_local_sapling_provider.py'), 'historical',
                             str(root / 'new binaries/historical-canopy-reference'),
                             str(root / 'new capture/guard-provider.jsonl'), '--refuse', '--primitives'])
            with self.assertRaisesRegex(ValueError, 'launch path'):
                activation._guard_argv(root, root, 'shielded', [], paths | {'bins': '../foreign'})
