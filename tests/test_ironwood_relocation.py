"""Relocated controls must still use the selected actor bytes and launch roles."""

from pathlib import Path
import shlex
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import ironwood_comparison_controls as modes
import ironwood_replay_controls as replay


class HistoricalRelocation(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.bins = self.root / 'moved binaries'
        self.bins.mkdir()
        self.old = self.root / 'absent producer'
        self.actors = {}
        names = modes.MAIN_WORKERS | modes.BINARIES
        for role in (*modes.ROLES, 'branch'):
            path = self.bins / names[role]
            path.write_bytes(role.encode())
            self.actors[role] = dict(path=str(self.old / path.name), sha256=modes.digest(path))

    def test_driver_is_bound_by_roles_not_checkout_path(self):
        argv = ['python3', '-I', '-S', '-B', 'tools/ironwood_local_controls.py']
        for role, actor in self.actors.items():
            argv += ['--' + role, actor['path']]
        for role in ('inputs', 'prefix-index', 'fork', 'signature-controls', 'output'):
            argv += ['--' + role, str(self.old / role)]
        command = self.root / 'worker.argv'
        command.write_text(shlex.join(argv))
        self.assertEqual(modes.producer_args(command, self.actors, self.old / 'output'), modes.digest(command))
        for changed in (argv + ['--history', self.actors['history']['path']],
                        [self.actors['blake']['path'] if x == self.actors['sha']['path'] else x for x in argv]):
            command.write_text(shlex.join(changed))
            with self.assertRaises(ValueError):
                modes.producer_args(command, self.actors, self.old / 'output')

    def test_comparison_moves_all_inputs_and_rejects_replacement(self):
        run = self.root / 'prior' / 'run'
        for lane in ('history', 'native'):
            (run / lane).mkdir(parents=True)
        original = {k: self.actors[k] for k in modes.ROLES}
        history = [original[k]['path'] for k in ('history', 'sha', 'blake')]
        history += ['--local-sapling', '--local-ironwood', *modes.FLAGS,
                    str(self.old / 'initialize.jsonl'), '--note-tree', str(self.old / 'residual-native')]
        native = [original['native']['path'], '--primitives', '--profile', str(self.old / modes.PROFILE),
                  '--prefix-index', str(self.old / 'prefix.index.jsonl'), '--without-sapling-batch',
                  '--fail-covered-action-proof']
        (run / 'history/argv.json').write_text(modes.wire(history))
        (run / 'native/argv.json').write_text(modes.wire(native))
        roots = dict(run=str(run), bins=str(self.bins), source=str(self.root), output=str(self.root / 'new'))
        selected, commands = modes._commands(run, original, roots)
        self.assertEqual(commands['native'], [str(self.bins / 'historical-canopy-reference'), '--primitives',
                         '--profile', str(self.root / modes.PROFILE), '--prefix-index', str(run / 'prefix.index.jsonl')])
        self.assertEqual(commands['compare'], [str(self.bins / name) for name in
                         ('redjubjub_history', 'sha256-batch', 'blake2b256-batch')] +
                         ['--compare-ironwood', *modes.FLAGS, str(run / 'initialize.jsonl'), '--note-tree',
                          str(self.root / 'new/residual-native')])
        self.assertNotIn('--compare-ironwood', commands['default'])
        modes._check_executables(selected)
        (self.bins / 'sha256-batch').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError, 'actual host actor: sha'):
            modes._check_executables(selected)

    def test_replay_rejects_a_swapped_provider_after_relocation(self):
        moved = {k: self.actors[k] | {'path': str(self.bins / Path(self.actors[k]['path']).name)}
                 for k in replay.ROLES}
        replay._selected_actors(moved, self.actors)
        moved['sha']['sha256'] = moved['blake']['sha256']
        with self.assertRaisesRegex(ValueError, 'local-action actor: sha'):
            replay._selected_actors(moved, self.actors)
