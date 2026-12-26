"""Actor role/slot consistency using a capture from a nonexistent checkout."""
from pathlib import Path, PurePosixPath
import shlex
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from lifecycle_actors import ActorError, check_actors


class LifecycleActors(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.route = Path(temp.name) / 'unpacked'
        (self.route / 'observed').mkdir(parents=True)
        self.capture = PurePosixPath('/capture from another host/project')
        self.slots = {
            'branch': 'some/build/bin/historical_branch_probe',
            'sha': 'hashes/release/sha256-batch',
            'blake': 'hashes/release/blake2b256-batch',
            'native': 'rust/release/historical-canopy-reference',
            'sdk': 'rust/release/examples/shielded_witness',
        }
        self.args = self.slots | dict(wrapper='support files/wrapper', inputs='capture/inputs',
                                      output='capture/observed')
        self.command = ['python3', '-B', 'tools/lifecycle_history.py', 'run']
        for role, value in self.args.items():
            self.command.extend(('--' + role, value))
        self.log('run-command.log', shlex.join(self.command))
        for job, command in {
            'branch': 'lake build historical_branch_probe',
            'hash': 'cargo +stable build --locked --release --target-dir hashes -p zebra-oracle '
                    '--bin blake2b256-batch --bin sha256-batch',
            'native': 'cargo +stable build --locked --release --manifest-path crates/offline-native/Cargo.toml '
                      '--target-dir rust --bin historical-canopy-reference',
            'sdk': 'cargo +stable build --locked --release --manifest-path crates/offline-native/Cargo.toml '
                   '--target-dir rust --example shielded_witness',
        }.items():
            self.log(f'{job}-build-command.log', command)
        absolute = {role: str(self.capture / value) for role, value in self.args.items()}
        executables = {
            role: dict(path=PurePosixPath(value).name, bytes=i * 37, sha256=f'{i:064x}')
            for i, (role, value) in enumerate(self.slots.items(), 1)
        }
        self.launch = dict(
            architecture='arm64', executables=executables,
            commands={
                'branch': [absolute[k] for k in ('branch', 'sha', 'blake', 'wrapper')]
                          + [absolute['inputs'] + '/initialize.jsonl', 'native'],
                'native': [absolute['native'], '--primitives', '--profile', absolute['inputs'] + '/profile.json',
                           '--prefix-index', absolute['inputs'] + '/prefix.index.jsonl'],
                'sdk': [absolute['sdk']],
            },
            tapCommand=shlex.join(['/opt/interpreter/bin/python3.15', '-B',
                                   str(self.capture / 'tools/lifecycle_history.py'), '_native-tap',
                                   absolute['native'], absolute['output']]),
        )
        self.architectures = [f'{value}: Mach-O 64-bit executable arm64' for value in self.slots.values()]
        self.hashes = [f'{executables[role]["sha256"]}  {value}' for role, value in self.slots.items()]
        self.identities()

    def log(self, name, text):
        (self.route / name).write_text(text + '\n', encoding='utf-8')

    def identities(self):
        self.log('identities.log', '\n'.join(self.architectures + self.hashes))

    def test_detached_and_relocated_capture(self):
        check_actors(self.launch)
        check_actors(self.launch, self.route)
        relocated = self.route.with_name('directory with spaces')
        shutil.move(self.route, relocated)
        check_actors(self.launch, relocated)

    def test_executable_descriptor_swap(self):
        executables = self.launch['executables']
        executables['branch'], executables['sdk'] = executables['sdk'], executables['branch']
        with self.assertRaises(ActorError):
            check_actors(self.launch)

    def test_hash_swap_preserves_command_slots_but_not_role_identities(self):
        branch = self.launch['executables']['branch']
        sdk = self.launch['executables']['sdk']
        branch['sha256'], sdk['sha256'] = sdk['sha256'], branch['sha256']
        check_actors(self.launch)
        with self.assertRaises(ActorError):
            check_actors(self.launch, self.route)

    def test_child_slots_cannot_swap(self):
        branch = self.launch['commands']['branch']
        branch[1], branch[2] = branch[2], branch[1]
        with self.assertRaises(ActorError):
            check_actors(self.launch)

    def test_child_slot_matches_full_run_path(self):
        self.launch['commands']['branch'][1] = str(self.capture / 'different' / 'sha256-batch')
        check_actors(self.launch)
        with self.assertRaises(ActorError):
            check_actors(self.launch, self.route)

    def test_native_tap_must_select_same_child_as_native_command(self):
        command = shlex.split(self.launch['tapCommand'])
        command[4] = str(self.capture / 'other' / 'historical-canopy-reference')
        self.launch['tapCommand'] = shlex.join(command)
        with self.assertRaises(ActorError):
            check_actors(self.launch)

    def test_branch_wrapper_must_match_invocation(self):
        self.launch['commands']['branch'][3] = str(self.capture / 'other' / 'wrapper')
        with self.assertRaises(ActorError):
            check_actors(self.launch, self.route)

    def test_tap_output_must_match_invocation(self):
        command = shlex.split(self.launch['tapCommand'])
        command[5] = str(self.capture / 'not-observed')
        self.launch['tapCommand'] = shlex.join(command)
        with self.assertRaises(ActorError):
            check_actors(self.launch, self.route)

    def test_missing_and_conflicting_identity_records(self):
        for records in (self.hashes[1:], self.hashes + [f'{0:064x}  {self.slots["branch"]}']):
            with self.subTest(records=len(records)):
                self.log('identities.log', '\n'.join(self.architectures + records))
                with self.assertRaises(ActorError):
                    check_actors(self.launch, self.route)

    def test_digest_for_another_path_does_not_replace_missing_role(self):
        sha = self.launch['executables']['sha']['sha256']
        self.hashes[1] = f'{sha}  wrong/release/sha256-batch'
        self.identities()
        with self.assertRaises(ActorError):
            check_actors(self.launch, self.route)

    def test_recorded_build_directory_must_match_command(self):
        self.log('sdk-build-command.log', 'cargo +stable build --locked --release '
                                         '--manifest-path crates/offline-native/Cargo.toml '
                                         '--target-dir somewhere-else --example shielded_witness')
        with self.assertRaises(ActorError):
            check_actors(self.launch, self.route)

    def test_missing_build_record(self):
        (self.route / 'hash-build-command.log').unlink()
        with self.assertRaises(ActorError):
            check_actors(self.launch, self.route)


if __name__ == '__main__':
    unittest.main()
