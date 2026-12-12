"""File and process boundary for the legacy SDK schedule. Replay never launches."""
import json
from pathlib import Path
import subprocess

from historical_capture import require
from historical_v5_bytes import _load_json, _strict_equal
from observations import identity


def line(value):
    return (json.dumps(value, separators=(',', ':'), sort_keys=True, allow_nan=False) + '\n').encode()


class Launches:
    def __init__(self, root: Path, out: Path, *, capture: bool):
        self.root, self.out, self.capture = root, out, capture
        self.paths = set()

    def file(self, name):
        path = self.out / name
        self.paths.add(path)
        return path

    def supply(self, name, data):
        path = self.file(name)
        if self.capture:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        else:
            require(path.read_bytes() == data, f'{name}: different legacy input bytes')
        return path

    def launch(self, role, command, *, stdin=None, executable=None):
        log = self.file(role + '.command.json')
        stdout = self.file(role + '.stdout')
        stderr = self.file(role + '.stderr')
        invocation = dict(schema=1, role=role, command=command, cwd=str(self.root),
                          stdin=identity(stdin) if stdin else None, executable=executable)
        if self.capture:
            process = subprocess.run(command, cwd=self.root, capture_output=True, timeout=180,
                                     input=stdin.read_bytes() if stdin else None,
                                     stdin=None if stdin else subprocess.DEVNULL)
            stdout.write_bytes(process.stdout)
            stderr.write_bytes(process.stderr)
            log.write_bytes(line(dict(invocation, exitCode=process.returncode,
                                      stdout=identity(stdout), stderr=identity(stderr))))
            require(process.returncode == 0, f'{role} failed ({process.returncode}); see {stderr}')
            return process.stdout
        label = role + ' launch'
        require(log.is_file(), label + ': missing command record')
        _strict_equal(_load_json(log, label), dict(invocation, exitCode=0, stdout=identity(stdout),
                                                  stderr=identity(stderr)), label)
        return stdout.read_bytes()

    def inventory(self):
        expected = {p for p in self.paths if p.name.endswith('.command.json')}
        require(set(self.out.rglob('*.command.json')) == expected, 'legacy launch inventory differs')
        return [identity(p) for p in sorted(self.paths)]
