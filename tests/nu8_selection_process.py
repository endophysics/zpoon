"""Bounded ownership of the launcher and its separately sessioned test peers."""
import os
from pathlib import Path
import secrets
import signal
import subprocess
import sys
import time


def _members(groups):
    # The leader need not exist. Look up group members, not just the old PID.
    rows = subprocess.check_output(['ps', '-ax', '-o', 'pid=,pgid=,stat='], text=True)
    for row in rows.splitlines():
        pid, group, state = row.split()
        if int(group) in groups and not state.startswith('Z'):
            yield int(pid), int(group)


def executing(pid):
    """Orphans may be zombies owned by init, not executing or waitable here."""
    if sys.platform == 'linux':
        try:
            return Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].split()[0] != 'Z'
        except FileNotFoundError:
            return False
    result = subprocess.run(['ps', '-p', str(pid), '-o', 'stat='], stdout=subprocess.PIPE)
    if result.returncode == 1 and not result.stdout:
        return False
    result.check_returncode()
    return not result.stdout.strip().startswith(b'Z')


def _tagged(pid, tag):
    if sys.platform == 'linux':
        try:
            return tag in Path(f'/proc/{pid}/environ').read_bytes().split(b'\0')
        except (FileNotFoundError, ProcessLookupError):
            return False
    # Darwin ps exposes the initial environment. Only inspect candidates from
    # the fixture's private session records, never log the environment.
    result = subprocess.run(['ps', '-Eww', '-p', str(pid), '-o', 'command='], stdout=subprocess.PIPE)
    if result.returncode == 1 and not result.stdout:
        return False
    result.check_returncode()
    return tag in result.stdout.split()


def _reaped(group):
    # A Linux subreaper can adopt a leader that was already a zombie when
    # another live member authenticated the group. Drain only this group.
    while True:
        try:
            if not os.waitpid(-group, os.WNOHANG)[0]:
                return False
        except ChildProcessError:
            return True


def _exists(group):
    try:
        os.killpg(group, 0)
        return True
    except ProcessLookupError:
        return False


class FixtureProcess(subprocess.Popen):
    def __init__(self, command, *, env, peer_files=(), **kwargs):
        token = secrets.token_hex(24)
        self._tag = b'ZPOON_FIXTURE_SESSION=' + token.encode()
        self._peer_files = peer_files
        self._retired = False
        super().__init__(command, start_new_session=True, env=dict(env, ZPOON_FIXTURE_SESSION=token), **kwargs)

    def _retire_groups(self):
        groups = {self.pid}
        for path in self._peer_files:
            try:
                rows = path.read_text().splitlines()
            except FileNotFoundError:
                continue
            groups.update(int(row) for row in rows)
        groups = {g for g in groups if g > 1 and _exists(g)}
        if not groups:
            return
        # A PID file nominates a group; only a live member bearing this
        # launch's nonce can authorize a signal. A reused PID is not a lease.
        owned = {pid: group for pid, group in _members(groups) if _tagged(pid, self._tag)}
        active = set(owned.values())
        for group in active:
            try:
                os.killpg(group, signal.SIGKILL)
            except ProcessLookupError:
                pass
        deadline = time.monotonic() + 3
        while any(executing(pid) for pid in owned) or not all(_reaped(g) for g in active):
            if time.monotonic() >= deadline:
                raise RuntimeError(f'fixture groups did not retire: {sorted(active)}')
            time.sleep(0.005)

    def retire(self):
        if self._retired:
            return
        try:
            if self.poll() is None:
                # Give the real supervisor its normal cooperative shutdown first.
                try:
                    os.killpg(self.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    self.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    self.kill()
                    self.wait(timeout=3)
        finally:
            try:
                self._retire_groups()
            finally:
                for name in ('stdin', 'stdout', 'stderr'):
                    stream = getattr(self, name)
                    if stream is not None:
                        stream.close()
                        setattr(self, name, None)
        self._retired = True
