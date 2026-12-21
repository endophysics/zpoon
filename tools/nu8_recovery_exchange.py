"""One bounded native frame. Preserve failure class; never invent invalidity."""
import json
import resource
import subprocess
import sys
import tempfile

LIMIT = 64 * 1024 * 1024


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError('duplicate provider field')
    return obj


def exchange(path, timeout=60):
    with tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as error:
        resource.setrlimit(resource.RLIMIT_FSIZE, (LIMIT + 1, LIMIT + 1))
        try:
            child = subprocess.run([path], stdin=sys.stdin.buffer, stdout=output, stderr=error,
                                   timeout=timeout)
        except OSError:
            return 11
        except subprocess.TimeoutExpired:
            return 12
        if output.tell() > LIMIT or error.tell() > LIMIT:
            return 14
        if child.returncode or error.tell():
            return 13
        output.seek(0)
        data = output.read()
        if data.count(b'\n') != 1 or not data.endswith(b'\n'):
            return 16
        try:
            json.loads(data.decode('utf-8'), object_pairs_hook=unique)
        except (ValueError, RecursionError):
            return 16
        sys.stdout.buffer.write(data)
    return 0


if __name__ == '__main__':
    sys.exit(exchange(sys.argv[1]))
