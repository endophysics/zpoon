"""One bounded native frame. Preserve failure class; never invent invalidity."""
from pathlib import Path
import resource
import runpy
import sys
import tempfile
import time

# The recovery entrypoint runs from a selected tools directory, including
# under Python isolated mode where sibling imports are not on sys.path.
supervisor = runpy.run_path(str(Path(__file__).with_name('nu8_transport_exchange.py')))
LIMIT = 64 * 1024 * 1024


def exchange(path, timeout=60):
    peer = supervisor['Peer']()
    with tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as error:
        resource.setrlimit(resource.RLIMIT_FSIZE, (LIMIT + 1, LIMIT + 1))
        try:
            child = supervisor['spawn']([path], stdin=sys.stdin.buffer, stdout=output, stderr=error)
        except OSError:
            return 11
        code = 0
        try:
            supervisor['wait_exited'](child, time.monotonic() + timeout, peer.cancelled)
        except TimeoutError:
            code = 12
        except supervisor['Cancelled']:
            code = supervisor['CANCELLED']
        except OSError:
            code = 13
        finally:
            if not supervisor['retire'](child):
                code = supervisor['RETIREMENT_FAILED']
        if code:
            return code
        if output.tell() > LIMIT or error.tell() > LIMIT:
            return 14
        if child.returncode or error.tell():
            return 13
        output.seek(0)
        data = output.read()
        if not supervisor['json_line'](data):
            return 16
        sys.stdout.buffer.write(data)
    return 0


if __name__ == '__main__':
    sys.exit(exchange(sys.argv[1]))
