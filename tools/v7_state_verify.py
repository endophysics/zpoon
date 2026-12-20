"""One bounded shielded-native exchange; emit nothing on operational failure."""
import resource
import shutil
import subprocess
import sys
import tempfile


LIMIT = 64 * 1024 * 1024


def main(path):
    # File-backed descriptors bound both output channels even if a provider
    # emits a partial line or stalls. No result is published before clean exit.
    with tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as error:
        resource.setrlimit(resource.RLIMIT_FSIZE, (LIMIT + 1, LIMIT + 1))
        try:
            child = subprocess.run([path], stdin=sys.stdin.buffer, stdout=output, stderr=error, timeout=60)
        except (OSError, subprocess.TimeoutExpired):
            return 1
        if child.returncode or error.tell() or output.tell() > LIMIT:
            return 1
        output.seek(0)
        shutil.copyfileobj(output, sys.stdout.buffer)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
