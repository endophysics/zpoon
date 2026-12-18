#!/usr/bin/env python3
"""Qualification provider: overflow one pool, relay all other jobs unchanged."""
import json
import os
from pathlib import Path
import shutil
import signal
import sys
import tempfile


def main():
    first = sys.stdin.buffer.readline()
    pool = json.loads(first)["pool"]
    if pool == "sapling":
        stream = os.environ["ZPOON_V7_OVERFLOW"]
        marker = Path(os.environ["ZPOON_V7_MARKER"])
        if stream == "timeout":
            marker.write_text("pending")
            signal.pause()
            return
        limits = {"stdout": (1, 67108864), "stderr": (2, 1048576)}
        fd, limit = limits[stream]
        block = b"x" * 65536
        # The extra 4 MiB is finite and exceeds the pipe buffer. A supervisor
        # that checks only after capture lets us reach the second marker.
        for n in range(limit // len(block) + 64):
            if n * len(block) == limit:
                marker.write_text("threshold")
            view = memoryview(block)
            while view:
                view = view[os.write(fd, view):]
        marker.write_text("drained past limit")
        return

    with tempfile.TemporaryFile() as request:
        request.write(first)
        shutil.copyfileobj(sys.stdin.buffer, request)
        request.seek(0)
        os.dup2(request.fileno(), 0)
        native = os.environ["ZPOON_V7_NATIVE"]
        os.execv(native, [native])


if __name__ == "__main__":
    main()
