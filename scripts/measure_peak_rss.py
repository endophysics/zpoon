#!/usr/bin/env python3
"""Measure one native worker with wait4; the supervising Rust process owns the deadline."""
from __future__ import annotations

import json
import os
import sys
import time


def main() -> int:
    if len(sys.argv) != 4:
        raise SystemExit("usage: measure_peak_rss.py WORKER REQUEST RESPONSE")
    if sys.platform not in ("linux", "darwin"):
        raise SystemExit("peak RSS measurement requires Linux or Darwin wait4")
    started = time.monotonic()
    # Keep the supervisor's process group, so a deadline kills the profiler and worker.
    # Reserve stdout for the measurement; worker diagnostics remain captured on stderr.
    pid = os.posix_spawn(
        sys.argv[1], sys.argv[1:], os.environ,
        file_actions=[(os.POSIX_SPAWN_DUP2, sys.stderr.fileno(), sys.stdout.fileno())],
    )
    _, status, usage = os.wait4(pid, 0)
    exit_code = os.waitstatus_to_exitcode(status)
    raw_rss = int(usage.ru_maxrss)
    peak_rss_bytes = raw_rss if sys.platform == "darwin" else raw_rss * 1024
    print(json.dumps({
        "method": "os.wait4.ru_maxrss",
        "platform": sys.platform,
        "worker": sys.argv[1],
        "worker_exit_code": exit_code,
        "peak_rss_bytes": peak_rss_bytes,
        "raw_max_rss": raw_rss,
        "raw_unit": "bytes" if sys.platform == "darwin" else "KiB",
        "elapsed_ms": (time.monotonic() - started) * 1000,
    }))
    return 0 if exit_code == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
