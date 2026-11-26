"""Run one Linux replay stage with bounded output and owned-child supervision."""
from __future__ import annotations

import argparse
import ctypes
import json
import os
from pathlib import Path
import selectors
import signal
import stat
import subprocess
import sys
import time

GIB = 1024**3
TAIL_BYTES = 64 * 1024
DEFAULT_SIZE_SAMPLE_INTERVAL = 60.0
RESOURCE_SAMPLE_INTERVAL = 1.0
# validation-runner's CLEANUP_ALLOWANCE is one second. Keep the production
# supervisor grace independently larger than that inner lifecycle bound.
RUST_CLEANUP_ALLOWANCE_SECONDS = 1.0
DEFAULT_GRACE_SECONDS = 30.0
PIPE_DRAIN_SECONDS = 1.0
FORCE_TICK_SECONDS = 0.05
PR_SET_CHILD_SUBREAPER = 36
PR_GET_CHILD_SUBREAPER = 37


class OperationalStop(RuntimeError):
    """A supervisor condition, never a replay or consensus result."""


def is_within(path: Path, root: Path) -> bool:
    try:
        path.resolve(strict=False).relative_to(root.resolve(strict=False))
        return True
    except ValueError:
        return False


def allocation_summary(output: Path, corpus: Path, work_root: Path) -> tuple[int, dict[str, int]]:
    """Attribute at subtree boundaries without retaining every singleton inode."""
    category_paths = {
        "corpus": [corpus],
        "retainedInputs": [work_root / "inputs"],
        "oracleDatabase": [work_root / "oracle-state"],
        "snapshotScratch": [work_root / "snapshots"],
        "protocolEvidence": [
            work_root / "logs",
            work_root / "frames",
            work_root / "diagnostics",
            work_root / "events.jsonl",
            work_root / "processes",
        ],
    }
    boundaries = {path: name for name, paths in category_paths.items() for path in paths}
    categories = {name: 0 for name in category_paths}
    seen_directories: set[tuple[int, int]] = set()
    seen_hardlinks: set[tuple[int, int]] = set()

    def count(path: Path, info: os.stat_result, label: str | None) -> int:
        label = boundaries.get(path, label)
        key = (info.st_dev, info.st_ino)
        if stat.S_ISDIR(info.st_mode):
            if key in seen_directories:
                return 0
            seen_directories.add(key)
        elif info.st_nlink > 1:
            if key in seen_hardlinks:
                return 0
            seen_hardlinks.add(key)
        blocks = info.st_blocks
        if label is not None:
            categories[label] += 512 * blocks
        if not stat.S_ISDIR(info.st_mode):
            return blocks
        try:
            with os.scandir(path) as entries:
                for entry in entries:
                    try:
                        blocks += count(Path(entry.path), entry.stat(follow_symlinks=False), label)
                    except FileNotFoundError:
                        # Atomic captures and snapshot scratch may disappear during a sample.
                        continue
        except FileNotFoundError:
            pass
        return blocks

    total = 0
    for root in job_roots(output, corpus, work_root):
        try:
            total += count(root, root.lstat(), boundaries.get(root))
        except FileNotFoundError:
            continue
    return 512 * total, categories


def job_roots(output: Path, corpus: Path, work_root: Path) -> list[Path]:
    roots: list[Path] = []
    for path in (output, corpus, work_root):
        if any(is_within(path, existing) for existing in roots):
            continue
        roots = [existing for existing in roots if not is_within(existing, path)]
        roots.append(path)
    return roots


def recent_json_rows(path: Path, maximum: int = 256 * 1024) -> list[dict]:
    try:
        with path.open("rb") as stream:
            size = os.fstat(stream.fileno()).st_size
            offset = max(0, size - maximum)
            stream.seek(offset)
            content = stream.read(maximum)
    except FileNotFoundError:
        return []
    lines = content.splitlines()
    if offset:
        lines = lines[1:]
    rows = []
    for line in lines:
        try:
            row = json.loads(line)
        except (UnicodeDecodeError, ValueError):
            continue
        if isinstance(row, dict):
            rows.append(row)
    return rows


def latest_progress(phase: str, corpus: Path, work_root: Path,
                    previous: tuple[int, float] | None) -> tuple[dict, tuple[int, float] | None]:
    if phase == "capture":
        rows = recent_json_rows(corpus / "prefix.index.jsonl")
        heights = [row["height"] for row in rows if isinstance(row.get("height"), int)]
        if not heights:
            return {}, previous
        height = heights[-1]
        now = time.monotonic()
        result: dict[str, object] = {"height": height}
        if previous is not None and height >= previous[0] and now > previous[1]:
            result["throughputBlocksPerSecond"] = round((height - previous[0]) / (now - previous[1]), 3)
        return result, (height, now)

    rows = recent_json_rows(work_root / "events.jsonl")
    current = None
    checkpoints = []
    stage = None
    for row in rows:
        kind = row.get("kind")
        height = row.get("height")
        if kind == "io_progress" and isinstance(height, int):
            current = row
        if kind in ("stage_start", "stage_complete") and isinstance(row.get("stage"), str):
            stage = {"kind": kind, "stage": row["stage"]}
            if isinstance(height, int):
                stage["height"] = height
                if row["stage"] in ("bootstrap", "parent-snapshot"):
                    checkpoints.append({"kind": f"{kind}:{row['stage']}", "height": height})
        if isinstance(kind, str) and ("checkpoint" in kind or "bootstrap" in kind) and isinstance(height, int):
            checkpoints.append({"kind": kind, "height": height})
        for field in ("checkpointHeight", "bootstrapHeight"):
            if isinstance(row.get(field), int):
                checkpoints.append({"kind": field, "height": row[field]})
    if current is None:
        result = {}
    else:
        result = {"height": current["height"]}
        elapsed = current.get("elapsedMillis")
        if isinstance(elapsed, int) and elapsed > 0:
            result["throughputBlocksPerSecond"] = round(current["height"] / (elapsed / 1000), 3)
        result["ioProgress"] = {
            key: current[key] for key in ("elapsedMillis", "stdinBytes", "stdoutBytes", "stderrBytes")
            if key in current
        }
    if checkpoints:
        ceiling = current["height"] if current is not None else None
        eligible = [row for row in checkpoints if ceiling is None or row["height"] <= ceiling]
        result["nearestCheckpointOrBootstrap"] = max(eligible or checkpoints, key=lambda row: row["height"])
    if stage is not None:
        result["stage"] = stage
    return result, previous


def proc_details(pid: int) -> tuple[int, int] | None:
    try:
        content = Path(f"/proc/{pid}/stat").read_text()
        fields = content[content.rfind(")") + 2:].split()
        return int(fields[1]), int(fields[19])
    except (FileNotFoundError, PermissionError, ProcessLookupError, IndexError, ValueError):
        return None


def proc_start_time(pid: int) -> int | None:
    details = proc_details(pid)
    return None if details is None else details[1]


def proc_identity(pid: int) -> tuple[int, int] | None:
    start = proc_start_time(pid)
    return None if start is None else (pid, start)


def direct_children() -> list[tuple[int, int]]:
    pid = os.getpid()
    children = Path(f"/proc/{pid}/task/{pid}/children")
    try:
        pids = [int(value) for value in children.read_text().split()]
    except (OSError, ValueError) as error:
        raise OperationalStop(
            f"cannot read owned-child enumeration {children}: {error}; "
            "use a Linux host with the readable procfs task children interface"
        ) from error
    return [identity for child in pids if (identity := proc_identity(child)) is not None]


def descendant_processes() -> list[tuple[int, int]]:
    """Sample the current direct-child ancestry tree for RSS only."""
    roots = direct_children()
    descendants = {identity[0]: identity for identity in roots}
    children: dict[int, list[tuple[int, int]]] = {}
    try:
        entries = os.scandir("/proc")
    except OSError:
        return roots
    with entries:
        for entry in entries:
            if not entry.name.isdigit():
                continue
            pid = int(entry.name)
            details = proc_details(pid)
            if details is not None:
                parent, start = details
                children.setdefault(parent, []).append((pid, start))
    pending = list(descendants)
    while pending:
        for pid, start in children.get(pending.pop(), []):
            if pid not in descendants:
                descendants[pid] = (pid, start)
                pending.append(pid)
    return list(descendants.values())


def process_rss(identity: tuple[int, int]) -> int:
    pid, start = identity
    if proc_start_time(pid) != start:
        return 0
    try:
        for line in Path(f"/proc/{pid}/status").read_text().splitlines():
            if line.startswith("VmRSS:"):
                return int(line.split()[1]) * 1024
    except (FileNotFoundError, PermissionError, ProcessLookupError, ValueError):
        pass
    return 0


def signal_identity(identity: tuple[int, int], sig: signal.Signals) -> None:
    pid, start = identity
    if proc_start_time(pid) != start:
        return
    descriptor = None
    try:
        descriptor = os.pidfd_open(pid)
        # Opening a pidfd closes the PID reuse race; verify the proc identity
        # again before delivering a signal through that immutable handle.
        if proc_start_time(pid) != start:
            return
        signal.pidfd_send_signal(descriptor, sig)
    except (OSError, ProcessLookupError):
        pass
    finally:
        if descriptor is not None:
            os.close(descriptor)


def signal_direct_children(sig: signal.Signals) -> None:
    for identity in direct_children():
        signal_identity(identity, sig)


def establish_linux_subreaper() -> None:
    if sys.platform != "linux":
        raise OperationalStop("Linux PR_SET_CHILD_SUBREAPER is required")
    if (not Path("/proc/self/stat").is_file() or not hasattr(os, "pidfd_open")
            or not hasattr(signal, "pidfd_send_signal")):
        raise OperationalStop("readable procfs and Linux pidfds are required for owned-child supervision")
    try:
        os.waitid(os.P_ALL, 0, os.WEXITED | os.WNOHANG | os.WNOWAIT)
    except ChildProcessError:
        pass
    else:
        raise OperationalStop("refusing to supervise alongside an existing child")
    libc = ctypes.CDLL(None, use_errno=True)
    prctl = libc.prctl
    prctl.restype = ctypes.c_int
    prctl.argtypes = [ctypes.c_int, ctypes.c_ulong, ctypes.c_ulong, ctypes.c_ulong, ctypes.c_ulong]
    if prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
        raise OperationalStop(f"PR_SET_CHILD_SUBREAPER failed: errno {ctypes.get_errno()}")
    enabled = ctypes.c_int()
    pointer = ctypes.cast(ctypes.byref(enabled), ctypes.c_void_p).value
    if prctl(PR_GET_CHILD_SUBREAPER, pointer, 0, 0, 0) != 0 or enabled.value != 1:
        raise OperationalStop("PR_SET_CHILD_SUBREAPER could not be verified")
    direct_children()


def reap_adopted_children() -> bool:
    """Reap all adopted children; true only after the kernel reports ECHILD."""
    while True:
        try:
            pid, _ = os.waitpid(-1, os.WNOHANG)
        except ChildProcessError:
            return True
        if pid == 0:
            return False


def append_tail(tail: bytearray, chunk: bytes) -> None:
    tail.extend(chunk)
    del tail[:max(0, len(tail) - TAIL_BYTES)]


def drain_pipes(selector: selectors.BaseSelector, written: dict[str, int],
                tails: dict[str, bytearray], timeout: float) -> None:
    for key, _ in selector.select(timeout=max(0.0, timeout)):
        for _ in range(16):
            try:
                chunk = os.read(key.fd, TAIL_BYTES)
            except BlockingIOError:
                break
            if not chunk:
                selector.unregister(key.fileobj)
                key.fileobj.close()
                break
            written[key.data] += len(chunk)
            append_tail(tails[key.data], chunk)


def close_pipes(selector: selectors.BaseSelector) -> None:
    try:
        keys = list(selector.get_map().values())
    except (AttributeError, ValueError):
        return
    for key in keys:
        selector.unregister(key.fileobj)
        key.fileobj.close()


def normalised_status(status: int | None) -> int:
    if status is None:
        return 1
    return status if status >= 0 else 128 - status


def write_supervisor_record(path: Path) -> None:
    identity = proc_identity(os.getpid())
    if identity is None:
        raise OperationalStop("cannot identify the stage supervisor")
    with path.open("x") as file:
        json.dump({"pid": identity[0], "startTimeTicks": identity[1]}, file, separators=(",", ":"))
        file.write("\n")
        file.flush()
        os.fsync(file.fileno())


def run(output: Path, phase: str, disk_limit: int, reserve: int, deadline: float,
        command: list[str], work_root: Path, corpus: Path, sample_interval: float,
        memory_limit: int | None, grace: float) -> int:
    output = output.resolve()
    corpus = corpus.resolve()
    work_root = work_root.resolve()
    measurements = output / "measurements"
    measurements.mkdir(parents=True, exist_ok=True)
    growth_path = measurements / f"{phase}-growth.jsonl"
    tails = {"stdout": bytearray(), "stderr": bytearray()}
    written = {"stdout": 0, "stderr": 0}
    started = time.monotonic()
    root_started = None
    process = None
    root_identity = None
    root_status = None
    stop = None
    stop_detail = None
    cancellation_signal = None
    preexisting_signals = {}
    progress_previous = None
    progress_row: dict = {}
    peak_allocated = 0
    allocated_now = 0
    category_now = {name: 0 for name in ("corpus", "retainedInputs", "oracleDatabase",
                                          "snapshotScratch", "protocolEvidence")}
    available_now = 0
    rss_now = 0
    rss_max = 0
    process_count = 0
    kernel_echild = False
    spawned = False
    cleanup_started = None
    force_at = None
    pipe_drain_until = None
    pipes_closed = True
    next_size = started
    next_resource = started

    def record(row: dict) -> None:
        journal.write(json.dumps(row, separators=(",", ":"), sort_keys=True) + "\n")
        journal.flush()

    def sample_sizes() -> str | None:
        nonlocal allocated_now, category_now, peak_allocated, available_now, next_size
        allocated_now, category_now = allocation_summary(output, corpus, work_root)
        peak_allocated = max(peak_allocated, allocated_now)
        filesystem = os.statvfs(output)
        available_now = filesystem.f_bavail * filesystem.f_frsize
        next_size = time.monotonic() + sample_interval
        if allocated_now >= disk_limit:
            return "run-disk-budget"
        if available_now < reserve:
            return "filesystem-reserve"
        return None

    def sample_resources() -> str | None:
        nonlocal progress_previous, progress_row, rss_now, rss_max, process_count, next_resource, available_now
        progress_row, progress_previous = latest_progress(phase, corpus, work_root, progress_previous)
        identities = descendant_processes()
        if root_identity is not None and root_status is None and root_identity not in identities:
            identities.append(root_identity)
        process_count = len(identities)
        rss_now = sum(process_rss(identity) for identity in identities)
        rss_max = max(rss_max, rss_now)
        filesystem = os.statvfs(output)
        available_now = filesystem.f_bavail * filesystem.f_frsize
        row = {
            "phase": phase,
            "elapsedSeconds": round(time.monotonic() - started, 3),
            "unixSeconds": round(time.time(), 3),
            "allocatedBytes": allocated_now,
            "allocatedBytesByCategory": category_now,
            "filesystemAvailableBytes": available_now,
            "sampledRssBytes": rss_now,
            "sampledProcessCount": process_count,
            **progress_row,
        }
        record(row)
        next_resource = time.monotonic() + min(RESOURCE_SAMPLE_INTERVAL, sample_interval)
        if memory_limit is not None and rss_now >= memory_limit:
            return "memory-limit"
        if available_now < reserve:
            return "filesystem-reserve"
        return None

    def begin_cleanup(reason: str, detail: str | None = None) -> None:
        nonlocal stop, stop_detail, cleanup_started, force_at
        if stop is None:
            stop = reason
            stop_detail = detail
        if cleanup_started is not None:
            return
        cleanup_started = time.monotonic()
        force_at = cleanup_started + grace
        signal_direct_children(signal.SIGTERM)

    def force_cleanup_until_echild() -> None:
        nonlocal root_status, kernel_echild
        if process is None:
            return
        while True:
            status = process.poll()
            if status is not None:
                root_status = status
                kernel_echild = reap_adopted_children()
                if kernel_echild:
                    return
            signum = signal.SIGKILL if force_at is not None and time.monotonic() >= force_at else signal.SIGTERM
            signal_direct_children(signum)
            time.sleep(FORCE_TICK_SECONDS)

    def final_metrics() -> dict:
        wall = None if root_started is None else round(time.monotonic() - root_started, 3)
        return {
            "phase": phase,
            "exitCode": root_status,
            "stop": stop,
            "stopDetail": stop_detail,
            "spawned": spawned,
            "wallSeconds": wall,
            "stageDeadlineSeconds": deadline,
            "graceSeconds": grace,
            "rustCleanupAllowanceSeconds": RUST_CLEANUP_ALLOWANCE_SECONDS,
            "peakSampledAllocatedBytes": peak_allocated,
            "allocatedBytes": allocated_now,
            "allocatedBytesByCategory": category_now,
            "diskSampleIntervalSeconds": sample_interval,
            "diskLimitBytes": disk_limit,
            "filesystemReserveBytes": reserve,
            "filesystemAvailableBytes": available_now,
            "memoryLimitBytes": memory_limit,
            "sampledRssBytes": rss_now,
            "maxSampledRssBytes": rss_max,
            "sampledProcessCount": process_count,
            "sampledRssSemantics": (
                "sum of current owned-process RSS samples; shared pages may be double counted; "
                "not a peak or cgroup measurement"
            ),
            "latestProgress": progress_row,
            "cancellationSignal": cancellation_signal,
            "consoleBytes": written,
            "retainedConsoleBytes": {stream: len(tail) for stream, tail in tails.items()},
            "completion": {
                "directChildReaped": not spawned or root_status is not None,
                "kernelWaitpidEchild": not spawned or kernel_echild,
                "pipesClosed": pipes_closed,
            },
        }

    def persist() -> int:
        nonlocal kernel_echild, progress_row
        if spawned and root_status is not None:
            kernel_echild = reap_adopted_children()
        progress_row, _ = latest_progress(phase, corpus, work_root, progress_previous)
        for stream, tail in tails.items():
            with (measurements / f"{phase}.{stream}.tail").open("xb") as file:
                file.write(tail)
        summary = measurements / f"{phase}.json"
        metrics = final_metrics()
        with summary.open("x") as file:
            json.dump(metrics, file, indent=2)
            file.write("\n")
        print(json.dumps(metrics, separators=(",", ":")), flush=True)
        return 1 if stop is not None else normalised_status(root_status)

    def cancelled(signum, _frame) -> None:
        nonlocal cancellation_signal
        cancellation_signal = signal.Signals(signum).name

    try:
        with growth_path.open("x") as journal, selectors.DefaultSelector() as selector:
            for signum in (signal.SIGINT, signal.SIGTERM):
                preexisting_signals[signum] = signal.signal(signum, cancelled)
            establish_linux_subreaper()
            write_supervisor_record(measurements / f"{phase}.supervisor.json")
            stop = sample_sizes()
            if cancellation_signal is not None and stop is None:
                stop, stop_detail = "cancellation", cancellation_signal
            sample_resources()
            if stop is not None:
                return persist()
            try:
                process = subprocess.Popen(
                    command,
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    start_new_session=True,
                    close_fds=True,
                )
            except OSError as error:
                stop = "spawn-failed"
                stop_detail = str(error)
                return persist()
            spawned = True
            root_started = time.monotonic()
            root_identity = proc_identity(process.pid)
            if root_identity is None:
                begin_cleanup("supervisor-ownership-unavailable", "cannot establish root process identity")
            for stream in ("stdout", "stderr"):
                descriptor = getattr(process, stream)
                os.set_blocking(descriptor.fileno(), False)
                selector.register(descriptor, selectors.EVENT_READ, stream)
            pipes_closed = False

            while True:
                now = time.monotonic()
                status = process.poll()
                if status is not None and root_status is None:
                    root_status = status
                    pipe_drain_until = now + PIPE_DRAIN_SECONDS

                if cancellation_signal is not None:
                    begin_cleanup("cancellation", cancellation_signal)
                elif root_status is None and stop is None:
                    if now >= root_started + deadline:
                        begin_cleanup("stage-deadline")
                    elif now >= next_size:
                        reason = sample_sizes()
                        if reason is not None:
                            begin_cleanup(reason)
                    if stop is None and now >= next_resource:
                        reason = sample_resources()
                        if reason is not None:
                            begin_cleanup(reason)

                if root_status is not None:
                    kernel_echild = reap_adopted_children()
                    if not kernel_echild and cleanup_started is None:
                        begin_cleanup("unexpected-runner-exit", "runner exited before owned descendants")
                    if kernel_echild and pipe_drain_until is None:
                        pipe_drain_until = now + PIPE_DRAIN_SECONDS

                if cleanup_started is not None and force_at is not None:
                    if now >= force_at:
                        # The subreaper adopts a still-parented child when its
                        # owned parent exits; keep signalling only direct roots.
                        signal_direct_children(signal.SIGKILL)
                        force_at = now + FORCE_TICK_SECONDS
                    else:
                        # Give newly adopted roots the remainder of the grace.
                        signal_direct_children(signal.SIGTERM)

                if root_status is not None and kernel_echild:
                    if not selector.get_map():
                        pipes_closed = True
                        break
                    if pipe_drain_until is not None and now >= pipe_drain_until:
                        if stop is None:
                            begin_cleanup("unexpected-runner-exit", "owned child descriptors remained open")
                        close_pipes(selector)
                        pipes_closed = True
                        break

                deadlines = [now + 0.1]
                if root_status is None and stop is None:
                    deadlines.extend((next_size, next_resource, root_started + deadline))
                if cleanup_started is not None and force_at is not None:
                    deadlines.append(force_at)
                if root_status is not None and kernel_echild and pipe_drain_until is not None:
                    deadlines.append(pipe_drain_until)
                drain_pipes(selector, written, tails,
                            min(0.1, max(0.0, min(deadlines) - time.monotonic())))
            final_stop = sample_sizes()
            if stop is None:
                stop = final_stop
            sample_resources()
            return persist()
    except Exception as error:
        if not isinstance(error, OperationalStop) and stop is None:
            stop = "supervisor-failure"
            stop_detail = f"{type(error).__name__}: {error}"
        if process is not None:
            for descriptor in (process.stdout, process.stderr):
                if descriptor is not None:
                    descriptor.close()
            pipes_closed = True
        try:
            if isinstance(error, OperationalStop):
                raise error
            if process is not None:
                begin_cleanup(stop, stop_detail)
                force_cleanup_until_echild()
        except OperationalStop as ownership_error:
            # Failed enumeration is not an empty process tree. On Linux the
            # enclosing service cgroup contains any remaining owned processes.
            detail = f" (while handling {stop}: {stop_detail})" if stop_detail else (
                f" (while handling {stop})" if stop else "")
            stop = "supervisor-ownership-unavailable"
            stop_detail = f"{ownership_error}{detail}"
        return persist()
    finally:
        for signum, handler in preexisting_signals.items():
            signal.signal(signum, handler)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-root", type=Path,
                        help="exact runtime work directory (default: OUTPUT/runs/prefix)")
    parser.add_argument("--corpus-root", type=Path,
                        help="immutable corpus input (default: OUTPUT/corpus)")
    parser.add_argument("--sample-interval-seconds", type=float, default=DEFAULT_SIZE_SAMPLE_INTERVAL,
                        help="allocated-size sampling interval (default: %(default)s)")
    parser.add_argument("--memory-limit-gib", type=float,
                        help="optional aggregate owned-process sampled RSS guard")
    parser.add_argument("--grace-seconds", type=float, default=DEFAULT_GRACE_SECONDS,
                        help="TERM grace before repeated KILL/reap (default: %(default)s)")
    parser.add_argument("output", type=Path)
    parser.add_argument("phase", choices=("capture", "replay", "canopy-preflight"))
    parser.add_argument("disk_limit_gib", type=float)
    parser.add_argument("reserve_gib", type=float)
    parser.add_argument("deadline_seconds", type=float)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if (args.disk_limit_gib <= 0 or args.reserve_gib <= 0 or args.deadline_seconds <= 0
            or args.sample_interval_seconds <= 0 or args.grace_seconds <= 0
            or (args.memory_limit_gib is not None and args.memory_limit_gib <= 0) or not args.command):
        parser.error("positive limits, a positive grace period, and a stage command are required")
    work_root = args.work_root if args.work_root is not None else args.output / "runs" / "prefix"
    corpus = args.corpus_root if args.corpus_root is not None else args.output / "corpus"
    return run(
        args.output,
        args.phase,
        int(args.disk_limit_gib * GIB),
        int(args.reserve_gib * GIB),
        args.deadline_seconds,
        args.command,
        work_root,
        corpus,
        args.sample_interval_seconds,
        None if args.memory_limit_gib is None else int(args.memory_limit_gib * GIB),
        args.grace_seconds,
    )


if __name__ == "__main__":
    raise SystemExit(main())
