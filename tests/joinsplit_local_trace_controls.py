#!/usr/bin/env python3
"""Reconsume a retained JoinSplit packet and reject its resealed H106 trace omission."""
from __future__ import annotations

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def identity(path):
    with path.open("rb") as stream:
        return {"bytes": path.stat().st_size, "sha256": file_digest(stream, "sha256").hexdigest()}


def omit_h106_trace(packet):
    stdout = packet / "modern/stdout.jsonl"
    edited = stdout.with_suffix(".edited")
    removed = 0
    with stdout.open("rb") as original, edited.open("xb") as output:
        for line in original:
            row = json.loads(line)
            if row.get("request", {}).get("id") == "h106":
                trace = row["sproutCompletion"]["trace"]
                if len(trace) != 1:
                    raise ValueError("control needs the original sole H106 trace entry")
                trace.pop()
                removed += 1
                line = (json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n").encode()
            output.write(line)
    if removed != 1:
        raise ValueError("control needs exactly one H106 response")
    edited.replace(stdout)
    launch_path = packet / "modern/launch.json"
    launch = json.loads(launch_path.read_bytes())
    old = launch["streams"]["stdout.jsonl"]
    launch["streams"]["stdout.jsonl"] = resealed = identity(stdout)
    launch_path.write_text(json.dumps(launch, sort_keys=True, separators=(",", ":")) + "\n")
    return {"originalStdout": old, "resealedStdout": resealed, "resealedLaunch": identity(launch_path)}


def check(reader, packet):
    with tempfile.TemporaryDirectory(prefix="joinsplit-local-trace-") as temp:
        root = Path(temp).resolve()
        relocated = root / "packet"
        shutil.copytree(packet, relocated)
        tools = root / "reader"
        tools.mkdir()
        local_reader = tools / "joinsplit_local.py"
        shutil.copyfile(reader, local_reader)
        for helper in (relocated / "tools").glob("*.py"):
            if helper.name != local_reader.name:
                shutil.copyfile(helper, tools / helper.name)

        def read(*options):
            return subprocess.run([sys.executable, "-I", "-B", "-S", *options, str(local_reader), "read", str(relocated)],
                                  cwd=root, env={"HOME": str(root), "LC_ALL": "C"},
                                  capture_output=True, text=True, timeout=30)

        positive = read("-v")
        if positive.returncode:
            traceback = positive.stderr.partition("Traceback")[2].partition("# clear ")[0]
            raise ValueError(f"relocated reader failed: {traceback or positive.stderr}")
        prefix = "# code object from "
        imports = {line.removeprefix(prefix) for line in positive.stderr.splitlines() if line.startswith(prefix)}
        imported = {path.name: identity(path) for path in sorted(tools.glob("*.py"))
                    if path != local_reader and (str(path) in imports or repr(str(path)) in imports)}
        mutation = omit_h106_trace(relocated)
        rejected = read()
        diagnostic = "ValueError: h106: installed Sprout trace differs from associated kind-8 response"
        if rejected.returncode != 1 or not rejected.stderr.rstrip().endswith(diagnostic):
            raise ValueError(f"H106 omission did not reach the trace check: {rejected.returncode}\n{rejected.stderr}")
        return {"reader": identity(local_reader), "relocatedImports": imported, "python": sys.version.split()[0],
                "positive": {"exit": positive.returncode, "result": json.loads(positive.stdout)},
                "h106Omission": {**mutation, "exit": rejected.returncode, "diagnostic": diagnostic}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("reader", type=Path)
    cli.add_argument("packet", type=Path)
    options = cli.parse_args()
    print(json.dumps(check(options.reader, options.packet), sort_keys=True, indent=2))
