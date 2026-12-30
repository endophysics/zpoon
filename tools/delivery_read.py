#!/usr/bin/env python3
"""Reconsume the selected role-04 observations; never build or run native actors."""

import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

LANES = {
    "historical": {"main", "nu8"},
    "batch": {"nu8"},
    "groth16": {"main"},
    "groth16-native": {"main"},
    "groth16-local": {"main"},
    "circuit": {"main"},
    "sapling-setup": {"main"},
    "sapling-ceremony": {"main"},
    "main-clients": {"main"},
    "nu8-clients": {"nu8"},
    "local-action": {"main"},
    "v7-local": {"nu8"},
    "action-modes": {"main"},
    "joinsplit-replay": {"main"},
    "v7-activation": {"nu8"},
    "sapling-history": {"main"},
    "mixed": {"main"},
    "main": {"main"},
    "nu8": {"nu8"},
}
REVISION = re.compile(r"[0-9a-f]{40}\Z")
TRACKS = {"main", "nu8"}
CONTRACT = "requirements/current-contract.json"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(items):
    result = dict(items)
    require(len(result) == len(items), "duplicate JSON key")
    return result


def reject_constant(value):
    raise ValueError("nonfinite JSON value: " + value)


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique, parse_constant=reject_constant)


def load(path):
    return decode(path.read_bytes())


def identity(path):
    with path.open("rb") as stream:
        return {"bytes": path.stat().st_size, "sha256": hashlib.file_digest(stream, "sha256").hexdigest()}


def selected_path(root, name, *, directory=False):
    require(isinstance(name, str) and name.isascii() and all(
        part not in ("", ".", "..", "__pycache__") for part in name.split("/")) and
        not any(c in name for c in "\\:\x00\r\n"),
        "unsafe checkpoint path: " + repr(name))
    path = root / name
    require(path.resolve() == path and (path.is_dir() if directory else path.is_file()),
            "missing or indirect checkpoint dependency: " + name)
    return path


def source_identity(root, track, ledger_seal, contract):
    source = selected_path(root, f"source/{track}", directory=True)
    ledger_path = selected_path(root, f"assurance/{track}/source.json")
    ledger = load(ledger_path)
    require(type(ledger) is dict and CONTRACT in ledger,
            track + ": missing selected contract in source inventory")
    require(ledger[CONTRACT] == {key: contract[key] for key in ("bytes", "sha256")},
            track + ": different selected contract")
    require(identity(ledger_path) == ledger_seal, track + ": different selected source ledger")
    actual = {p.relative_to(source).as_posix() for p in source.rglob("*") if p.is_file()}
    require(ledger.keys() == actual, track + ": different selected source membership")
    for name, seal in ledger.items():
        require(identity(selected_path(source, name)) == seal, track + ": different source identity: " + name)


def selection(root):
    delivery = load(root / "DELIVERY.json")
    revisions = delivery["revisions"]
    require(type(revisions) is dict and revisions and revisions.keys() <= TRACKS and
            revisions.keys() == delivery["sourceLedgers"].keys() == delivery["selectedContracts"].keys(),
            "invalid selected source track roster")
    for track, revision in revisions.items():
        require(isinstance(revision, str) and REVISION.fullmatch(revision), "missing source revision: " + track)
    lanes = delivery["checkpoint"]
    require(type(lanes) is dict and lanes and lanes.keys() <= LANES.keys(), "invalid checkpoint lane roster")
    for lane, row in lanes.items():
        require(type(row) is dict and row.keys() == {"track", "packet", "reader"} and
                row["track"] in LANES[lane] and row["track"] in revisions,
                "invalid checkpoint selection: " + lane)
    return delivery


def lane_observation(root, lane):
    row = selection(root)["checkpoint"][lane]
    reader = selected_path(root, row["reader"])
    require(reader.suffix == ".py", "checkpoint reader is not Python: " + lane)
    packet = selected_path(root, row["packet"], directory=True)
    source = selected_path(root, "source/" + row["track"], directory=True)
    observation = runpy.run_path(str(reader))["check"](root, packet, source)
    require(type(observation) is dict and observation, "missing checkpoint observation: " + lane)
    return observation


def readback(root):
    delivery = selection(root)
    sources = delivery["sourceLedgers"]
    for track, seal in sorted(sources.items()):
        source_identity(root, track, seal, delivery["selectedContracts"][track])
    checkpoint = {}
    for lane, row in sorted(delivery["checkpoint"].items()):
        track = row["track"]
        result = subprocess.run([sys.executable, "-I", "-S", "-B", str(root / "read_roles.py"), "lane", lane],
                                cwd=root, env={"PATH": "", "LC_ALL": "C.UTF-8"}, capture_output=True)
        if result.returncode or result.stderr:
            raise ValueError(f"{lane}: checkpoint reader failed: " + result.stderr.decode(errors="replace").strip())
        checkpoint[lane] = dict(track=track, revision=delivery["revisions"][track], source=sources[track],
                                observation=decode(result.stdout))
    return dict(role="04", result="verified", context=delivery["context"], checkpoint=checkpoint)


def main():
    root = Path(__file__).resolve().parent
    args = sys.argv[1:]
    try:
        if args == ["04"]:
            report = readback(root)
        elif len(args) == 2 and args[0] == "lane":
            report = lane_observation(root, args[1])
        else:
            raise ValueError("only the selected role 04 is available")
        print(json.dumps(report, sort_keys=True, allow_nan=False))
    except (ValueError, KeyError, ImportError, OSError) as exc:
        print(str(exc), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
