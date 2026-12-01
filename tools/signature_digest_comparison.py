"""Exact observation comparisons and live-provider fault controls for ZIP 143 and ZIP 243."""
from __future__ import annotations

from collections.abc import Callable
from copy import deepcopy
import json
from pathlib import Path
import sys
from typing import Any

from observations import identity
from qualification import QualificationError, require, run_process


Json = dict[str, Any]


def _dump(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, sort_keys=True, separators=(",", ":"))
        stream.write("\n")


def _exact(actual: object, expected: object) -> bool:
    return json.dumps(actual, sort_keys=True, separators=(",", ":")) == json.dumps(
        expected, sort_keys=True, separators=(",", ":")
    )


def validate_lean_digest(actual: object, expected: Json, label: str) -> None:
    require(_exact(actual, expected), f"{label}: Lean result or complete BLAKE2b transcript differs")


def validate_primitive(actual: object, expected: Json, label: str) -> None:
    require(_exact(actual, expected), f"{label}: primitive BLAKE2b known answer or trace differs")


def validate_native_digest(actual: object, expected: Json, label: str) -> None:
    require(_exact(actual, expected), f"{label}: native SignatureHash context, serialization, or digest differs")


def _expect_comparison_rejection(validate: Callable[[object, Json, str], None], actual: Json,
                                 expected: Json, label: str) -> str:
    try:
        validate(actual, expected, label)
    except QualificationError as error:
        return str(error)
    raise QualificationError(f"{label}: comparator accepted the changed observation")


def _parsed(path: Path, label: str) -> object:
    try:
        return json.loads(path.read_bytes())
    except (OSError, json.JSONDecodeError) as error:
        raise ValueError(f"{label}: stdout is not JSON: {error}") from error


def _run_json(root: Path, output: Path, label: str, argv: list[str], value: object,
              commands: list[Json], artifacts: list[Json], *, timeout: int = 60,
              env: dict[str, str] | None = None) -> object:
    request = output / f"{label}.request.json"
    _dump(request, value)
    _, stdout, _ = run_process(root, output, label, argv, commands, timeout=timeout, stdin=request, env=env)
    response = _parsed(Path(stdout), label)
    require(commands and commands[-1]["label"] == label, f"{label}: missing process receipt")
    commands[-1]["executions"] = len(value) if isinstance(value, list) else 1
    parsed = output / f"{label}.parsed.json"
    _dump(parsed, response)
    artifacts.extend((identity(request), identity(parsed)))
    return response


def _flip_hex(value: str) -> str:
    require(bool(value), "comparison control needs a nonempty hex field")
    return f"{int(value[0], 16) ^ 1:x}" + value[1:]


def _changed_observation(label: str, validate: Callable[[object, Json, str], None],
                         observed: Json, expected: Json, path: tuple[str | int, ...],
                         change: Callable, *, case: str) -> Json:
    changed = deepcopy(observed)
    parent = changed
    for key in path[:-1]:
        parent = parent[key]
    old = parent[path[-1]]
    replacement = change(old)
    require(not _exact(old, replacement), f"{label}: control did not change its selected field")
    parent[path[-1]] = replacement
    diagnostic = _expect_comparison_rejection(validate, changed, expected, label)
    return {"id": label, "case": case, "validator": validate.__name__, "field": list(path),
            "original": old, "replacement": replacement, "outcome": "comparisonMismatch",
            "diagnostic": diagnostic}


def _fault_wrapper(path: Path, backend: Path) -> None:
    """Keep the live process boundary while substituting deliberately bad replies."""
    script = f'''#!{sys.executable}
import hashlib
import json
import os
import subprocess
import sys
BACKEND = {str(backend.resolve(strict=True))!r}
MODE = os.environ["ZPOON_BLAKE2B_FAULT"]
payload = sys.stdin.buffer.read()
completed = subprocess.run([BACKEND], input=payload, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
sys.stderr.buffer.write(completed.stderr)
if completed.returncode:
    sys.stdout.buffer.write(completed.stdout)
    raise SystemExit(completed.returncode)
if MODE == "malformed-json":
    sys.stdout.buffer.write(b"{{")
    raise SystemExit(0)
if MODE == "process-failure":
    raise SystemExit(75)
rows = json.loads(completed.stdout)
if MODE == "omission":
    del rows[-1]
elif MODE == "duplicate":
    rows[-1] = dict(rows[0])
elif MODE == "reordered":
    rows.reverse()
elif MODE == "unexpected":
    rows.append(dict(rows[0], index=len(rows)))
elif MODE == "job":
    rows[0]["job"] += 1
elif MODE == "occurrence":
    rows[0]["occurrence"] += 1
elif MODE == "stage":
    rows[0]["stage"] = "final"
elif MODE == "index":
    rows[0]["index"] += 1
elif MODE == "personalization":
    rows[0]["personalization"] = "00" * 16
elif MODE == "message":
    rows[0]["input"] = "00"
elif MODE == "digest-width":
    rows[0]["digest"] = "00"
elif MODE == "false-digest":
    rows[0]["digest"] = "00" * 32
elif MODE == "false-final-digest":
    for row in rows:
        if row["stage"] == "final":
            row["digest"] = "00" * 32
elif MODE in ("blake2b64-truncated", "blake2b-prefix-personalization"):
    for row in rows:
        person = bytes.fromhex(row["personalization"])
        message = bytes.fromhex(row["input"])
        if MODE == "blake2b64-truncated":
            digest = hashlib.blake2b(message, digest_size=64, person=person).digest()[:32]
        else:
            digest = hashlib.blake2b(person + message, digest_size=32).digest()
        row["digest"] = digest.hex()
else:
    raise RuntimeError("unknown fault mode")
sys.stdout.write(json.dumps(rows, separators=(",", ":")))
'''
    path.write_text(script, encoding="utf-8")
    path.chmod(0o700)
