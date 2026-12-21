"""Independent compact-target arithmetic and detached Zebra work observations.

This compares individual target-derived work, not contextual block validity or
Zebra cumulative chain selection. Python totals are unbounded; Zebra Work is
u128 and its None result also covers per-block work overflow.
"""
from __future__ import annotations

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

U256 = 1 << 256
U128 = 1 << 128
# Invalid sign/zero/target overflow, underflow, valid u128 overflow and
# representable work, including non-canonical compact encodings.
VECTORS = (0, 0x1d80ffff, 0x23000001, 0x01000001, 0x01010000,
           0x1100ffff, 0x11010000, 0x1d00ffff, 0x2007ffff,
           0x2100ffff, 0x220000ff, 0x22000100)


def work(bits: int) -> int:
    """Return floor(2^256/(target+1)); reject invalid compact targets."""
    if type(bits) is not int or not 0 <= bits < 1 << 32:
        raise ValueError("compact word must be a u32")
    exponent = bits >> 24
    mantissa = bits & 0x7fffff
    if bits & 0x800000:
        raise ValueError("negative target")
    target = (mantissa >> (8 * (3 - exponent)) if exponent <= 3
              else mantissa << (8 * (exponent - 3)))
    if not 0 < target < U256:
        raise ValueError("zero or overflowing target")
    return U256 // (target + 1)


def bits_of(raw: bytes) -> int:
    """Extract nBits from exactly one serialized Zcash header, not a block.

    This checks the canonical CompactSize framing and exact solution length;
    it does not validate the Equihash solution, target or contextual header.
    """
    if not isinstance(raw, bytes) or len(raw) < 141:
        raise ValueError("truncated header")
    marker = raw[140]
    sizes = {253: 2, 254: 4, 255: 8}
    if marker < 253:
        length, start = marker, 141
    else:
        size = sizes[marker]
        start = 141 + size
        if len(raw) < start:
            raise ValueError("truncated CompactSize")
        length = int.from_bytes(raw[141:start], "little")
        if length < {253: 253, 254: 65536, 255: 1 << 32}[marker]:
            raise ValueError("noncanonical CompactSize")
    if len(raw) != start + length:
        raise ValueError("header solution length mismatch")
    return int.from_bytes(raw[104:108], "little")


def total_work(words: list[int]) -> int:
    """Chronological full-path sum, including any common prefix exactly once."""
    return sum(work(word) for word in words)


def compare_work(left: list[int], right: list[int]) -> int:
    """Compare exact full-path work; zero says nothing about reception order."""
    a, b = total_work(left), total_work(right)
    return (a > b) - (a < b)


def _json(value: object) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def _digest(data: bytes) -> str:
    return sha256(data).hexdigest()


def _observations(words: list[int]) -> list[dict]:
    result = []
    for bits in words:
        try:
            value = work(bits)
        except ValueError:
            result.append({"bits": bits, "target_valid": False, "work": None})
        else:
            result.append({"bits": bits, "target_valid": True,
                           "work": str(value) if value < U128 else None})
    return result


def _words(words: list[int]) -> list[int]:
    if not isinstance(words, list) or any(type(w) is not int or not 0 <= w < 1 << 32 for w in words):
        raise ValueError("words must be a list of u32 values")
    return words + list(VECTORS)


def compare(root: Path, output: Path, words: list[int]) -> dict:
    """Run the prebuilt observer, retaining raw streams, command and digests.

    Build with `cargo build --offline --locked --release -p zebra-oracle
    --bin work-zebra-observe`. The output directory must be new or empty.
    """
    all_words = _words(words)
    root, output = Path(root).resolve(), Path(output).resolve()
    binary = Path(os.environ.get("CARGO_TARGET_DIR", root / "target")).resolve() / "release/work-zebra-observe"
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise ValueError("output directory must be empty")
    request = _json(all_words)
    command = [str(binary)]
    binary_digest = _digest(binary.read_bytes())
    result = subprocess.run(command, input=request, cwd=root, capture_output=True, check=False)
    streams = {"request.json": request, "stdout.json": result.stdout, "stderr.log": result.stderr}
    for name, data in streams.items():
        (output / name).write_bytes(data)
    manifest = {"version": 1, "command": command, "cwd": str(root),
                "binary_sha256": binary_digest, "returncode": result.returncode,
                "files": {name: _digest(data) for name, data in streams.items()}}
    (output / "manifest.json").write_bytes(_json(manifest))
    return verify(output, words)


def verify(output: Path, words: list[int]) -> dict:
    """Recheck retained bytes and every observation without the executable.

    Digests detect accidental changes; they do not authenticate a self-supplied
    manifest or prove that its recorded executable produced the observations.
    """
    output = Path(output)
    expected_words = _words(words)
    try:
        manifest = json.loads((output / "manifest.json").read_bytes())
        if set(manifest) != {"version", "command", "cwd", "binary_sha256", "returncode", "files"}:
            raise ValueError("manifest fields")
        if (manifest["version"] != 1 or manifest["returncode"] != 0 or
                not isinstance(manifest["cwd"], str) or not manifest["cwd"] or
                not isinstance(manifest["command"], list) or len(manifest["command"]) != 1 or
                not isinstance(manifest["command"][0], str) or
                Path(manifest["command"][0]).name != "work-zebra-observe" or
                not isinstance(manifest["binary_sha256"], str) or
                len(manifest["binary_sha256"]) != 64 or
                any(c not in "0123456789abcdef" for c in manifest["binary_sha256"])):
            raise ValueError("invalid execution record")
        names = {"request.json", "stdout.json", "stderr.log"}
        if set(manifest["files"]) != names:
            raise ValueError("invalid file inventory")
        data = {name: (output / name).read_bytes() for name in names}
        if any(_digest(data[name]) != manifest["files"][name] for name in names):
            raise ValueError("artifact digest mismatch")
        if data["request.json"] != _json(expected_words):
            raise ValueError("request differs")
        actual = json.loads(data["stdout.json"])
        expected = _observations(expected_words)
        # JSON encoding avoids Python's bool/int equality and requires exact fields,
        # list length, order, and decimal strings, without numeric narrowing.
        if _json(actual) != _json(expected):
            raise ValueError("Zebra observations differ from independent arithmetic")
    except (OSError, KeyError, TypeError, json.JSONDecodeError) as error:
        raise ValueError("invalid retained work comparison") from error
    return {"words": len(expected_words), "supplied_words": len(words),
            "valid_u128": sum(row["work"] is not None for row in expected),
            "valid_overflow": sum(row["target_valid"] and row["work"] is None for row in expected),
            "invalid": sum(not row["target_valid"] for row in expected),
            "binary_sha256": manifest["binary_sha256"],
            "scope": "per-block Zebra to_work; no cumulative u128 claim"}
