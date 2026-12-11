"""Select exact exchanges from full historical protocol captures without copying the logs."""
from __future__ import annotations

from collections.abc import Iterator
from hashlib import sha256
import json
from pathlib import Path
import re


def require(condition: bool, detail: str) -> None:
    if not condition:
        raise ValueError(detail)


def records(data: bytes) -> list[dict]:
    def unique(pairs):
        row = dict(pairs)
        require(len(row) == len(pairs), "duplicate key in historical protocol frame")
        return row

    require(data.endswith(b"\n"), "historical protocol frame is not LF-terminated")
    rows = []
    for line in data[:-1].split(b"\n"):
        require(not line.endswith(b"\r"), "historical protocol frame uses CRLF")
        row = json.loads(line, object_pairs_hook=unique)
        require(isinstance(row, dict), "historical protocol frame is not an object")
        rows.append(row)
    return rows


def read_hash_map(entries: list, label: str) -> dict[str, str]:
    """Read both fields of an exact modern-pool snapshot inventory."""
    hashes = {}
    for row in entries:
        require(isinstance(row, dict) and row.keys() == {"key", "value"},
                f"{label}: expected exactly a key and a stored value")
        key, value = row["key"], row["value"]
        require(all(isinstance(field, str) and re.fullmatch(r"[0-9a-f]{64}", field) for field in (key, value)),
                f"{label}: noncanonical Hash32 entry")
        require(key not in hashes, f"{label}: repeated inventory key")
        hashes[key] = value
    return hashes


class SessionCapture:
    def __init__(self, stdin: Path, stdout: Path, index: Path):
        self.paths = {"request": stdin, "response": stdout}
        self.frames = records(index.read_bytes())
        offsets = dict.fromkeys(self.paths, 0)
        for number, frame in enumerate(self.frames, 1):
            direction = frame["direction"]
            require(direction in offsets and type(frame["sequence"]) is int and frame["sequence"] == number
                    and type(frame["offset"]) is int and frame["offset"] == offsets[direction]
                    and type(frame["bytes"]) is int and 0 < frame["bytes"] < 64 * 1024**2,
                    "historical capture has a non-contiguous frame")
            offsets[direction] += frame["bytes"] + 1
        require(all(path.stat().st_size == offsets[direction] for direction, path in self.paths.items()),
                "historical capture does not cover both complete protocol streams")

    @classmethod
    def at(cls, runtime: Path, label: str) -> SessionCapture:
        return cls(runtime / "logs" / f"{label}.stdin.raw", runtime / "logs" / f"{label}.stdout.raw",
                   runtime / "frames" / f"{label}.jsonl")

    def select_requests(self, predicate) -> list[int]:
        with self.paths["request"].open("rb") as stream:
            return [frame["sequence"] for frame in self.frames if frame["direction"] == "request"
                    and predicate(records(self._read(stream, frame))[0])]

    @staticmethod
    def _read(stream, frame: dict) -> bytes:
        stream.seek(frame["offset"])
        line = stream.read(frame["bytes"] + 1)
        require(len(line) == frame["bytes"] + 1 and line.endswith(b"\n") and
                sha256(line[:-1]).hexdigest() == frame["sha256"], "captured historical frame bytes changed")
        return line

    def messages(self, start: int, stop: int) -> Iterator[tuple[dict, dict]]:
        """Read a half-open sequence window, including streamed replies."""
        require(1 <= start <= stop <= len(self.frames) + 1, "invalid historical capture window")
        with self.paths["request"].open("rb") as stdin, self.paths["response"].open("rb") as stdout:
            streams = {"request": stdin, "response": stdout}
            for sequence in range(start, stop):
                frame = self.frames[sequence - 1]
                message, = records(self._read(streams[frame["direction"]], frame))
                yield frame, message

    def exchange(self, sequence: int) -> tuple[bytes, bytes, list[dict]]:
        require(1 <= sequence < len(self.frames), "missing request/response pair")
        request, response = self.frames[sequence - 1:sequence + 1]
        require((request["direction"], response["direction"]) == ("request", "response"),
                "selected request did not receive one adjacent response")
        with self.paths["request"].open("rb") as stdin, self.paths["response"].open("rb") as stdout:
            return self._read(stdin, request), self._read(stdout, response), [request, response]

    def native_exchange(self, raw: bytes, job: dict) -> tuple[bytes, bytes, list[dict]]:
        raw_hex = raw.hex()
        selected = []
        for number in self.select_requests(lambda row: row.get("command") == "project" and row.get("rawBlock") == raw_hex):
            project = self.exchange(number)
            execute = self.exchange(number + 2)
            request, = records(execute[0])
            if request.get("command") == "execute" and request.get("jobs", []).count(job) == 1:
                selected.append((project, execute))
        require(len(selected) == 1, "capture lacks one adjacent project/execute pair for the selected raw and job")
        close = self.exchange(len(self.frames) - 1)
        require(records(close[0]) == [{"schemaVersion": 2, "command": "close"}] and
                records(close[1]) == [{"schemaVersion": 2, "outcome": "closed"}], "capture lacks the terminal close pair")
        project, execute = selected[0]
        return project[0] + execute[0] + close[0], project[1] + execute[1] + close[1], project[2] + execute[2] + close[2]
