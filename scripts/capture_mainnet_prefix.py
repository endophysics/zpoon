#!/usr/bin/env python3
"""Capture raw Mainnet RPC blocks for the offline schema-2 historical runner."""
from __future__ import annotations

import argparse
import base64
import fcntl
import hashlib
import http.client
import ipaddress
import json
import math
from pathlib import Path
import tempfile
import time
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
PROFILE = ROOT / "profiles/zcash-historical-mainnet-v2.json"
MAX_BLOCK_BYTES = 2_000_000
MAX_REPLY_BYTES = 2 * MAX_BLOCK_BYTES + 65_536
HEADER_BYTES = 140 + 3 + 1344  # Fixed header, CompactSize, Equihash(200,9) solution.
EMPTY_SHA256 = hashlib.sha256(b"").hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def encoded(value) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_atomic(path: Path, data: bytes) -> None:
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".capture-", delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(data)
            stream.close()
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)


class RPC:
    def __init__(self, endpoint: str, cookie: Path | None, interval: float | None):
        url = urlsplit(endpoint)
        require(url.scheme in {"http", "https"} and url.hostname is not None
                and not (url.username or url.password or "?" in endpoint or "#" in endpoint),
                "use an HTTP(S) RPC URL with no credentials, query or fragment")
        try:
            loopback = ipaddress.ip_address(url.hostname).is_loopback
        except ValueError:
            loopback = False
        require(url.scheme == "https" or loopback, "plain HTTP requires a literal loopback address")
        require(cookie is None or loopback, "RPC cookies are accepted only for literal loopback nodes")
        self.interval = interval if interval is not None else (0 if loopback else 13)
        require(math.isfinite(self.interval) and self.interval >= 0, "RPC interval must be finite and nonnegative")
        factory = http.client.HTTPSConnection if url.scheme == "https" else http.client.HTTPConnection
        self.connection = factory(url.hostname, url.port, timeout=45)
        self.path = url.path or "/"
        self.headers = {"Content-Type": "application/json", "Accept": "application/json"}
        if cookie is not None:
            with cookie.open("rb") as stream:
                credentials = stream.read(4097).rstrip(b"\r\n")
            require(0 < len(credentials) <= 4096 and b":" in credentials and b"\n" not in credentials
                    and b"\r" not in credentials, "invalid local RPC cookie")
            self.headers["Authorization"] = "Basic " + base64.b64encode(credentials).decode("ascii")
        self.next_request = 0.0

    def call(self, method: str, height: int, params: list, events: Path):
        time.sleep(max(0.0, self.next_request - time.monotonic()))
        if self.interval and events.exists():
            time.sleep(max(0.0, events.stat().st_mtime + self.interval - time.time()))
        self.next_request = time.monotonic() + self.interval
        request_id = f"zpoon-{method}-{height}"
        self.connection.request("POST", self.path, encoded({"jsonrpc": "1.0", "id": request_id,
                                                          "method": method, "params": params}), self.headers)
        response = self.connection.getresponse()
        body = response.read(MAX_REPLY_BYTES + 1)
        with events.open("ab") as stream:
            stream.write(encoded({"id": request_id, "httpStatus": response.status,
                                  "requestId": response.getheader("X-Request-Id"),
                                  "date": response.getheader("Date"), "responseSha256": sha256(body)}))
        label = f"{method} at height {height}"
        require(len(body) <= MAX_REPLY_BYTES, f"{label}: oversized RPC reply")
        try:
            value = json.loads(body)
        except (UnicodeDecodeError, json.JSONDecodeError):
            raise ValueError(f"{label}: HTTP {response.status}, non-JSON reply") from None
        error = value.get("error") if isinstance(value, dict) else None
        if isinstance(error, dict) and type(error.get("code")) is int:
            raise ValueError(f"{label}: RPC error {error['code']} (HTTP {response.status})")
        require(response.status == 200, f"{label}: HTTP {response.status}")
        require(isinstance(value, dict) and value.get("id") == request_id and error is None and "result" in value,
                f"{label}: invalid RPC reply")
        return value["result"]


def read_block(path: Path) -> bytes:
    require(path.is_file() and path == path.resolve(), f"not a physical raw block: {path}")
    with path.open("rb") as stream:
        return stream.read(MAX_BLOCK_BYTES + 1)


def block_path(height: int) -> str:
    return f"blocks/{height:010d}.raw"


def describe(raw: bytes, height: int, parent: str, genesis: bytes) -> dict:
    require(HEADER_BYTES < len(raw) <= MAX_BLOCK_BYTES and raw[140:143] == b"\xfd\x40\x05",
            f"height {height}: not a bounded serialized Equihash(200,9) block")
    require(raw[4:36][::-1].hex() == parent, f"height {height}: block does not extend the retained parent")
    if height == 0:
        require(raw == genesis, "RPC genesis differs from the pinned Mainnet profile")
    block_hash = hashlib.sha256(hashlib.sha256(raw[:HEADER_BYTES]).digest()).digest()[::-1].hex()
    return {"height": height, "blockHash": block_hash, "rawSha256": sha256(raw), "path": block_path(height)}


def index_rows(path: Path):
    if not path.exists():
        return
    with path.open("rb") as stream:
        for height, line in enumerate(stream):
            require(line.endswith(b"\n"), f"{path}: incomplete index row at height {height}")
            row = json.loads(line)
            require(isinstance(row, dict) and type(row.get("height")) is int and row["height"] == height
                    and row.get("path") == block_path(height), f"{path}: unexpected index row at height {height}")
            yield row


def profile_identity(profile: dict, profile_hash: str, height: int) -> dict:
    role = "canopy" if height >= profile["consensus"]["activations"]["nu5"] else "historical"
    return {"schemaVersion": 2, "profileId": profile["profileId"], "profileSha256": profile_hash,
            "sourcePin": next(source["revision"] for source in profile["sources"] if source["role"] == role),
            "firstHeight": 0}


def seed_identity(base: Path, profile: dict, profile_hash: str, target: int) -> dict:
    manifest_raw = (base / "manifest.json").read_bytes()
    manifest = json.loads(manifest_raw)
    height = manifest.get("lastHeight")
    require(type(height) is int and 0 <= height < target, "base corpus must end before the requested height")
    require(all(manifest.get(key) == value for key, value in profile_identity(profile, profile_hash, height).items()),
            "base corpus belongs to a different profile")
    index_hash = file_sha256(base / "prefix.index.jsonl")
    require(index_hash == manifest.get("indexSha256"), "base corpus index hash differs")
    require(manifest.get("controlsSha256") == EMPTY_SHA256 and (base / "controls.index.jsonl").stat().st_size == 0,
            "base corpus must have no consensus controls")
    return {"lastHeight": height, "indexSha256": index_hash, "manifestSha256": sha256(manifest_raw)}


def capture(args: argparse.Namespace, rpc: RPC) -> dict:
    raw_profile = PROFILE.read_bytes()
    profile = json.loads(raw_profile)
    genesis = bytes.fromhex(profile["consensus"]["genesis"]["rawHex"])
    profile_hash = sha256(raw_profile)
    last = args.through_height
    require(0 <= last < profile["consensus"]["activations"]["nu6"], "target height must be before Mainnet NU6")
    identity = profile_identity(profile, profile_hash, last)
    snapshots = sorted({0, last, *args.snapshot_height})
    require(snapshots[0] == 0 and snapshots[-1] == last, "snapshot heights must be within the prefix")
    output = args.output.resolve()
    base = args.extend.resolve(strict=True) if args.extend else None
    require(base is None or not (base.is_relative_to(output) or output.is_relative_to(base)),
            "output and base corpus directories must be separate")
    seed = seed_identity(base, profile, profile_hash, last) if base is not None else None
    plan = {**identity, "lastHeight": last, "endpoint": args.rpc_url, "intervalSeconds": rpc.interval,
            "baseCorpus": seed, "selectedSnapshots": snapshots}
    output.mkdir(parents=True, exist_ok=True)
    with (output / ".capture.lock").open("ab") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        require(not (output / "manifest.json").exists(), "output is a completed corpus; use a new directory")
        plan_path = output / "capture-plan.json"
        if plan_path.exists():
            previous = json.loads(plan_path.read_bytes())
            require(previous["plan"] == plan, "resume requires the original capture plan")
            received_at = previous["receivedAt"]
        else:
            require(all(path.name == ".capture.lock" for path in output.iterdir()), "output must be fresh or an unfinished capture")
            received_at = int(time.time())
            write_atomic(plan_path, encoded({"plan": plan, "receivedAt": received_at}))
        (output / "blocks").mkdir(exist_ok=True)
        index = output / "prefix.index.jsonl"
        events = output / "rpc-events.jsonl"
        seed_rows = index_rows(base / index.name) if base is not None else iter(())
        seed_height = seed["lastHeight"] if seed is not None else -1
        parent = "0" * 64
        height = 0
        for row in index_rows(index):
            require(height <= last, "unfinished index extends past requested end")
            raw = read_block(output / block_path(height))
            require(describe(raw, height, parent, genesis) == row, f"height {height}: retained raw block or index changed")
            if height <= seed_height:
                require(next(seed_rows, None) == row, f"height {height}: base index disagrees with partial capture")
            parent = row["blockHash"]
            height += 1
        with index.open("ab") as journal:
            for height in range(height, last + 1):
                relative = block_path(height)
                if height <= seed_height:
                    raw = read_block(base / relative)
                else:
                    result = rpc.call("getblock", height, [str(height), 0], events)
                    require(isinstance(result, str) and 0 < len(result) <= MAX_BLOCK_BYTES * 2,
                            f"height {height}: expected raw block hex")
                    raw = bytes.fromhex(result)
                row = describe(raw, height, parent, genesis)
                if height <= seed_height:
                    require(next(seed_rows, None) == row, f"height {height}: base raw block disagrees with its index")
                target = output / relative
                if target.exists():
                    require(read_block(target) == raw, f"height {height}: unindexed raw block differs")
                else:
                    write_atomic(target, raw)
                journal.write(encoded(row))
                journal.flush()
                parent = row["blockHash"]
        require(next(seed_rows, None) is None, "base index exceeds its declared height")
        require(rpc.call("getblockhash", last, [last], events) == parent,
                f"height {last}: captured tip does not match the RPC chain; no manifest published")
        manifest = {**identity, "lastHeight": last, "receivedAt": received_at,
                    "indexSha256": file_sha256(index), "controlsSha256": EMPTY_SHA256,
                    "selectedSnapshots": snapshots,
                    "generation": {"kind": "raw-mainnet-rpc-prefix", "endpoint": args.rpc_url,
                                   "lastBlockHash": parent, "baseCorpus": seed,
                                   "rpcEventsSha256": file_sha256(events),
                                   "scope": "original bytes only; no consensus validation or state import"},
                    "coverage": {}}
        write_atomic(output / "controls.index.jsonl", b"")
        write_atomic(output / "manifest.json", encoded(manifest))
        return {"corpus": str(output), **manifest}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rpc-url", required=True)
    parser.add_argument("--through-height", required=True, type=int)
    parser.add_argument("--output", required=True, type=Path, help="fresh directory, or the same unfinished capture to resume")
    parser.add_argument("--extend", type=Path, help="completed Mainnet corpus to copy unchanged into the new prefix")
    parser.add_argument("--snapshot-height", action="append", default=[], type=int, help="additional complete state comparison height")
    parser.add_argument("--rpc-cookie", type=Path, help="optional zcashd cookie for literal loopback RPC only")
    parser.add_argument("--interval-seconds", type=float, help="minimum RPC spacing (default 13 for public HTTPS and 0 for loopback)")
    args = parser.parse_args()
    try:
        rpc = RPC(args.rpc_url, args.rpc_cookie, args.interval_seconds)
        try:
            print(json.dumps(capture(args, rpc), indent=2))
        finally:
            rpc.connection.close()
    except (ValueError, OSError, http.client.HTTPException) as error:
        parser.exit(1, f"Mainnet capture stopped: {error}\n")
    except KeyboardInterrupt:
        parser.exit(130, "Mainnet capture interrupted; rerun the same command to resume.\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
