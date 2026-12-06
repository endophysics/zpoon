#!/usr/bin/env python3
"""Check the staged Lean History component with an independent, primitive-only oracle.

This is typed-node/supplied-cache evidence, not original-block admission or a
native whole-MMR comparison. The synthetic and configured branch lanes are
separate because only the latter use the public historical cache adapter.
"""

import argparse
from dataclasses import replace
from functools import cache
from hashlib import blake2b, sha256
import json
from pathlib import Path
import subprocess
import sys

from history_reference_controls import ANSWERS, leaf
from historical_nu63_evidence import HistoryEpoch, HistoryPeak, PeakRange, peak_layout
from history_review_evidence import load_json, require_exact

BRANCHES = {1: 0xF5B9230B, 2: 0xC2D6D0B4, 3: 0x37A5165B}
CHECKPOINTS = {1, 2, 7, 8, 9, 11, 31, 32, 33, 64}
CACHE_CONTROLS = [
    "kind", "width", "child", "padding", "range", "noncanonical", "position",
    "duplicate", "order", "branch", "stale_root", "metadata", "self_consistent_not_ancestry",
]
VERDICTS = [
    "history_mmr_constructed_v1", "history_mmr_constructed_v2", "history_mmr_constructed_v3",
    "history_mmr_cache_rejections", "history_mmr_capacity", "history_mmr_bag_shape",
]

# Internal-order root and SHA-256 of (LE32 position || padded entry) for each
# peak. Frozen separately from the Lean observer: recursive perfect subtrees,
# the independent Python ZIP field encoder, and hashlib on configured epochs.
CONFIGURED = {
    (1, 11): ("95cc4b27b4b3958104b3760b5756f6f0db21a80a7fe2027db4a5a002002d2fd4",
              "c7110185a133d33f47b05dda83de6912a1e2796a6dbffe944a05a151d3d9075c"),
    (1, 33): ("fcd7f5e6962a7928843df72e643db108bcbb6d8ee73a350ea86fc1665572135b",
              "8395be4bc10f10de6deb0c489877f008a3b3ab402283bf86c4108f00c27972f0"),
    (2, 11): ("1e2fb1167f3989c8268968d1bb02423ce1ee9a1029711a9b50de42d0e9caf277",
              "d9497c7da2d6e9eceb1fbc0442c20e366f8ac299c8f4ea3418376238a4f1bf54"),
    (2, 33): ("297db77fef10e4b997378793531385be9b5e0341ac51aba192acd92add2ccffd",
              "969f3b4d84505081426a7d572c341e4de78ebf93a853d0f80a76ff85edf847c1"),
    (3, 11): ("36c854b23dc9d3ac604b84abcc596ed20d85bb2b102a1bd32e9d6e499ea9ae6c",
              "f63e18f012f5f0fdb4a0b32082812144165fd27d333addc1e60fa2a36994b58c"),
    (3, 33): ("974473ed9ee684b532849acd025f190be981ef8f20b60fc6e849409a6e4fc72c",
              "c4620454d0fb59b39ad7b05aa4dbb2387f67f54dcae872450464bf7b1e7fd980"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def snapshot(epoch, peaks, root, leaves):
    return {
        "leafCount": leaves,
        "nodeCount": sum(2 * peak.span.leaves - 1 for peak in peaks),
        "root": root.hex(),
        "peaks": [{"index": p.span.position, "entry": p.entry(epoch).hex()} for p in peaks],
    }


def expected_run(version, public, *, minimum_time=False):
    branch = BRANCHES[version] if public else 0x10203040 + version
    epoch = HistoryEpoch(version, branch)
    personalization = (b"ZcashHistory" + branch.to_bytes(4, "little")).hex()
    requests, snapshots = [], []
    capacity = right_bag = None

    def request(job, occurrence, stage, start, size, message):
        requests.append([{
            "job": job, "occurrence": occurrence, "stage": stage, "index": (start << 32) + size,
            "personalization": personalization, "input": message.hex(),
        }])

    def merge(left, right):
        merged = left.merge(epoch, right)
        if not minimum_time:
            return merged
        # Only the first time changes; nBits and all other boundaries still
        # come from their original sides. Ancestors hash the altered children.
        first_time = min(int.from_bytes(node.first_header[:4], "little") for node in (left, right))
        return replace(merged, first_header=first_time.to_bytes(4, "little") + merged.first_header[4:])

    @cache
    def perfect(start, size):
        if size == 1:
            return leaf(version, start)
        mid = size // 2
        return merge(perfect(start, mid), perfect(start + mid, mid))

    def root(job, phase, peaks, *, right=False):
        leaves = sum(p.span.leaves for p in peaks)

        def bag(left, other, start, size):
            request(job, phase, "historyBag", start, size, left.preimage(epoch) + other.preimage(epoch))
            return merge(left, other)

        if right:
            node = peaks[-1].node
            for peak in reversed(peaks[:-1]):
                start = peak.span.start
                node = bag(peak.node, node, start, leaves - start)
        else:
            node = peaks[0].node
            for peak in peaks[1:]:
                node = bag(node, peak.node, 0, peak.span.start + peak.span.leaves)
        encoded = node.preimage(epoch)
        request(job, phase, "historyRoot", 0, leaves, encoded)
        return epoch.digest(encoded)

    for n in range(1, (33 if public else 64) + 1):
        # Every power of two dividing n finishes the corresponding perfect
        # suffix. This predicts carry order without replaying the Lean stack.
        size = 2
        while n % size == 0:
            start, mid = n - size, size // 2
            left = perfect(start, mid).preimage(epoch)
            right = perfect(start + mid, mid).preimage(epoch)
            request(n, 1, "historyCarry", start, size, left + right)
            size *= 2
        if n not in CHECKPOINTS:
            continue
        peaks = tuple(HistoryPeak(p, perfect(p.start, p.leaves)) for p in peak_layout(n))
        digest = root(100 + n, 1, peaks)
        row = snapshot(epoch, peaks, digest, n)
        if not minimum_time:
            answer = (CONFIGURED.get((version, n)) if public else
                      {11: ANSWERS[version][0], 64: ANSWERS[version][1]}.get(n))
            if answer is not None:
                require(frozen_pair(row) == answer, f"V{version}/{n}: differs from frozen root/cache vector")
        snapshots.append(row)
        if public and n in (11, 33):
            require(root(200 + n, 0, peaks) == digest, "reference import changed digest")
        if public and n == 11:
            # Jobs 300–309 must fail before hashing. Stale root must reach the
            # root comparison; changed time is representable but also reaches it.
            root(310, 0, peaks)
            first = peaks[0]
            changed = replace(first.node, first_header=bytes([99]) + first.node.first_header[1:])
            supplied = (replace(first, node=changed), *peaks[1:])
            for job in (311, 312, 313):
                root(job, 0, supplied)
            if version == 3:
                right_bag = root(500, 1, peaks, right=True).hex()
                require(right_bag != digest.hex(), "right-fold control does not separate at 11 leaves")
    if public and version == 3:
        n = 1 << 31
        full = (HistoryPeak(PeakRange(0, n, 0xFFFFFFFE), replace(leaf(version, 0), last_height=n + 9)),)
        digest = root(400, 0, full)
        require(root(401, 0, full) == digest, "capacity fixture root changed on import")
        capacity = {"cache": snapshot(epoch, full, digest, n), "verdict": "append_capacity"}
        # Attempt 402 is a pre-hash capacity refusal: no request is admissible.
    return {
        "version": version, "branch": branch, "publicCache": public,
        "snapshots": snapshots, "requests": requests, "cacheControls": CACHE_CONTROLS if public else None,
        "capacity": capacity, "rightBag": right_bag,
    }


def frozen_pair(row):
    entries = b"".join(p["index"].to_bytes(4, "little") + bytes.fromhex(p["entry"]) for p in row["peaks"])
    return row["root"], sha256(entries).hexdigest()


def validate(observed, *, minimum_time=False):
    lanes = [(version, public) for version in BRANCHES for public in (False, True)]
    require(type(observed) is list and len(observed) == len(lanes), "missing or extra epoch lanes")
    for actual, (version, public) in zip(observed, lanes):
        expected = expected_run(version, public, minimum_time=minimum_time)
        label = f"V{version} {'configured' if public else 'frozen-synthetic'}"
        require(type(actual) is dict and actual.keys() == expected.keys(), f"{label}: invalid observation schema")
        for field in ("version", "branch", "publicCache", "cacheControls", "capacity", "rightBag"):
            require_exact(actual[field], expected[field], f"{label}.{field}")
        want = expected["snapshots"]
        got = actual["snapshots"]
        require(type(got) is list and len(got) == len(want), f"{label}: missing or extra checkpoints")
        for row, expected_row in zip(got, want):
            n = expected_row["leafCount"]
            require_exact(row, expected_row, f"{label}/{n}")
        want, got = expected["requests"], actual["requests"]
        require(type(got) is list and len(got) == len(want), f"{label}: missing or extra staged requests")
        for i, (row, expected_row) in enumerate(zip(got, want)):
            job = expected_row[0]["job"]
            stage = expected_row[0]["stage"]
            require_exact(row, expected_row, f"{label}: staged request {i} (job {job}, {stage})")
    return {"verdicts": VERDICTS, "lane": "typed-node/supplied-cache", "epochs": len(lanes)}


def check_backend_scope(backend):
    history = {"job": 13, "occurrence": 1, "stage": "historyRoot", "index": 1,
               "personalization": (b"ZcashHistory" + BRANCHES[3].to_bytes(4, "little")).hex(),
               "input": "00" * 277}
    signing = {**history, "stage": "v6Signature", "version": 6, "request": 2,
               "personalization": (b"ZcashTxHash_" + BRANCHES[3].to_bytes(4, "little")).hex()}

    def frame(request):
        return json.dumps([request]) + "\n"

    def reply(request):
        digest = blake2b(bytes.fromhex(request["input"]), digest_size=32,
                         person=bytes.fromhex(request["personalization"])).hexdigest()
        return [{**request, "digest": digest}]

    signed = subprocess.run([backend], input=frame(signing), capture_output=True, check=True, text=True, timeout=3)
    require(json.loads(signed.stdout) == reply(signing), "one-shot helper lost the V6 version or signing ordinal")
    command = [backend, "--history-lines"]
    # A healthy first round distinguishes a boundary failure from a broken
    # executable. A frame after the fault must not receive a digest.
    for field, value in (("version", 6), ("request", 2)):
        fault = {**history, field: value}
        result = subprocess.run(command, input=frame(history) + frame(fault) + frame(history),
                                capture_output=True, text=True, timeout=3)
        require(result.returncode == 2 and "history request outside its operational domain" in result.stderr
                and list(map(json.loads, result.stdout.splitlines())) == [reply(history)],
                f"history stream did not stop at the foreign {field}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", required=True, type=Path)
    parser.add_argument("--backend", required=True, type=Path)
    args = parser.parse_args()
    try:
        backend = args.backend.resolve(strict=True)
        check_backend_scope(backend)
        output = subprocess.run([args.worker.resolve(strict=True), backend],
                                capture_output=True, check=True, text=True, timeout=60)
        observed = validate(load_json(output.stdout))
        observed["verdicts"] = [*observed["verdicts"], "history_mmr_shared_backend_scope"]
        print(json.dumps(observed, sort_keys=True))
    except subprocess.CalledProcessError as error:
        print(f"history component exited {error.returncode}: {error.stderr.strip()}", file=sys.stderr)
        return 1
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        print(f"history component: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
