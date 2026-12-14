#!/usr/bin/env python3
"""Bounded NU8 controls against the real historical-canopy-reference protocol.

The corpus is an external, immutable NU7 capture. No block at or above the
configured cutoff is loaded. Pre-Canopy blocks are checkpoint-admitted; later
blocks are semantically verified and committed by the native adapter.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import selectors
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
MANIFEST_SHA256 = "a77127703ae86b6938835893967de62a5ea9058ca84bb77cc5a4e8c7f16e5842"
INDEX_SHA256 = "f4acad296ec1812158b6421c61854ced08553f3568d0b8ccef3e7d9ecc8cac2b"
MANIFEST_SHA_PROFILE = "f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e"
SOURCE_PIN = "534549fe6b4c851b4785515fd03380cbea9e1a23"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def checked_inputs(corpus, profile):
    manifest_raw = (corpus / "manifest.json").read_bytes()
    require(digest(manifest_raw) == MANIFEST_SHA256, "corpus manifest is not the pinned original")
    manifest = json.loads(manifest_raw)
    index = (corpus / "prefix.index.jsonl").read_bytes()
    require(digest(index) == INDEX_SHA256 and manifest["indexSha256"] == INDEX_SHA256,
            "corpus index is not the pinned original")
    require(manifest["profileSha256"] == MANIFEST_SHA_PROFILE and manifest["sourcePin"] == SOURCE_PIN,
            "corpus manifest binding differs")
    rows = [json.loads(line) for line in index.splitlines()[:482]]
    require(len(rows) == 482 and [row["height"] for row in rows] == list(range(482)),
            "corpus must contain the original contiguous H0..481")
    base_bytes = (ROOT / "profiles/configured-regtest-nu7.json").read_bytes()
    require(digest(base_bytes) == MANIFEST_SHA_PROFILE, "original profile hash differs")
    base = json.loads(base_bytes)
    configured = json.loads(profile.read_bytes())
    expected = json.loads(base_bytes)
    expected["profileId"] = "configured-regtest-nu7-nu8-scheduled"
    expected["consensus"]["activations"]["nu8"] = 482
    require(configured == expected, "profile must differ from pinned original only by profileId and nu8=482")
    require(configured["consensus"]["activations"]["canopy"] == 106, "unexpected Canopy")
    return rows, base


def block(corpus, row):
    path = (corpus / row["path"]).resolve()
    require(path.is_relative_to(corpus.resolve()), "corpus row escapes corpus root")
    raw = path.read_bytes()
    require(digest(raw) == row["rawSha256"], f"H{row['height']} raw digest mismatch")
    return raw


class Native:
    def __init__(self, binary, corpus, profile, directory, rows):
        directory.mkdir()
        self.directory = directory
        self.log = (directory / "stderr.log").open("wb")
        args = [str(binary), "--profile", str(profile), "--prefix-index", str(corpus / "prefix.index.jsonl"),
                "--corpus-root", str(corpus), "--lookahead-root", str(corpus),
                "--state-dir", str(directory / "state"), "--evidence-dir", str(directory / "evidence"),
                "--parent-height", "105"]
        self.transcript = (directory / "session.jsonl").open("wb")
        self.transcript.write(canonical({"event": "start", "argv": args,
                                         "binarySha256": file_digest(binary)}) + b"\n")
        self.proc = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.log, bufsize=0)
        self.buffer = bytearray()
        self.selector = selectors.DefaultSelector()
        self.selector.register(self.proc.stdout, selectors.EVENT_READ)
        try:
            hello = self.request("hello")
            require(hello.get("outcome") == "ok" and hello.get("profileSha256") == file_digest(profile)
                    and hello.get("sourcePin") == SOURCE_PIN
                    and hello.get("parent") == {"height": 105, "hash": rows[105]["blockHash"]},
                    f"native initialization failed: {hello}")
        except BaseException:
            self.proc.kill()
            self.proc.wait()
            self.selector.close()
            self.proc.stdin.close()
            self.proc.stdout.close()
            self.log.close()
            self.transcript.close()
            raise
        self.hello = hello

    def send(self, command, **fields):
        frame = canonical({"schemaVersion": 2, "command": command, **fields})
        self.transcript.write(canonical({"event": "request", "frame": frame.decode()}) + b"\n")
        self.proc.stdin.write(frame + b"\n")

    def receive(self):
        deadline = time.monotonic() + 240
        while b"\n" not in self.buffer:
            remaining = deadline - time.monotonic()
            require(remaining > 0 and self.selector.select(remaining), "native response timed out")
            data = os.read(self.proc.stdout.fileno(), 65536)
            require(bool(data), f"native process ended unexpectedly ({self.proc.poll()}); see {self.directory / 'stderr.log'}")
            self.buffer.extend(data)
        line, _, rest = self.buffer.partition(b"\n")
        self.buffer = bytearray(rest)
        self.transcript.write(canonical({"event": "response", "frame": line.decode()}) + b"\n")
        result = json.loads(line)
        require(result.get("schemaVersion") == 2, "invalid native response schema")
        return result

    def request(self, command, **fields):
        self.send(command, **fields)
        return self.receive()

    def validate(self, raw, commit=True):
        return self.request("validate", rawBlock=raw, commit=commit)

    def snapshot(self):
        self.send("snapshot")
        begin = self.receive()
        require(begin.get("outcome") == "snapshot_begin", f"snapshot failed: {begin}")
        pages, ordinals, counts = [], {}, {}
        while True:
            frame = self.receive()
            if frame.get("outcome") == "snapshot_end":
                require(all(counts.get(k, 0) == v for k, v in frame["counts"].items()),
                        "snapshot counts disagree with pages")
                return {"begin": begin, "pagesSha256": digest(canonical(pages)),
                        "pageIdentities": [{"component": p["component"], "ordinal": p["ordinal"],
                                            "count": len(p["entries"]), "sha256": digest(canonical(p))}
                                           for p in pages], "end": frame}
            require(frame.get("outcome") == "snapshot_page", f"invalid snapshot frame: {frame}")
            component, ordinal, entries = frame["component"], frame["ordinal"], frame["entries"]
            require(isinstance(entries, list) and ordinal == ordinals.get(component, 0), "invalid snapshot pagination")
            ordinals[component] = ordinal + 1
            counts[component] = counts.get(component, 0) + len(entries)
            pages.append(frame)

    def files(self):
        candidate_dir = self.directory / "state/candidates"
        return {str(p.relative_to(candidate_dir)): digest(p.read_bytes())
                for p in sorted(candidate_dir.rglob("*")) if p.is_file()}

    def close(self):
        try:
            require(self.proc.poll() is None, "native exited before close")
            response = self.request("close")
            require(response.get("outcome") == "closed", f"native close failed: {response}")
            code = self.proc.wait(timeout=30)
            require(not self.buffer and not self.proc.stdout.read(1), "unexpected output after native close")
            self.transcript.write(canonical({"event": "exit", "code": code}) + b"\n")
            require(code == 0, "native exited unsuccessfully")
        finally:
            if self.proc.poll() is None:
                self.proc.kill()
                self.proc.wait()
            self.selector.close()
            self.proc.stdin.close()
            self.proc.stdout.close()
            self.log.close()
            self.transcript.close()


def accepted(native, corpus, row):
    response = native.validate(block(corpus, row).hex())
    expected = {"schemaVersion": 2, "outcome": "accepted", "stage": "commit", "reasonCode": "ok",
                "height": row["height"], "blockHash": row["blockHash"]}
    require(response == expected, f"H{row['height']} not accepted: {response}")
    return response


def run_control(binary, corpus, profile, directory, rows, mutant=False):
    native = Native(binary, corpus, profile, directory, rows)
    try:
        first = accepted(native, corpus, rows[106])
        last = first
        for row in rows[107:482]:
            last = accepted(native, corpus, row)
        before = native.snapshot()
        require(before["begin"]["state"]["height"] == 481 and
                before["begin"]["state"]["tip"] == rows[481]["blockHash"], "snapshot is not H481")
        files = native.files()
        require(len(files) == len(rows[106:]), "candidate persistence does not match verified continuation")
        observations = []
        cases = [("old-claimed-481", block(corpus, rows[481]).hex()),
                 ("malformed-hex", "zz"), ("malformed-bytes", "00"),
                 ("old-claimed-481-repeat", block(corpus, rows[481]).hex())]
        for case, raw in cases:
            response = native.validate(raw)
            if mutant:
                if case == "malformed-hex":
                    require(response.get("outcome") == "rejected" and response.get("stage") == "parse"
                            and response.get("reasonCode") == "invalid_raw", f"mutant did not reach hex parsing: {response}")
                elif case == "malformed-bytes":
                    require(response.get("outcome") == "rejected" and response.get("reasonCode") == "zebra_rejected"
                            and "deserializing raw block" in response.get("reason", ""),
                            f"mutant did not reach block parsing: {response}")
                else:
                    require(response.get("outcome") == "rejected" and response.get("reasonCode") == "zebra_rejected"
                            and "height 481 is not the next canonical height 482" in response.get("reason", ""),
                            f"mutant did not process old claimed height: {response}")
            else:
                require(response == {"schemaVersion": 2, "outcome": "unsupported", "stage": "capability",
                                     "reasonCode": "nu8", "height": 482}, f"missing NU8 refusal: {response}")
            after_files = native.files()
            after = native.snapshot()
            require(after_files == files, f"candidate persistence changed after {case}")
            require(after == before, f"canonical snapshot changed after {case}")
            observations.append({"case": case, "response": response,
                                 "snapshotSha256": digest(canonical(after)),
                                 "candidateFilesSha256": digest(canonical(after_files)),
                                 "newCandidateAttempts": len(after_files) - len(files)})
        return {"hello": native.hello, "firstAccepted": first, "lastAccepted": last,
                "acceptedRange": [106, 481], "observations": observations,
                "snapshotSha256": digest(canonical(before)),
                "snapshot": before, "candidateFilesSha256": digest(canonical(files)),
                "candidateFileCount": len(files)}
    finally:
        native.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--corpus", type=Path, required=True)
    parser.add_argument("--profile", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--mutant-binary", type=Path)
    args = parser.parse_args()
    binary, corpus, profile, output = (p.resolve() for p in (args.binary, args.corpus, args.profile, args.output))
    require(not output.is_relative_to(corpus), "output must not be inside the immutable corpus")
    rows, base = checked_inputs(corpus, profile)
    output.mkdir(parents=True, exist_ok=False)
    null_profile = output / "configured-nu8-null.json"
    base["profileId"] = "configured-regtest-nu7-nu8-null"
    base["consensus"]["activations"]["nu8"] = None
    null_profile.write_bytes(json.dumps(base, indent=2, sort_keys=True).encode() + b"\n")
    positive = Native(binary, corpus, null_profile, output / "null-positive", rows)
    try:
        null_accepted = accepted(positive, corpus, rows[106])
        null_snapshot = positive.snapshot()
        require(null_snapshot["begin"]["state"]["height"] == 106, "null positive did not commit")
    finally:
        positive.close()
    baseline = run_control(binary, corpus, profile, output / "scheduled", rows)
    report = {"schemaVersion": 2,
              "scope": "historical-canopy-reference validate; H0..105 original checkpoint admission, H106..481 semantic commits; not projected runner or NU8 consensus",
              "candidateDispatchEvidence": "every verifier dispatch is preceded by a distinct attempt file",
              "sourcePin": SOURCE_PIN, "corpusIndexSha256": INDEX_SHA256,
              "profileSha256": digest(profile.read_bytes()), "nullProfileSha256": digest(null_profile.read_bytes()),
              "binarySha256": file_digest(binary), "nullPositive": null_accepted,
              "nullSnapshot": null_snapshot, "scheduled": baseline}
    if args.mutant_binary:
        mutant = args.mutant_binary.resolve()
        report["mutantBinarySha256"] = file_digest(mutant)
        report["mutant"] = run_control(mutant, corpus, profile, output / "mutant", rows, mutant=True)
    (output / "native-controls.json").write_bytes(json.dumps(report, indent=2, sort_keys=True).encode() + b"\n")


if __name__ == "__main__":
    main()
