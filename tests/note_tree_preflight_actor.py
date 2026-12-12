#!/usr/bin/env python3
"""Exercise supplied-cache failures and healthy retries on the maintained staged actor.

Usage: python3 tests/note_tree_preflight_actor.py ARCHIVE PROBE SHA_BATCH BLAKE_BATCH NOTE_NATIVE [--output DIRECTORY]
The retained H424 prefix, candidate, receipts and successor are read unchanged from
the reviewed archive; supplied corruptions are explicitly not historical states.
"""
import argparse
from contextlib import ExitStack
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile

import tempfile
SHA256 = "484ed021acf3e9fa842cae0292c3eede7645141a9783ee372f21ad6a17317f46"
BASE = "mixed-v1-v6-block-commitments/runtime/"
CASE = "configured-regtest-nu63-h424-dual-v6-orchard-ironwood"
SESSION = "mixed-block-note-continuation-frontier-disagreement"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("probe", type=Path)
    parser.add_argument("sha_batch", type=Path)
    parser.add_argument("blake_batch", type=Path)
    parser.add_argument("note_native", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    archive_path = args.archive.resolve(strict=True)
    probe, sha, blake, native = (str(p.resolve(strict=True)) for p in
                                 (args.probe, args.sha_batch, args.blake_batch, args.note_native))
    with archive_path.open("rb") as stream:
        assert hashlib.file_digest(stream, "sha256").hexdigest() == SHA256
    with tarfile.open(archive_path) as archive:
        def contents(name):
            return archive.extractfile(BASE + name).read()
        exercise(contents, probe, sha, blake, native, args.output)


def exercise(contents, probe, sha, blake, native, output):
    """Run the same actor assertions on archived or freshly staged H424 inputs."""
    with ExitStack() as stack:
        if output is None:
            directory = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        else:
            directory = output.resolve()
            directory.mkdir(parents=True, exist_ok=True)
            if any(directory.iterdir()):
                raise ValueError(f"output directory is not empty: {directory}")
        def materialize(name):
            path = directory / name
            path.write_bytes(contents(name))
            return str(path)

        prefix = materialize(CASE + ".prefix.jsonl")
        final = materialize(CASE + ".finalize.jsonl")
        successor = materialize(SESSION + "-successor.finalize.jsonl")
        requests = contents(SESSION + ".request.jsonl")
        original = json.loads(contents(CASE + ".response.json"))
        before = original["beforeSnapshot"]
        first = json.loads(contents(CASE + ".expected.json"))["reference"]["block"]["time"]
        next_time = json.loads(contents(SESSION + "-successor.expected.json"))["reference"]["block"]["time"]
        for pool in ("orchard", "ironwood"):
            for fault in ("large", "small", "malformed", "full", "last-slots"):
                command = [probe, sha, blake, f"--supplied-{pool}-{fault}", prefix, str(first),
                           final, final, str(next_time), successor, "--note-tree", native]
                label = f"{pool}-{fault}"
                request_path = directory / f"{label}.request.jsonl"
                request_path.write_bytes(requests)
                result = subprocess.run(command, input=requests, stdout=subprocess.PIPE,
                                        stderr=subprocess.PIPE, timeout=120)
                (directory / f"{label}.command.json").write_text(json.dumps({
                    "argv": command, "stdin": str(request_path), "returncode": result.returncode
                }, indent=2) + "\n")
                (directory / f"{label}.stdout.jsonl").write_bytes(result.stdout)
                (directory / f"{label}.stderr.log").write_bytes(result.stderr)
                result.check_returncode()
                rows = [json.loads(line) for line in result.stdout.splitlines()]
                assert len(rows) == 3
                poison, healthy, following = rows
                assert poison["status"] == "refused"
                if fault in ("large", "small", "malformed"):
                    assert poison["kind"] == "note-tree"
                    assert poison["code"] == ("parent-encoding" if fault == "malformed" else "parent-count")
                    assert pool in poison["completionDetail"]
                    assert poison["stateEquality"]["pureRawRefusal"] is True
                    assert healthy["stateEquality"]["pureRawPrepared"] is True
                    assert poison["noteTreeTrace"] == [] and poison["historyTrace"] == []
                elif fault == "full":
                    assert poison["stateEquality"]["pureRawRefusal"] is True
                    assert healthy["stateEquality"]["pureRawPrepared"] is True
                    assert poison["completionDetail"] == "amount"
                    assert (poison["kind"], poison["code"]) == ("prepare", "historical-guard")
                    assert poison["noteTreeTrace"] == [] and poison["historyTrace"] == []
                else:
                    # The count leaves exactly enough positions for this candidate.
                    # The cached append receipt still names the old frontier:
                    # admission succeeds but the job cannot be associated.
                    assert poison["stateEquality"]["pureRawAdmission"] is True
                    assert healthy["stateEquality"]["pureRawPrepared"] is True
                    assert (poison["kind"], poison["code"]) == ("provider", "receipt-association")
                assert poison["stateEquality"]["initialRetained"] is True
                assert healthy["status"] == "ok" and healthy["beforeSnapshot"] == before
                assert healthy["stateEquality"]["initialRetained"] is True
                assert healthy["stateEquality"]["installed"] is True
                assert following["status"] == "ok"
                assert following["stateEquality"]["consumedInstalled"] is True
                assert following["stateEquality"]["installed"] is True
                print(f"{pool}/{fault}: {poison['kind']}/{poison['code']}, retained state, healthy install and successor")


if __name__ == "__main__":
    main()
