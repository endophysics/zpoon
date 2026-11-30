"""Execute independent literal envelope cases against the production selector."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from observations import identity
from qualification import QualificationError, require, run_process

TARGET = "envelope_dispatch_probe"


def compare(rows: list[dict], actual: list[dict]) -> list[dict]:
    ordered_ids = [row["id"] for row in rows]
    require(rows and len(set(ordered_ids)) == len(rows), "empty or duplicate dispatch case IDs")
    require(isinstance(actual, list) and all(isinstance(row, dict) and isinstance(row.get("id"), str)
                                             for row in actual), "invalid dispatch result records")
    by_id = {row["id"]: row for row in actual}
    require(len(by_id) == len(actual), "duplicate dispatch result IDs")
    missing, unexpected = set(ordered_ids) - by_id.keys(), by_id.keys() - set(ordered_ids)
    require(not missing and not unexpected,
            f"dispatch result IDs differ: missing={sorted(missing)}, unexpected={sorted(unexpected)}")

    checked = []
    for row in rows:
        identifier = row["id"]
        data = bytes.fromhex(row["envelopeHex"])
        expected = {"id": identifier, "classification": row["expected"]}
        if row["expected"] not in {"version-truncated", "group-truncated"}:
            # Independently interpret only the literal discriminators. Classification comes from the case.
            width = 8 if data[3] & 0x80 else 4
            expected.update(originalWord=int.from_bytes(data[:4], "little"), consumed=width,
                            groupId=int.from_bytes(data[4:8], "little") if width == 8 else None)
        observed = by_id[identifier]
        require(observed == expected, f"{identifier}: dispatch observation differs from independent expectation")
        checked.append({"inputHex": row["envelopeHex"], "inputSha256": hashlib.sha256(data).hexdigest(),
                        "expected": expected, "actual": observed})
    return checked


def run(root: Path, output: Path, rows: list[dict], cases: list[dict]) -> tuple[dict, list[dict]]:
    request = output / "envelope-dispatch-inputs.json"
    with request.open("x", encoding="utf-8") as stream:
        json.dump([{"id": row["id"], "envelopeBytes": list(bytes.fromhex(row["envelopeHex"]))}
                   for row in rows], stream)
        stream.write("\n")
    executable = identity(root / "lean/.lake/build/bin" / TARGET, executable=True)
    _, stdout, _ = run_process(root, output, "envelope-dispatch", [executable["path"]], cases,
                               timeout=15, stdin=request)
    actual = json.loads(Path(stdout).read_text(encoding="utf-8"))
    checked = compare(rows, actual)
    require(identity(Path(executable["path"])) == executable, "dispatch executable changed during execution")

    v3 = next(row for row in rows if row["id"] == "flagged-v3")
    controls = []
    for name, selected, results, expected_error in (
        ("classification-mismatch", [{**v3, "expected": "unsupported"} if row is v3 else row for row in rows],
         actual, "flagged-v3: dispatch observation differs"),
        ("omitted-result", rows, [row for row in actual if row["id"] != v3["id"]],
         "missing=['flagged-v3']"),
    ):
        try:
            compare(selected, results)
        except QualificationError as error:
            require(expected_error in str(error), f"{name}: unrelated rejection: {error}")
            controls.append({"id": name, "caseId": v3["id"], "diagnostic": str(error)})
        else:
            raise QualificationError(f"dispatch comparison accepted {name}")
    invocation = cases[-1]
    artifacts = [invocation[key] for key in ("stdin", "stdout", "stderr")]
    return {"executable": executable, "invocation": invocation, "rows": checked, "controls": controls}, artifacts
