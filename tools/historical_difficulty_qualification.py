"""Bind independent difficulty vectors to the compiled Lean and Zebra observers."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
from typing import Any, Callable

from historical_difficulty_vectors import (
    canonical_lean_fixture,
    fixture_inventory_payload,
    lean_vectors,
    observer_command,
    validate_observations,
    write_request,
)
from observations import canonical_hash, identity


FAMILY = "semantics-exact-difficulty-vectors"
DRIVER = "historical_difficulty_vector_driver"
H102 = "short-window-h102-discrepancy"
H103 = "short-window-h103-agreement"


def require(condition: bool, detail: str) -> None:
    if not condition:
        raise ValueError(detail)


def _load(path: Path) -> dict[str, Any]:
    def unique(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate JSON key {key!r}: {path}")
            result[key] = value
        return result

    value = json.loads(path.read_bytes(), object_pairs_hook=unique)
    require(isinstance(value, dict), f"JSON object required: {path}")
    return value


def _write_json(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, sort_keys=True, separators=(",", ":"))
        stream.write("\n")


def _run(work: Path, name: str, argv: tuple[str, ...]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    invocation, stdout, stderr = (work / f"{name}.argv.json", work / f"{name}.json", work / f"{name}.stderr")
    _write_json(invocation, {"argv": list(argv)})
    with stdout.open("xb") as out, stderr.open("xb") as err:
        status = subprocess.run(argv, stdin=subprocess.DEVNULL, stdout=out, stderr=err, timeout=120, check=False)
    require(status.returncode == 0, f"{name} exited {status.returncode}; see {stderr}")
    return _load(stdout), [identity(path) for path in (invocation, stdout, stderr)]


def _validate_lean(report: dict[str, Any], vectors: tuple[dict[str, Any], ...]) -> list[dict[str, Any]]:
    require(report.get("schemaVersion") == 1 and set(report) == {"schemaVersion", "observations"},
            "Lean difficulty observer report has the wrong schema")
    observations = report.get("observations")
    require(isinstance(observations, list), "Lean difficulty observer observations are not a list")
    expected_ids = [vector["id"] for vector in vectors]
    observed_ids = [row.get("id") for row in observations if isinstance(row, dict)]
    require(len(observed_ids) == len(observations) and observed_ids == expected_ids
            and len(set(observed_ids)) == len(observed_ids),
            "Lean difficulty observer has duplicate, omitted, reordered, or unknown rows")
    rows = []
    for vector, observation in zip(vectors, observations, strict=True):
        require(set(observation) == {"id", "expectedBits"}
                and observation["id"] == vector["id"]
                and type(observation["expectedBits"]) is int
                and observation["expectedBits"] == vector["expectedSourceBits"],
                f"{vector['id']}: Lean expectedBitsAt differs from independent source prediction")
        rows.append({"id": vector["id"], "scope": vector["consensus"]["scope"],
                     "parentHeight": vector["parentHeight"], "candidateTime": vector["candidateTime"],
                     "expectedSourceBits": vector["expectedSourceBits"],
                     "expectedNativeBits": vector["expectedNativeBits"],
                     "leanExpectedBits": observation["expectedBits"],
                     "nativeAgreement": vector["nativeAgreement"]})
    return rows


def _validate_disagreement(rows: list[dict[str, Any]]) -> None:
    for row in rows:
        require(row["nativeAgreement"] == (row["expectedSourceBits"] == row["expectedNativeBits"]),
                f"{row['id']}: native agreement flag masks its literal expected bits")
    disagreement = [row for row in rows if not row["nativeAgreement"]]
    require([row["id"] for row in disagreement] == [H102]
            and disagreement[0]["scope"] == "configured-testnet",
            "configured H102 native/source difficulty discrepancy is absent or no longer isolated")
    h103 = [row for row in rows if row["id"] == H103]
    require(len(h103) == 1 and h103[0]["scope"] == "configured-testnet" and h103[0]["nativeAgreement"],
            "configured H103 native/source difficulty agreement is absent")


def _row_controls(report: dict[str, Any], bits_field: str, validate: Callable[[dict[str, Any]], object],
                  observer: str) -> list[dict[str, str]]:
    observations = report.get("observations")
    require(isinstance(observations, list) and observations and all(isinstance(row, dict) for row in observations),
            f"{observer} difficulty observer has no rows to control")
    unknown = [*observations]
    unknown[0] = {**unknown[0], "id": "unknown-difficulty-vector"}
    wrong = [*observations]
    wrong[0] = {**wrong[0], bits_field: wrong[0][bits_field] + 1}
    candidates = {
        "duplicate-row": {**report, "observations": [*observations, observations[0]]},
        "omitted-row": {**report, "observations": observations[1:]},
        "unknown-row": {**report, "observations": unknown},
        "wrong-row": {**report, "observations": wrong},
    }
    controls = []
    for name, candidate in candidates.items():
        try:
            validate(candidate)
        except (KeyError, TypeError, ValueError) as error:
            controls.append({"id": name, "outcome": "behavioral-kill", "diagnostic": str(error)})
        else:
            raise ValueError(f"difficulty qualification credited a {name} {observer} observation")
    return controls

def _native_context_controls(report: dict[str, Any],
                             validate: Callable[[dict[str, Any]], object]) -> list[dict[str, str]]:
    """Prove the ordinary native consumer rejects copied context relabelling."""
    observations = report.get("observations")
    require(isinstance(observations, list) and observations and type(observations[0]) is dict,
            "Zebra difficulty observer has no first row to control")
    first = observations[0]
    relabelled = {
        **first,
        "selector": {"kind": "public", "network": "regtest"},
        "selectorType": "public-regtest",
        "network": "Regtest",
        "networkSemantics": "regtest",
    }
    without_implementation = dict(report)
    del without_implementation["implementation"]
    candidates = {
        "wrong-candidate-height": {
            **report, "observations": [{**first, "candidateHeight": 1}, *observations[1:]]},
        "relabeled-network": {
            **report, "observations": [relabelled, *observations[1:]]},
        "omitted-implementation": without_implementation,
        "wrong-bits-rendering": {
            **report, "observations": [{**first, "bitsHex": "0x00000000"}, *observations[1:]]},
        "boolean-candidate-height": {
            **report, "observations": [{**first, "candidateHeight": True}, *observations[1:]]},
        "float-candidate-time": {
            **report, "observations": [{**first, "candidateTime": float(first["candidateTime"])},
                                       *observations[1:]]},
    }
    controls = []
    for name, candidate in candidates.items():
        try:
            validate(candidate)
        except (KeyError, TypeError, ValueError) as error:
            controls.append({"id": name, "outcome": "behavioral-kill", "diagnostic": str(error)})
        else:
            raise ValueError(f"difficulty qualification credited a {name} Zebra observation")
    return controls


def qualify_difficulty_vectors(work: Path, lean: Path, zebra: Path) -> tuple[dict[str, int], dict[str, Any], list[dict], list[dict], list[dict]]:
    """Run the same independently constructed rows through Lean and pinned Zebra."""
    work.mkdir()
    vectors = tuple(lean_vectors())
    require(vectors and all(isinstance(vector, dict) for vector in vectors), "difficulty vector source is empty or malformed")
    ids = [vector.get("id") for vector in vectors]
    require(all(isinstance(identifier, str) for identifier in ids) and len(set(ids)) == len(ids),
            "difficulty vector source has duplicate or unnamed rows")
    lean_fixture = work / "lean-vectors.json"
    with lean_fixture.open("xb") as stream:
        stream.write(canonical_lean_fixture())
    lean_input = identity(lean_fixture)
    native_request = work / "native-vectors.json"
    request_sha256 = write_request(native_request)
    native_input = identity(native_request)
    require(native_input["sha256"] == request_sha256, "native vector request hash differs from its generator receipt")

    lean_report, lean_evidence = _run(work, "lean", (str(lean), str(lean_fixture)))
    native_report, native_evidence = _run(work, "zebra", observer_command(zebra, native_request))
    validate_observations(native_report)
    rows = _validate_lean(lean_report, vectors)
    lean_controls = _row_controls(lean_report, "expectedBits", lambda report: _validate_lean(report, vectors), "Lean")
    native_controls = [
        *_row_controls(native_report, "bits", validate_observations, "Zebra"),
        *_native_context_controls(native_report, validate_observations),
    ]
    _validate_disagreement(rows)

    inventory = fixture_inventory_payload(lean_input["sha256"], native_input["sha256"])
    receipt = work / "difficulty-comparison.json"
    _write_json(receipt, {
        "schemaVersion": 1,
        "inventorySha256": canonical_hash(inventory),
        "fixtureInventory": inventory,
        "family": FAMILY,
        "leanFixture": lean_input,
        "nativeRequest": native_input,
        "nativeRequestSha256": request_sha256,
        "lean": {"report": lean_report, "rows": rows},
        "zebra": {"report": native_report},
        "configuredDisagreement": next(row for row in rows if row["id"] == H102),
        "configuredAgreement": next(row for row in rows if row["id"] == H103),
        "leanControls": lean_controls,
        "nativeControls": native_controls,
    })
    inputs = [identity(Path(__file__)), identity(Path(__file__).with_name("historical_difficulty_vectors.py")),
              lean_input, native_input]
    evidence = [*lean_evidence, *native_evidence, identity(receipt)]
    binaries = [identity(lean, executable=True), identity(zebra, executable=True)]
    return {FAMILY: len(rows)}, _load(receipt), evidence, inputs, binaries


def main(argv: list[str]) -> int:
    if len(argv) != 3:
        print("usage: historical_difficulty_qualification.py WORK LEAN ZEBRA", file=sys.stderr)
        return 2
    families, receipt, _, _, _ = qualify_difficulty_vectors(Path(argv[0]), Path(argv[1]), Path(argv[2]))
    print(json.dumps({"families": families, "receipt": receipt}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
