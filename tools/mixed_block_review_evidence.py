"""Bind the mixed follow-up cases to their live probes and original retained inputs."""
from __future__ import annotations

from copy import deepcopy
import os
from pathlib import Path

from historical_mixed_block_commitments import (
    H424, HISTORY_DISAGREEMENT, HISTORY_SHAPE, HISTORY_STREAMS,
    RAW_V5_REFUSALS, RECEIVED_TOO_EARLY, REVIEW_CONTEXTS,
    _context_frames, _read_frames, _strict_equal, _strict_load,
    require_note_tree_launch,
)
import mixed_block_reference as reference
from observations import canonical_hash, identity
from qualification import QualificationError, require, run_process

H422 = "configured-regtest-nu63-h422-mixed-v5-v6"
V6_CONTINUATION = "mixed-block-nu63-v6-live-continuation"
NU63_BRANCH = 0x37A5165B
PROVIDER_SCRIPT = "tools/mixed_block_history_fault_provider.py"


def _bound_file(info: dict, path: Path, label: str, *, executable: bool = False) -> Path:
    require(path.is_file() and not path.is_symlink() and info == identity(path, executable=executable),
            f"{label}: stale or foreign file identity")
    return path


def _trial(output: Path, label: str, launches: list[dict], command: list[str], extra_args: int, frames: int,
           *, root: Path | None = None, note_tree_backend: Path | None = None) -> tuple[list[dict], dict]:
    matches = [row for row in launches if row.get("label") == label]
    require(len(matches) == 1, f"{label}: missing or duplicate review execution")
    launch, = matches
    args = launch.get("command")
    width = 3 + extra_args + (2 if note_tree_backend is not None else 0)
    require(isinstance(args, list) and len(args) == width and args[:2] == command[:2],
            f"{label}: wrong review executable or scope")
    if note_tree_backend is not None:
        require_note_tree_launch(launch, note_tree_backend, label)
    if root is None:
        require(args[2] == command[2], f"{label}: wrong review BLAKE backend")
    else:
        provider = launch.get("historyProvider")
        require(isinstance(provider, dict) and set(provider) >= {"wrapper", "script", "ledger"},
                f"{label}: missing live History fault backend identity")
        wrapper = _bound_file(provider["wrapper"], Path(args[2]), label, executable=True)
        require(wrapper.parent == output and args[3] == "--continuation",
                f"{label}: provider did not run in the mixed retained session")
        _bound_file(provider["script"], root / PROVIDER_SCRIPT, label)
        ledger = Path(provider["ledger"]["path"])
        require(ledger.parent == output, f"{label}: fault ledger escaped the current output")
        _bound_file(provider["ledger"], ledger, label)
    require(launch.get("exitCode") == 0 and launch.get("timedOut") is False,
            f"{label}: review execution did not complete")
    sent = _read_frames(_bound_file(launch.get("stdin"), output / f"{label}.request.jsonl", label), label)
    seen = _read_frames(_bound_file(launch.get("stdout"), output / f"{label}.stdout.log", label), label)
    require(len(sent) == len(seen) == frames, f"{label}: review frame inventory differs")
    _strict_equal([row.get("request") for row in seen], sent, f"{label}.original-input")
    return seen, launch


def _same_source(want: dict, got: dict, label: str) -> None:
    _strict_equal({k: v for k, v in got.items() if k not in {"id", "job"}},
                  {k: v for k, v in want.items() if k not in {"id", "job"}}, f"{label}.raw-source")


def _prefix_equals(actual: str, prior: str, label: str) -> None:
    require(identity(Path(actual))["sha256"] == identity(Path(prior))["sha256"],
            f"{label}: restored a different retained prefix")


def _refused(observed: dict, reason: tuple[str, str], before: dict, scope: str, label: str) -> None:
    require((observed.get("provider"), observed.get("status"), observed.get("kind"), observed.get("code"),
             observed.get("scope")) == ("lean-staged", "refused", *reason, scope)
            and "next" not in observed and "nextSnapshot" not in observed,
            f"{label}: wrong refusal or partial installation")
    for key in ("before", "restored", "effective", "headerRule", "branch", "historyReset"):
        _strict_equal(observed.get(key), before[key], f"{label}.{key}")
    if scope == "completion":
        _strict_equal(observed.get("beforeSnapshot"), before["beforeSnapshot"], f"{label}.beforeSnapshot")
    else:
        require(not {"historyTrace", "noteTreeTrace", "beforeSnapshot"} & observed.keys(),
                f"{label}: header-only refusal claimed an installation path")


def _source_reference(observed: dict, *, reached_header: bool) -> dict:
    request = {**observed["request"], "parentHistoryRoot": observed["before"]["historyRoot"]}
    result = reference.evaluate(request)
    block = result["block"]
    require(block["parentHash"] == observed["before"]["tip"] and block["merkleRoot"] == result["transactionRoot"]
            and block["commitment"] == result["combinedCommitment"], f"{request['id']}: unrelated header prerequisite differs")
    trace = reference.expected_trace(request, result)
    require(trace[-1]["requests"][0]["stage"] == "blockCommitment", f"{request['id']}: expected modern header phase")
    _strict_equal(observed.get("trace"), trace if reached_header else trace[:-1], f"{request['id']}.primitive-prefix")
    return result


def _admission_refusal(root: Path, output: Path, label: str, launches: list[dict], command: list[str],
                       original: dict, launch: dict) -> None:
    (observed,), call = _trial(output, label, launches, command, 2, 1)
    require(observed["request"]["id"] == label, f"{label}: wrong raw admission request")
    timing = label == RECEIVED_TOO_EARLY
    code = "local-future" if timing else RAW_V5_REFUSALS[label]
    _prefix_equals(call["command"][3], launch["command"][3], label)
    _refused(observed, ("operational" if timing else "prepare", code), original, "header-component", label)
    result = _source_reference(observed, reached_header=False)
    received = int(call["command"][4])
    if timing:
        _same_source(original["request"], observed["request"], label)
        profile = root / "profiles/configured-regtest-nu63.json"
        bound = _strict_load(profile.read_text(), "configured NU6.3 profile")["consensus"]["exceptions"]["localFutureSeconds"]
        require(received + bound < result["block"]["time"] <= int(launch["command"][4]) + bound,
                f"{label}: observation does not separate the received-at boundary")
        return
    require(received == int(launch["command"][4]) and observed["branch"] == NU63_BRANCH,
            f"{label}: V5 restriction was not selected from the active NU6.3 context")
    _require_v5_orchard_witness(result, code, label)


def _require_v5_orchard_witness(result: dict, code: str, label: str) -> None:
    violating_coinbase = code == "coinbase"
    witnesses = []
    for occurrence, tx in zip(result["occurrences"], result["block"]["transactions"], strict=True):
        if occurrence["format"] != "v5" or tx.get("consensusBranchId") != NU63_BRANCH:
            continue
        pool = tx.get("orchard")
        if not (isinstance(pool, dict) and pool.get("actions")):
            continue
        inputs = tx["inputs"]
        coinbase = len(inputs) == 1 and (inputs[0]["prevHash"], inputs[0]["index"]) == ("00" * 32, 0xFFFFFFFF)
        if coinbase == violating_coinbase and (pool["valueBalance"] >= 0 if coinbase else pool["valueBalance"] < 0):
            witnesses.append(occurrence["ordinal"])
    require(len(witnesses) == 1 and (witnesses[0] == 0) == violating_coinbase,
            f"{label}: decoded V5 Orchard admission witness differs")


def _rebound_rounds(original: dict, job: int) -> list[dict]:
    return [{**step, "request": {**step["request"], "job": job},
             "replies": [{**reply, "job": job} for reply in step["replies"]]} for step in original["historyTrace"]]


def _native_failure(output: Path, label: str, launches: list[dict], command: list[str], original: dict, launch: dict,
                    note_tree_backend: Path) -> None:
    (observed,), call = _trial(output, label, launches, command, 3, 1, note_tree_backend=note_tree_backend)
    require(observed["request"]["id"] == label, f"{label}: wrong native history request")
    _same_source(original["request"], observed["request"], label)
    _prefix_equals(call["command"][3], launch["command"][3], label)
    require(call["command"][4] == launch["command"][4], f"{label}: changed receivedAt")
    shape = label == HISTORY_SHAPE
    _refused(observed, ("history", "native-history-shape" if shape else "receipt-disagreement"), original, "completion", label)
    field = "branchId" if shape else "root"
    good = _read_frames(Path(launch["command"][5]), label + ".original-receipts")
    poisoned = _read_frames(Path(call["command"][5]), label + ".poisoned-receipts")
    require(len(good) == len(poisoned) == 1 and good[0].get("command") == "finalize", f"{label}: missing finalize frame")
    only = [idx for idx, row in enumerate(good[0]["receipts"]) if row["job"]["kind"] == 9]
    require(len(only) == 1, f"{label}: redundant native history receipt not uniquely present")
    idx, = only
    expected = deepcopy(good)
    actual = poisoned[0]["receipts"][idx]["history"][field]
    require(actual != expected[0]["receipts"][idx]["history"][field]
            and (type(actual) is int and 0 <= actual < 2**32 if shape else
                 isinstance(actual, str) and len(actual) == 64 and bytes.fromhex(actual).hex() == actual),
            f"{label}: history fault did not alter exactly the targeted typed field")
    expected[0]["receipts"][idx]["history"][field] = actual
    _strict_equal(poisoned, expected, f"{label}.same-jobs-and-other-receipts")
    _source_reference(observed, reached_header=True)
    expected_history = [] if shape else _rebound_rounds(original, observed["request"]["job"])
    _strict_equal(observed.get("historyTrace"), expected_history, f"{label}.history-comparison-phase")
    _strict_equal(observed.get("noteTreeTrace"), original["noteTreeTrace"], f"{label}.note-tree-comparison-phase")


def _stream_failure(root: Path, output: Path, label: str, launches: list[dict], command: list[str],
                     original: dict, launch: dict, successor: dict, note_tree_backend: Path) -> None:
    (refused, healthy, following), call = _trial(output, label, launches, command, 7, 3, root=root,
                                                note_tree_backend=note_tree_backend)
    require([row["request"]["id"] for row in (refused, healthy, following)] ==
            [label, f"{label}-healthy", f"{label}-followup"], f"{label}: wrong continuation requests")
    args = call["command"]
    _prefix_equals(args[4], launch["command"][3], label)
    require(args[5] == launch["command"][4] and all(identity(Path(path))["sha256"] ==
            identity(Path(launch["command"][5]))["sha256"] for path in args[6:8]),
            f"{label}: stream witness changed the genuine receipts")
    phase, fault = HISTORY_STREAMS[label]
    _refused(refused, ("association", "blake-echo") if phase == 0 else ("history", "primitive-transport"),
             original, "completion", label)
    _source_reference(refused, reached_header=True)
    _same_source(original["request"], refused["request"], label)
    job = refused["request"]["job"]
    good = _rebound_rounds(original, job)
    first_failed = next(i for i, step in enumerate(good) if step["request"]["occurrence"] == phase)
    rows = _read_frames(Path(call["historyProvider"]["ledger"]["path"]), label + ".fault-ledger")
    starts = [(i, row) for i, row in enumerate(rows) if row.get("event") == "start"]
    faults = [(i, row) for i, row in enumerate(rows) if row.get("event") == "fault"]
    require(len(starts) == 2 and len(faults) == 1 and starts[0][0] == 0 and starts[0][1].get("pid") != starts[1][1].get("pid")
            and faults[0][0] + 1 == starts[1][0], f"{label}: failed stream was not retired before a healthy replacement")
    at, fault_row = faults[0]
    _strict_equal(fault_row.get("request"), good[first_failed]["request"], f"{label}.exact-failing-History-request")
    require(fault_row.get("fault") == fault, f"{label}: wrong persistent provider fault")
    failed_round = good[first_failed]
    if fault == "foreign":
        invalid = [{**failed_round["replies"][0], "job": job + 1}]
        expected_trace = [*good[:first_failed], {**failed_round, "replies": invalid}]
    else:
        invalid = "not-json" if fault == "malformed" else None
        expected_trace = good[:first_failed]
    _strict_equal(fault_row.get("invalid"), invalid, f"{label}.fault-output")
    _strict_equal(fault_row.get("queued"), None if fault == "eof" else failed_round["replies"], f"{label}.unread-tail")
    _strict_equal(refused.get("historyTrace"), expected_trace, f"{label}.exact-History-phase")
    dependent = [row for row in rows[:at] if row.get("request", {}).get("job") == job]
    _strict_equal(dependent, [{"event": "reply", "request": step["request"], "reply": step["replies"]}
                              for step in good[:first_failed]], f"{label}.no-dependent-requests")
    require(len({frame["request"]["job"] for frame in (refused, healthy, following)}) == 3,
            f"{label}: retry/successor jobs were not distinct")
    for observed, baseline in ((healthy, original), (following, successor)):
        _same_source(baseline["request"], observed["request"], label)
        _source_reference(observed, reached_header=True)
        require(observed.get("status") == "ok", f"{label}: healthy continuation failed")
        for field in ("block", "beforeSnapshot", "nextSnapshot", "next", "combined", "occurrences"):
            _strict_equal(observed.get(field), baseline[field], f"{label}.healthy-{field}")
        _strict_equal(observed.get("historyTrace"), _rebound_rounds(baseline, observed["request"]["job"]),
                      f"{label}.replacement-history")
    after = [{"event": "reply", "request": step["request"], "reply": step["replies"]}
             for row in (healthy, following) for step in row["historyTrace"]]
    _strict_equal(rows[starts[1][0]+1:], after, f"{label}.one-healthy-replacement")
    for row, fields in ((refused, ("initialRetained",)), (healthy, ("initialRetained", "installed")),
                        (following, ("consumedInstalled", "installed"))):
        equality = row.get("stateEquality", {})
        require(equality.get("scheme") == "State.fields" and all(equality.get(key) is True for key in fields),
                f"{label}: persistent state comparison is incomplete")


def require_review_contexts(root: Path, output: Path, cases: list[dict], launches: list[dict], command: list[str],
                            note_tree_backend: Path) -> None:
    require(REVIEW_CONTEXTS <= {row["id"] for row in cases}, "missing mixed critical-review case")
    for label in sorted(REVIEW_CONTEXTS):
        require(sum(row.get("label") == label for row in launches) == 1, f"{label}: missing or duplicate review execution")
    original, launch = _context_frames(output, H424, launches, command, 3, note_tree_backend=note_tree_backend)
    older, older_launch = _context_frames(output, H422, launches, command, 3, note_tree_backend=note_tree_backend)
    admitted_v5 = _source_reference(older, reached_header=True)
    require(any(occurrence["format"] == "v5" and isinstance(tx.get("orchard"), dict)
                and tx["orchard"]["actions"] and tx["orchard"]["valueBalance"] >= 0
                for occurrence, tx in zip(admitted_v5["occurrences"], admitted_v5["block"]["transactions"], strict=True)),
            "H422: missing original admitted nonempty V5 Orchard bundle")
    (_, _, successor), _ = _trial(output, V6_CONTINUATION, launches, command, 7, 3,
                                  note_tree_backend=note_tree_backend)
    _admission_refusal(root, output, RECEIVED_TOO_EARLY, launches, command, original, launch)
    for label in RAW_V5_REFUSALS:
        _admission_refusal(root, output, label, launches, command, older, older_launch)
    for label in (HISTORY_SHAPE, HISTORY_DISAGREEMENT):
        _native_failure(output, label, launches, command, original, launch, note_tree_backend)
    for label in HISTORY_STREAMS:
        _stream_failure(root, output, label, launches, command, original, launch, successor, note_tree_backend)


def challenge_context_evidence(root: Path, output: Path, cases: list[dict], launches: list[dict], command: list[str],
                               note_tree_backend: Path) -> list[dict]:
    keyed = {row["label"]: row for row in launches}
    bad = [
        ("mixed-review-missing-timing-launch", RECEIVED_TOO_EARLY, None, "missing or duplicate review execution"),
        ("mixed-review-missing-history-shape-launch", HISTORY_SHAPE, None, "missing or duplicate review execution"),
        ("mixed-review-missing-next-fault-launch", "mixed-block-v6-history-next-eof", None, "missing or duplicate review execution"),
        ("mixed-review-v5-branch-substitute", next(iter(RAW_V5_REFUSALS)), "mixed-block-nu63-v5-wrong-branch", "stale or foreign file identity"),
        ("mixed-review-stale-probe", HISTORY_DISAGREEMENT, "stale-probe", "wrong review executable"),
    ]
    results = []
    for identifier, label, replacement, diagnostic in bad:
        if replacement == "stale-probe":
            donor = keyed[label]
            forged = {**donor, "command": [str(output / "stale-executable"), *donor["command"][1:]]}
        else:
            forged = None if replacement is None else {**keyed[replacement], "label": label}
        altered = [row for row in launches if row["label"] != label or forged is not None]
        if forged is not None:
            altered = [forged if row["label"] == label else row for row in altered]
        try:
            require_review_contexts(root, output, cases, altered, command, note_tree_backend)
        except QualificationError as error:
            require(diagnostic in str(error), f"{identifier} failed at an unrelated evidence check: {error}")
            results.append({"id": identifier, "outcome": "refused", "target": label, "substitution": replacement,
                            "diagnostic": str(error), "executions": 1})
        else:
            raise QualificationError(f"{identifier}: missing, substituted, or stale review evidence was accepted")
    # Even consistently relabeling the actual decoded wrong-branch DTO cannot
    # satisfy the raw Orchard witness predicate, independently of file binding.
    donor = "mixed-block-nu63-v5-wrong-branch"
    (observed,), _ = _trial(output, donor, launches, command, 2, 1)
    decoded = reference.evaluate(observed["request"])
    for label, code in RAW_V5_REFUSALS.items():
        try:
            _require_v5_orchard_witness(decoded, code, label)
        except QualificationError as error:
            results.append({"id": f"{label}-decoded-substitution", "outcome": "refused", "target": label,
                            "substitution": donor, "diagnostic": str(error), "executions": 1})
        else:
            raise QualificationError(f"{label}: the unrelated decoded branch refusal earned Orchard credit")
    return results


def exercise_history_bypass(root: Path, output: Path, command: list[str], mutation: dict, launches: list[dict],
                            artifacts: list[dict], note_tree_backend: Path, *, retirement: bool) -> None:
    identifier = mutation["id"]
    probe = mutation["probe"]
    binary = Path(probe["path"])
    require(probe in artifacts and binary.is_relative_to(output / "mixed-mutations" / identifier),
            f"{identifier}: no isolated compiled replacement probe")
    _bound_file(probe, binary, identifier, executable=True)
    label = "mixed-block-v6-history-next-eof" if retirement else HISTORY_DISAGREEMENT
    original, call = _trial(output, label, launches, command, 7 if retirement else 3, 3 if retirement else 1,
                            root=root if retirement else None, note_tree_backend=note_tree_backend)
    argv = [str(binary), *call["command"][1:]]
    query = Path(call["stdin"]["path"])
    ledger = output / f"{identifier}.fault-ledger.jsonl"
    env = os.environ | {"ZPOON_MIXED_HISTORY_LEDGER": str(ledger)} if retirement else None
    _, stdout, code = run_process(root, output, identifier, argv, launches, timeout=120, stdin=query,
                                  check=not retirement, env=env)
    observed = _read_frames(Path(stdout), identifier)
    bound = launches[-1]
    bound["noteTreeBackend"] = call["noteTreeBackend"]
    require_note_tree_launch(bound, note_tree_backend, identifier)
    require(bound.get("stdin") == call.get("stdin") and not bound["timedOut"], f"{identifier}: mutated a different invocation")
    if retirement:
        require(code != 0 and len(observed) == 2, f"{identifier}: did not stop at the real healthy retry")
        first, retry = observed
        _strict_equal(first, original[0], f"{identifier}.first-rejection")
        _strict_equal(retry.get("request"), original[1]["request"], f"{identifier}.same-healthy-input")
        require((retry.get("status"), retry.get("kind"), retry.get("code")) == ("refused", "history", "primitive-transport")
                and retry.get("beforeSnapshot") == first["beforeSnapshot"] and "nextSnapshot" not in retry,
                f"{identifier}: the healthy retry did not encounter the unreplaced bad stream")
        rows = _read_frames(ledger, identifier + ".ledger")
        require([row["event"] for row in rows].count("start") == 1 and rows[-1].get("fault") == "eof",
                f"{identifier}: mutant did not retain the single live EOF provider")
        bound["historyProvider"] = {**call["historyProvider"], "ledger": identity(ledger)}
        artifacts.append(bound["historyProvider"]["ledger"])
    else:
        accepted, = observed
        genuine, _ = _context_frames(output, H424, launches, command, 3, note_tree_backend=note_tree_backend)
        _source_reference(accepted, reached_header=True)
        _same_source(genuine["request"], accepted["request"], identifier)
        require(accepted.get("status") == "ok" and accepted.get("scope") == "completion"
                and accepted.get("request") == original[0]["request"], f"{identifier}: bypass did not accept the same poisoned input")
        for field in ("block", "beforeSnapshot", "nextSnapshot", "next", "combined", "occurrences"):
            _strict_equal(accepted.get(field), genuine[field], f"{identifier}.installed-{field}")
        _strict_equal(accepted.get("historyTrace"), original[0]["historyTrace"], f"{identifier}.same-computation")
        _strict_equal(accepted.get("noteTreeTrace"), original[0]["noteTreeTrace"], f"{identifier}.same-note-computation")
    _bound_file(probe, binary, identifier, executable=True)
    artifacts.extend((bound["stdout"], bound["stderr"]))
    mutation.update(outcome="semantic-mismatch", executions=1,
                    genuineAfterPath={"input": call["stdin"], "intact": canonical_hash(original),
                                      "mutant": canonical_hash(observed), "stdout": bound["stdout"]})
