"""One genesis-derived raw mixed actor and its independent shielded history audit."""
from copy import deepcopy
from functools import lru_cache
from pathlib import Path

from historical_capture import SessionCapture, records
from historical_mixed_block_commitments import check_note_trace, note_tree_args
from historical_note_tree_reference import DEPTH, EMPTY_VECTOR_LE, NativeCompression, PerfectTree, read_node
from mixed_block_context import (
    _assert_note_installation, _assert_source_trace, _assert_trace, _bound, _dump, _dump_lines,
    _hex32, _policy, _raw, _request, _rows, _state_view, _strict_equal,
)
from mixed_block_reference import evaluate, expected_trace
from observations import canonical_hash, identity
from orchard_action_reference import match_receipts, read_block
from qualification import QualificationError, require, run_process
from shielded_history_evidence import _append_receipt_events, active_geometry, compare_cut
from shielded_history_reference import History, POOLS
from utxo_provenance_reference import replay_original

FAMILY = "mixed-block-full-checked-shielded-history"
ORCHARD_ACTIVATION_WITNESS = 108
CHECKPOINTS = {
    0: "checked-shielded-genesis",
    ORCHARD_ACTIVATION_WITNESS - 1: "checked-shielded-orchard-parent",
    ORCHARD_ACTIVATION_WITNESS: "checked-shielded-orchard-activation",
    412: "checked-shielded-fixed-v5-coinbase",
    413: "checked-shielded-multiple-orchard",
    415: "checked-shielded-zero-balance",
    419: "checked-shielded-ironwood-parent",
    420: "checked-shielded-ironwood-activation",
    422: "checked-shielded-v5-after-activation",
    424: "checked-shielded-mixed-replacement",
    425: "checked-shielded-live-successor",
    480: "checked-shielded-nu7-reset",
    481: "checked-shielded-nu7-successor",
}
REFUSAL = "checked-shielded-live-refusal"
COVERAGE = "checked-shielded-full-route"
CONTROLS = ("checked-shielded-omitted-transition", "checked-shielded-compatibility-substitution",
            "checked-shielded-fabricated-success", "checked-shielded-foreign-occurrence",
            "checked-shielded-dormant-case-substitution", "checked-shielded-duplicate-transition")
CASE_IDS = frozenset(CHECKPOINTS.values()) | {REFUSAL, COVERAGE, *CONTROLS}


def _require_fresh_refusal_actions(parent, bundles, label):
    """Witness at least one new wire-order nullifier in each owning pool."""
    for pool in POOLS:
        require(any(bytes.fromhex(action["nullifier"]) not in parent.pools[pool].nullifiers
                    for bundle in bundles if bundle.observation["pool"] == pool
                    for action in bundle.observation["actions"]),
                f"{label}: poison lacks fresh {pool} Actions")


def _attempts(stage, source):
    attempts = []
    for height in range(1, max(CHECKPOINTS) + 1):
        _, prepared, _, finalized, _, _ = stage.transitions[height]
        raw = source.blocks[height].raw
        require(raw is not None, f"checked history H{height}: original bytes are absent")
        received = prepared.get("receivedAt")
        require(type(received) is int and 0 <= received < 2**64, f"checked history H{height}: invalid received time")
        if height == 424:
            poisoned = deepcopy(finalized)
            target, = [r for r in poisoned["receipts"] if r["job"]["kind"] == 13]
            commitment = _hex32(target["blockCommitment"], "checked history combined receipt")
            target["blockCommitment"] = ("1" if commitment[0] == "0" else "0") + commitment[1:]
            request = _request(REFUSAL, raw, job=len(attempts) + 1)
            attempts.append((height, True, {"request": request, "receivedAt": received, "finalize": poisoned}))
        request = _request(f"checked-shielded-H{height}", raw, job=len(attempts) + 1)
        attempts.append((height, False, {"request": request, "receivedAt": received, "finalize": finalized}))
    return attempts


def _require_route(attempts, rows):
    require(len(rows) == len(attempts), "checked history attempt inventory differs")
    for (height, refused, request), row in zip(attempts, rows, strict=True):
        label = f"checked history H{height} route"
        require(row.get("provider") == "lean-staged" and row.get("status") == ("refused" if refused else "ok")
                and type(row.get("preparedJobs")) is list and type(row.get("trace")) is list
                and type(row.get("historyTrace")) is list and type(row.get("noteTreeTrace")) is list,
                f"{label}: missing checked preparation/completion evidence")
        _strict_equal(row.get("request"), request["request"], label + ".original-request")
        _strict_equal(row.get("receivedAt"), request["receivedAt"], label + ".received-at")
        _strict_equal(row["preparedJobs"], [r["job"] for r in request["finalize"]["receipts"]], label + ".jobs")


def _native_action_exchanges(stage, source, heights):
    """Use genuine previously executed receipts only at their original raw/plan boundary."""
    role = "primary-modern-primitives"
    captures = [_bound(stage.observation, stage.runtime / name, "checked history native capture")
                for name in (f"frames/{role}.jsonl", f"logs/{role}.stdin.raw", f"logs/{role}.stdout.raw")]
    capture = SessionCapture.at(stage.runtime, role)
    hello, response, _ = capture.exchange(1)
    _strict_equal(records(hello), [{"schemaVersion": 2, "command": "hello"}], "checked history.native-hello-request")
    greeting, = records(response)
    _strict_equal({key: greeting.get(key) for key in ("schemaVersion", "outcome", "profileId", "profileSha256")},
                  {"schemaVersion": 2, "outcome": "ok", "profileId": stage.lane,
                   "profileSha256": stage.manifest["profileSha256"]}, "checked history.native-hello")
    closed, response, _ = capture.exchange(len(capture.frames) - 1)
    _strict_equal(records(closed), [{"schemaVersion": 2, "command": "close"}], "checked history.native-close-request")
    _strict_equal(records(response), [{"schemaVersion": 2, "outcome": "closed"}], "checked history.native-close")
    wanted = {source.blocks[h].raw.hex(): h for h in heights}
    matches = {}
    for number in capture.select_requests(lambda msg: msg.get("command") == "project" and msg.get("rawBlock") in wanted):
        sent, projected, frames = capture.exchange(number)
        request, = records(sent)
        projection, = records(projected)
        if projection.get("outcome") != "ok":
            continue
        h = wanted[request["rawBlock"]]
        sent, received, execution = capture.exchange(number + 2)
        plan, = records(sent)
        result, = records(received)
        receipts = stage.transitions[h][3]["receipts"]
        if plan.get("command") != "execute" or result.get("outcome") != "ok" or result.get("receipts") != receipts:
            continue
        require(h not in matches, f"checked history H{h}: duplicate native authorization exchange")
        _strict_equal(projection["block"], stage.transitions[h][1]["block"], f"checked history H{h}.native-projection")
        _strict_equal(plan["jobs"], [r["job"] for r in receipts], f"checked history H{h}.native-plan")
        _strict_equal(result["receipts"], receipts, f"checked history H{h}.native-receipts")
        matches[h] = frames + execution
    require(matches.keys() == set(heights), "checked history lacks a native Action verification exchange")
    return matches, captures


def _history_handoff(trace, before, after, job, reset, label):
    """Consume actual parent/next rounds, including the first ever MMR leaf."""
    phases = [(i, s) for i, s in enumerate((before, after)) if s["historyRoot"] is not None]
    completed = 0
    for number, row in enumerate(trace):
        where = f"{label}.mmr-{number}"
        require(completed < len(phases) and type(row) is dict and
                row.keys() == {"format", "branchId", "request", "replies"}, f"{where}: unexpected MMR round")
        occurrence, state = phases[completed]
        branch = state["historyBranch"]
        _strict_equal(row["branchId"], branch, where + ".branch")
        from execution import HISTORY_EPOCHS
        format_, = [version for _, version, candidate in HISTORY_EPOCHS if candidate == branch]
        _strict_equal(row["format"], format_, where + ".format")
        request = row["request"]
        _strict_equal(request["job"], job, where + ".job")
        _strict_equal(request["occurrence"], occurrence, where + ".phase")
        _strict_equal(request["personalization"], (b"ZcashHistory" + branch.to_bytes(4, "little")).hex(), where + ".domain")
        _assert_trace([{"requests": [request], "replies": row["replies"]}], where)
        stage = request["stage"]
        if stage == "historyRoot":
            _strict_equal(request["index"], state["historyLeaves"], where + ".leaf-count")
            _strict_equal(bytes.fromhex(row["replies"][0]["digest"])[::-1].hex(), state["historyRoot"], where + ".root")
            completed += 1
        else:
            require(stage in ({"historyBag"} if occurrence == 0 else {"historyCarry", "historyBag"}),
                    f"{where}: wrong MMR phase")
    require(completed == len(phases), f"{label}: missing checked MMR root handoff")
    if after["historyRoot"] is not None:
        _strict_equal(after["historyLeaves"], 1 if reset else before["historyLeaves"] + 1, label + ".epoch-count")


def _controls(attempts, rows, reference, reference_request, primary, label, check_dormant):
    """Counterfactual output runs keep the successful final snapshot unchanged."""
    def refused(name, expect, check):
        try:
            check()
        except QualificationError as error:
            require(str(error).startswith(expect), f"{name}: unrelated refusal: {error}")
            return {"id": name, "status": "passed", "executions": 1,
                    "scope": "counterfactual-output-integrity-control", "diagnostic": str(error)}
        raise QualificationError(f"{name}: survived")

    height = ORCHARD_ACTIVATION_WITNESS
    index = next(i for i, (h, bad, _) in enumerate(attempts) if h == height and not bad)
    bypass = {k: v for k, v in rows[index].items()
              if k not in {"preparedJobs", "trace", "historyTrace", "noteTreeTrace"}}
    bypass["provider"] = "compatibility"
    replaced = [*rows[:index], bypass, *rows[index+1:]]
    request = reference_request | {"parentHistoryRoot": None}
    changed = deepcopy(primary)
    changed["occurrences"][0]["ordinal"], changed["occurrences"][1]["ordinal"] = (
        changed["occurrences"][1]["ordinal"], changed["occurrences"][0]["ordinal"])
    substituted = deepcopy(rows[index]["modern"])
    substituted.update({key: rows[index-1]["modern"][key] for key in ("height", "tip", "profileSha256")})
    return [
        refused(CONTROLS[0], "checked history attempt inventory differs",
                lambda: _require_route(attempts, [*rows[:index], *rows[index+1:]])),
        refused(CONTROLS[1], f"checked history H{height} route", lambda: _require_route(attempts, replaced)),
        refused(CONTROLS[2], f"{label}.trace", lambda: _assert_source_trace(
            reference, primary | {"trace": []}, request, reference_request, "history-and-authorization", label)),
        refused(CONTROLS[3], f"{label}.occurrences", lambda: _assert_source_trace(
            reference, changed, request, reference_request, "history-and-authorization", label)),
        refused(CONTROLS[4], "checked-shielded-orchard-parent.orchard: activation differs",
                lambda: check_dormant(substituted)),
        refused(CONTROLS[5], f"checked history H{height} route.original-request",
                lambda: _require_route(attempts, [*rows[:index], rows[index-1], *rows[index+1:]])),
    ]


def run(root, output, arguments, stage, commands):
    output.mkdir()
    initial_file = output / "initialize.jsonl"
    initial_file.write_bytes(stage.transitions[0][0])
    initial_id = identity(initial_file)
    profile_path = root / "profiles" / (stage.lane + ".json")
    bindings = [_bound(stage.observation, path, "checked history identity") for path in
                (profile_path, stage.corpus / "manifest.json", stage.corpus / "prefix.index.jsonl",
                 stage.runtime / "logs/primary-lean.stdin.raw", stage.runtime / "logs/primary-lean.stdout.raw",
                 stage.runtime / "frames/primary-lean.jsonl")]
    profile_bytes = profile_path.read_bytes()
    consensus = stage.profile["consensus"]
    stop = max(CHECKPOINTS)
    source = replay_original((_raw(stage.corpus, stage.index[h], f"checked history H{h}") for h in range(stop + 1)),
                             genesis=bytes.fromhex(consensus["genesis"]["rawHex"]),
                             maturity=consensus["subsidy"]["coinbaseMaturity"],
                             max_money=consensus["subsidy"]["maxMoney"])
    attempts = _attempts(stage, source)
    actions = {}
    for h in range(1, stop + 1):
        block = source.blocks[h]
        previous = {ordinal: [{"value": coin.output[0], "scriptPubKey": coin.output[1].hex()}
                              for coin in source.contexts[h, ordinal]] for ordinal in range(len(block.transactions))}
        expected = read_block(block.raw, profile_bytes=profile_bytes, height=h, previous_outputs=previous)
        match_receipts(expected, stage.transitions[h][3]["receipts"])
        if expected:
            actions[h] = expected
    native, provenance = _native_action_exchanges(stage, source, actions)
    request_file = output / "attempts.jsonl"
    _dump_lines(request_file, (frame for _, _, frame in attempts))
    argv = [str(Path(p).resolve(strict=True)) for p in (arguments.mixed_probe, arguments.sha_backend, arguments.blake_backend)]
    argv += ["--checked-history", str(initial_file), *note_tree_args(arguments.note_tree_backend)]
    providers = [identity(Path(p), executable=True) for p in (*argv[:3], argv[-1])]
    _, stdout, _ = run_process(root, output, COVERAGE, argv, commands, timeout=600, stdin=request_file)
    launch = commands[-1]
    require(initial_id == identity(initial_file) and all(identity(Path(p["path"]), executable=True) == p for p in providers),
            "checked history launch changed its initialize frame or providers")
    launch.update(id=COVERAGE, scope="live-genesis-derived-checked-raw-history", executions=len(attempts),
                  noteTreeBackend=providers[-1], providers=providers, initialization=initial_id)
    frames = _rows(Path(stdout), COVERAGE)
    require(frames and frames[0].keys() == {"initialization", "installed", "modern"}, "checked history missing genesis readback")
    genesis, rows = frames[0], frames[1:]
    _require_route(attempts, rows)
    _strict_equal(genesis["initialization"], stage.transitions[0][5], "checked history.initialization")
    _strict_equal(genesis["installed"], _state_view(stage.states[0], stage.manifest, "genesis"), "checked history.genesis")
    artifacts = [initial_id, launch["stdin"], launch["stdout"], launch["stderr"]]
    with NativeCompression(arguments.note_tree_backend) as oracle:
        compress = lru_cache(maxsize=None)(oracle)

        @lru_cache(maxsize=None)
        def tree(commitments):
            return PerfectTree([read_node(value) for value in commitments], compress).observe()

        initial = bytes.fromhex(EMPTY_VECTOR_LE[DEPTH])
        history = History(stage.profile, root_name="perfect-tree-native-compression",
                          root=lambda pool, cs: bytes.fromhex(tree(cs).root)[::-1],
                          initial_roots=dict.fromkeys(POOLS, initial))
        streams = {pool: [] for pool in POOLS}
        state, modern = genesis["installed"], genesis["modern"]
        compare_cut(history.tip, modern, {p: tree(()) for p in POOLS}, streams, state, CHECKPOINTS[0])
        cases = []
        route = []

        def checkpoint(identifier, cut, row, sequence, sites, attempted_height=None):
            height = cut.height if attempted_height is None else attempted_height
            payload = {"id": identifier, "height": cut.height, "source": stage.index[height],
                       "sequence": sequence, "observationSha256": canonical_hash(row), "snapshot": row["modern"],
                       "positions": sites, "nativeExchange": native.get(height, []),
                       "sourceAuthorization": [{"job": a.job, "spans": a.source_spans,
                                                "verifierInput": a.observation} for a in actions.get(height, ())],
                       "expected": {p: {"commitmentsLE": [c.hex() for c in cut.pools[p].commitments],
                                        "anchorsLE": [a.hex() for a in cut.pools[p].anchors],
                                        "nullifiersLE": [n.hex() for n in cut.pools[p].nullifiers]}
                                    for p in POOLS}}
            path = output / f"{identifier}.json"
            _dump(path, payload)
            artifact = identity(path)
            artifacts.append(artifact)
            cases.append({"id": identifier, "height": cut.height, "status": "passed", "executions": 1,
                          "scope": "live-genesis-derived-checked-raw-history", "artifact": artifact})

        checkpoint(CHECKPOINTS[0], history.tip, genesis, 0, {})
        selected = None
        refusal = None
        dormant = None
        for sequence, ((height, refused, frame), row) in enumerate(zip(attempts, rows, strict=True), 1):
            label = f"checked history H{height}"
            request = frame["request"]
            _strict_equal(row["before"], state, label + ".live-parent")
            rule, branch, reset = _policy(stage.profile, height)
            for key, value in (("headerRule", rule), ("branch", branch), ("historyReset", reset)):
                _strict_equal(row.get(key), value, label + "." + key)
            reference_request = {**request, "parentHistoryRoot": state["historyRoot"] if rule == "history-and-authorization" else None}
            reference = evaluate(reference_request)
            receipts = frame["finalize"]["receipts"]
            if refused:
                for key, value in (("kind", "complete"), ("code", "combined-receipt"), ("retained", True)):
                    _strict_equal(row.get(key), value, label + "." + key)
                _strict_equal(row["installed"], state, label + ".refused-state")
                _strict_equal(row["modern"], modern, label + ".refused-modern")
                _strict_equal(row["historyTrace"], [], label + ".refused-mmr")
                _strict_equal(row["trace"], expected_trace(reference_request, reference), label + ".refused-projection")
                _assert_trace(row["trace"], label + ".refused-projection")
                _strict_equal(check_note_trace(row["noteTreeTrace"], reference["block"], label, active=True),
                              sequence, label + ".refused-note-job")
                _require_fresh_refusal_actions(history.tip, actions[height], label)
                refusal = row
                checkpoint(REFUSAL, history.tip, row, sequence, {}, attempted_height=height)
            else:
                _assert_source_trace(reference, row, request, reference_request, rule, label)
                after = row["installed"]
                # The compatibility lane retains selected full-state cuts only.
                # Bind every cut independently to the original, even between those witnesses.
                for key, value in (("height", height), ("tip", source.blocks[height].block_hash),
                                   ("profile", stage.lane), ("profileSha256", stage.manifest["profileSha256"])):
                    _strict_equal(after[key], value, label + ".installed." + key)
                if height in stage.states:
                    _strict_equal(after, _state_view(stage.states[height], stage.manifest, label), label + ".installed")
                _history_handoff(row["historyTrace"], state, after, sequence, reset, label)
                cut = history.append(source.blocks[height].raw)
                prior_lengths = {p: len(streams[p]) for p in POOLS}
                _append_receipt_events(streams, receipts, height, label)
                compare_cut(cut, row["modern"], {p: tree(cut.pools[p].commitments) for p in POOLS}, streams, after, label)
                sites = _assert_note_installation(reference["block"], receipts, active_geometry(modern),
                                                  active_geometry(row["modern"]), row["noteTreeTrace"], label)
                if row["noteTreeTrace"]:
                    _strict_equal(row["noteTreeTrace"][0]["request"]["job"], sequence, label + ".note-job")
                for pool in POOLS:
                    _strict_equal([(s["transactionOrdinal"], s["actionOrdinal"], s["position"], s["cmxLE"])
                                   for s in sites[pool]], [(tx, a, pos, cmx.hex())
                                   for _, tx, a, pos, _, cmx in streams[pool][prior_lengths[pool]:]],
                                  label + f".{pool}.checked-leaf-sites")
                if height == ORCHARD_ACTIVATION_WITNESS - 1:
                    dormant = cut, after
                if height in CHECKPOINTS:
                    checkpoint(CHECKPOINTS[height], cut, row, sequence, sites)
                if height == 424:
                    require(refusal is not None, f"{label}: missing refused candidate")
                    prior_trace = deepcopy(refusal["noteTreeTrace"])
                    for round_ in prior_trace:
                        round_["request"]["job"] = sequence
                        for reply in round_["replies"]:
                            reply["request"]["job"] = sequence
                    _strict_equal(prior_trace, row["noteTreeTrace"], label + ".refusal-replacement-note-schedule")
                    require(all(sites[p] for p in POOLS), f"{label}: missing dual verified/installed Actions")
                    selected = reference, reference_request, row, label
                state, modern = after, row["modern"]
            route.append({"sequence": sequence, "height": height, "status": row["status"],
                          "requestSha256": canonical_hash(frame), "responseSha256": canonical_hash(row),
                          "source": stage.index[height]})
        require(history.tip.height == stop and selected is not None, "checked history did not reach its live successor")
        require(consensus["activations"]["nu5"] == ORCHARD_ACTIVATION_WITNESS and consensus["activations"]["nu6_3"] == 420
                and consensus["activations"]["nu7"] == 480, "checked history navigation does not reach the selected activations")
        for h, pool, format_ in ((412, "orchard", 5), (420, "ironwood", 6), (422, "orchard", 5), (481, "orchard", 5)):
            require(any(a.observation["pool"] == pool and a.observation["format"] == format_ for a in actions[h]),
                    f"checked history H{h}: missing original format and pool selection")
        require(any(source.blocks[412].transactions[a.job["txIndex"]].coinbase and
                    a.observation["revision"] == "fixedPostNu62" and a.observation["pool"] == "orchard"
                    for a in actions[412]), "missing fixed-revision Orchard coinbase")
        require(sum(a.observation["pool"] == "orchard" for a in actions[413]) > 1, "missing multiple Orchard bundles")
        require(any(a.observation["pool"] == "orchard" and a.observation["balance"] == 0 and
                    len(a.observation["actions"]) > 1 for a in actions[415]), "missing zero-balance multi-Action bundle")
        require(history.cuts[419].pools["orchard"].commitments and history.cuts[480].pools["orchard"].commitments
                and history.cuts[480].pools["ironwood"].commitments, "activation/reset witnesses lack prior shielded history")
        require(dormant is not None, "checked history omitted the dormant cut")
        cut, state = dormant
        def check_dormant(snapshot):
            compare_cut(cut, snapshot, {p: tree(cut.pools[p].commitments) for p in POOLS},
                        {p: [] for p in POOLS}, state, CHECKPOINTS[cut.height])
        cases.extend(_controls(attempts, rows, *selected, check_dormant))
        result = output / "route.json"
        _dump(result, {"initialization": initial_id, "profile": identity(profile_path), "launch": launch,
                       "lastHeight": stop, "steps": route, "stageAuthority": stage.observation["receipt"],
                       "sourceInputs": bindings, "nativeCaptures": provenance,
                       "controls": [row for row in cases if row["id"] in CONTROLS],
                       "acceptedPositiveHeights": stop, "refusedAttempts": 1,
                       "nativeReceiptApplicability": "original raw, exact prepared plan and executed native receipts",
                       "rootScope": "full original prefixes with shared native compression",
                       "independentCompression": [{"request": r.request, "result": r.result} for r in oracle.trace]})
        artifact = identity(result)
        artifacts.append(artifact)
        cases.append({"id": COVERAGE, "status": "passed", "executions": 1,
                      "acceptedPositiveHeights": stop, "refusedAttempts": 1, "artifact": artifact})
    launch["checkedHistory"] = {"attempts": len(attempts), "accepted": stop, "refused": 1, "initializations": 1}
    require(len(cases) == len(CASE_IDS) and {row["id"] for row in cases} == CASE_IDS,
            "checked history omitted, repeated, or substituted a required case")
    return cases, artifacts
