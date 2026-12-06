"""Consume frozen occurrence plans and read-only historical protocol captures.

The report comparator is not an attestation mechanism. Supply expectations
from the pinned raw corpus/reference and observations from the current target
and capture, independently of the submitted report. In particular a historical
DTO/checked-worker capture is not a computed byte-certificate observation or a
prepared signing-endpoint observation. Native snapshots enumerate tracked keys
and do production lookups; native originVersion comes from the tracker.
"""
from __future__ import annotations

from contextlib import ExitStack
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

from historical_capture import SessionCapture, records, require
from historical_history_evidence import EPOCHS
from utxo_provenance_reference import Block, Trace, read_original, replay_original, signing

PAGE_SIZE = 256
HEADER_CAPACITY = 102 + 11  # Historical difficulty's largest averaging and median windows.
KEYED_SCOPE = "lean-complete-keyed-inventory"
KEYED_ENCODING = "map-key-v1"
PAGE_COMPONENTS = {"headers", "utxos", "prefix", "historyPeaks", "sproutAnchors", "sproutNullifiers",
                   "saplingAnchors", "saplingNullifiers"}
POOL_COMPONENTS = {"orchard": {"orchardAnchors", "orchardNullifiers"},
                   "ironwood": {"ironwoodAnchors", "ironwoodNullifiers"}}

# Manifest byte identities from the retained bounded corpora, not candidate output.
CORPUS_MANIFESTS = {
    "configured-regtest-nu5": "eeaf2e52efd63d350689225b5a302b4d5b357f82b99b70f22390b907e26ae9fd",
    "configured-regtest-nu5-sprout": "cd6827b8f83d3d170b1bfc98bc63b1c89ee358e1e704a61310ca3627f6aca4c7",
    "configured-regtest-nu62": "dddd73735881ed6cdccb1333981312427c2e6a2d4aba4df26941bc6d4059753b",
    "configured-regtest-nu63": "adb0058bcb62d54745d1971e4033b09a87eae1700c8378c01d6146d983210665",
}

# Independent lane coordinates. Ordinary V5/V6 here have actual transparent
# authorization contexts; the genuine same-block consumer is V4, not V5/V6.
@dataclass(frozen=True)
class GenuineCase:
    profile_id: str
    through: int
    snapshots: tuple[int, ...]
    context: tuple[int, int] | None
    native_label: str
    control: str | None = None


GENUINE_CASES = {
    "genesis-positive": GenuineCase("configured-regtest-nu5", 0, (0,), None, "primary-oracle-era"),
    "same-block-and-repair": GenuineCase("configured-regtest-nu5", 34, (31, 32, 33, 34), (34, 2), "primary-canopy",
                                         "nu5-forward-transparent-spend"),
    "epoch-retention-and-spend": GenuineCase("configured-regtest-nu5-sprout", 101, (7, 8, 100, 101),
                                              (101, 1), "primary-oracle-era"),
    "v5-history-consumer": GenuineCase("configured-regtest-nu62", 414, (413, 414), (414, 2), "primary-canopy",
                                        "nu62-v5-wrong-signing-branch"),
    "v6-history-consumer": GenuineCase("configured-regtest-nu63", 426, (422, 424, 425, 426), (425, 1), "primary-canopy"),
}
REJECTIONS = {"nu5-forward-transparent-spend": ("prepare", "missing_utxo"),
              "nu62-v5-wrong-signing-branch": ("finalize", "native_invalid")}
REJECTION_USES = {"nu62-v5-wrong-signing-branch": (2, "script")}
NATIVE_ROUTES = {
    "primary-oracle-era": ("6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d", "ProcessNewBlock", "code", "accepted"),
    "primary-canopy": ("534549fe6b4c851b4785515fd03380cbea9e1a23", "commit", "reasonCode", "ok"),
}

# Mandatory IDs and their exact case domains. Evidence for one lane cannot
# satisfy another, and a supplied-state endpoint is not an executed-history case.
BLOCK_SCOPE = "original-byte-model"
COMPONENT_SCOPE = "source-component-model"
EXEC_SCOPE = "genesis-derived-checked-execution"
CASE_FIELDS = {
    "component": {
        **{f"bytes-{fmt}": (BLOCK_SCOPE, {"profile", "block", "transactions", "inventory", "keyUniverse"})
           for fmt in ("v1", "effective-v2", "v3", "v4", "v5", "v6")},
        **{f"signing-{fmt}": (BLOCK_SCOPE, {"profile", "history", "context", "signing"}) for fmt in ("v5", "v6")},
        "eligibility-accounting": (COMPONENT_SCOPE, {"creations", "inventory", "keyUniverse", "deltas"}),
        "reused-key": (COMPONENT_SCOPE, {"creations", "lifetimes", "context", "inventory"}),
        "configured-maturity": (COMPONENT_SCOPE, {"maturity", "refusal", "context"}),
    },
    "execution": {
        "genesis-positive": (EXEC_SCOPE, {"profile", "history", "candidateSnapshot", "nativeSnapshot"}),
        "same-block-and-repair": (EXEC_SCOPE, {"profile", "history", "before", "rejection", "afterRejection",
                                                 "context", "candidateSnapshot", "nativeSnapshot", "epochContinuity"}),
        "epoch-retention-and-spend": (EXEC_SCOPE, {"profile", "history", "epoch", "beforeReset", "afterReset",
                                                      "beforeSpend", "context", "candidateSnapshot", "nativeSnapshot"}),
        "v5-history-consumer": (EXEC_SCOPE, {"profile", "history", "context", "candidateSnapshot", "nativeSnapshot",
                                              "projection", "consumer", "authorization", "rejection"}),
        "v6-history-consumer": (EXEC_SCOPE, {"profile", "history", "context", "candidateSnapshot", "nativeSnapshot",
                                              "projection", "consumer", "authorization", "creatorSnapshot"}),
    },
}


def require_exact(actual: object, expected: object, location: str) -> None:
    """Strict typed structural equality with the first differing field named."""
    if type(actual) is type(expected):
        if isinstance(expected, dict):
            require(set(actual) == set(expected),
                    f"{location}: fields missing={sorted(expected.keys() - actual.keys())}, extra={sorted(actual.keys() - expected.keys())}")
            for key, value in expected.items():
                require_exact(actual[key], value, f"{location}/{key}")
            return
        if isinstance(expected, list):
            require(len(actual) == len(expected), f"{location}: expected {len(expected)} records, got {len(actual)}")
            for index, (left, right) in enumerate(zip(actual, expected, strict=True)):
                require_exact(left, right, f"{location}/{index}")
            return
        if actual == expected:
            return
    raise ValueError(f"{location}: expected {expected!r}, got {actual!r}")


def validate_report(report: dict, *, lane: str, source: str, contract: str, profiles: dict[str, str],
                    expected_cases: dict[str, dict]) -> None:
    """Require exact IDs, binding, domains and independently frozen evidence records.

    ``expected_cases`` must be established before inspecting report observations.
    For execution, the plan's endpoint/native frames must come from qualified
    current capture routes; neither this report nor a model is that producer.
    """
    plan = CASE_FIELDS[lane]
    require(bool(profiles) and all(isinstance(digest, str) and len(digest) == 64
                and all(char in "0123456789abcdef" for char in digest) for digest in (source, contract, *profiles.values())),
            "provenance expectations lack content-addressed source, contract or profile identity")
    require(set(expected_cases) == set(plan), f"{lane}: incomplete frozen provenance plan")
    require(isinstance(report, dict) and set(report) == {"schemaVersion", "family", "lane", "sourceSha256",
                                                         "contractSha256", "profiles", "cases"},
            "provenance report fields")
    require_exact({key: value for key, value in report.items() if key != "cases"},
                  {"schemaVersion": 1, "family": "history-utxo-provenance", "lane": lane,
                   "sourceSha256": source, "contractSha256": contract, "profiles": profiles}, "report")
    require(isinstance(report["cases"], list), "case inventory is not a list")
    seen = set()
    for row in report["cases"]:
        require(isinstance(row, dict) and set(row) == {"id", "scope", "evidence"} and isinstance(row["id"], str),
                "malformed provenance case")
        identifier = row["id"]
        require(identifier in plan and identifier not in seen, f"unexpected or duplicate case ID {identifier!r}")
        seen.add(identifier)
        scope, fields = plan[identifier]
        require_exact(row["scope"], scope, identifier + "/scope")
        require(set(expected_cases[identifier]) == fields, f"{identifier}: missing frozen evidence fields")
        require_exact(row["evidence"], expected_cases[identifier], identifier + "/evidence")
    require(seen == set(plan), f"missing required case IDs {sorted(plan.keys() - seen)}")


@dataclass(frozen=True)
class Corpus:
    profile_id: str
    profile_sha256: str
    manifest_sha256: str
    activations: dict[str, int]
    trace: Trace
    controls: dict[str, tuple[dict, Block]]

    @property
    def profile(self) -> dict:
        return {"id": self.profile_id, "sha256": self.profile_sha256, "manifestSha256": self.manifest_sha256}


def _json(wire: bytes) -> dict:
    # The existing strict line decoder also rejects duplicate JSON members.
    result, = records(wire.replace(b"\n", b" ").rstrip() + b"\n")
    return result


def _checked_wire(corpus: Path, row: dict, relative: str) -> bytes:
    require(row["path"] == relative, f"unexpected retained input path {row['path']!r}")
    raw = (corpus / relative).read_bytes()
    require(sha256(raw).hexdigest() == row["rawSha256"], f"{relative}: original bytes changed")
    return raw


def load_corpus(runtime: Path, profile: Path, *, through: int, controls: tuple[str, ...] = (),
                manifest_sha256: str | None = None) -> Corpus:
    """Read exact retained inputs only; no fixture generation or oracle execution."""
    profile_wire = profile.read_bytes()
    document = _json(profile_wire)
    profile_id = document["profileId"]
    profile_hash = sha256(profile_wire).hexdigest()
    require((runtime / "inputs/profile.json").read_bytes() == profile_wire, "captured profile differs from selected profile bytes")
    source = runtime / "inputs/corpus"
    manifest_wire = (source / "manifest.json").read_bytes()
    manifest_hash = sha256(manifest_wire).hexdigest()
    require(manifest_hash == (manifest_sha256 or CORPUS_MANIFESTS.get(profile_id)), "stale or unpinned corpus manifest")
    manifest = _json(manifest_wire)
    require((manifest["profileId"], manifest["profileSha256"]) == (profile_id, profile_hash), "wrong corpus profile")
    index_wire = (source / "prefix.index.jsonl").read_bytes()
    require(sha256(index_wire).hexdigest() == manifest["indexSha256"], "stale original-prefix index")
    index = records(index_wire)
    require([row["height"] for row in index] == list(range(manifest["lastHeight"] + 1))
            and 0 <= through < len(index), "incomplete or reordered original-prefix index")
    consensus = document["consensus"]
    genesis = consensus["genesis"]
    trace = replay_original((_checked_wire(source, row, f"blocks/{height:010d}.raw")
                             for height, row in enumerate(index[:through + 1])),
                            genesis=bytes.fromhex(genesis["rawHex"]), maturity=consensus["subsidy"]["coinbaseMaturity"],
                            max_money=consensus["subsidy"]["maxMoney"])
    require(trace.blocks[0].block_hash == genesis["blockHash"] and trace.blocks[0].raw_sha256 == genesis["rawSha256"],
            "computed genesis identity differs from selected profile")
    for height, block in enumerate(trace.blocks):
        require(block.block_hash == index[height]["blockHash"], f"H{height}: original block identity differs from pinned index")
    originals = {}
    if controls:
        control_wire = (source / "controls.index.jsonl").read_bytes()
        require(sha256(control_wire).hexdigest() == manifest["controlsSha256"], "stale original-control index")
        for row in records(control_wire):
            name = row["name"]
            if name in controls:
                require(name not in originals, f"duplicate source-control ID {name}")
                block = read_original(_checked_wire(source, row, f"controls/{name}.raw"))
                height = row["parentHeight"]
                require(0 <= height < through and block.parent_hash == row["parentHash"] == trace.blocks[height].block_hash,
                        f"{name}: control is not a competing child of the source parent")
                originals[name] = (row, block)
        require(originals.keys() == set(controls), "missing original-control IDs")
    return Corpus(profile_id, profile_hash, manifest_hash, consensus["activations"], trace, originals)


def expected_epoch(corpus: Corpus, height: int) -> dict | None:
    active = [(corpus.activations[era], branch) for era, _, branch in EPOCHS
              if corpus.activations.get(era) is not None and corpus.activations[era] <= height]
    if not active:
        return None
    activation, branch = max(active, key=lambda row: row[0])
    leaves = height - activation + 1
    return {"branchId": branch, "leafCount": leaves, "nodeCount": 2 * leaves - leaves.bit_count()}


def expected_state(corpus: Corpus, height: int) -> dict:
    trace = corpus.trace
    return {"profile": corpus.profile, "block": trace.blocks[height].record(height),
            "prefixSha256": trace.prefix_ids[height], "epoch": expected_epoch(corpus, height),
            "prefix": [block.record(index) for index, block in enumerate(trace.blocks[:height + 1])],
            "keyUniverse": [{"hash": hash_, "index": index} for hash_, index in trace.key_universe(height)],
            "inventory": [coin.record() for coin in trace.boundary(height)]}


def original_case(corpus: Corpus, height: int) -> dict:
    """Whole bounded source transaction vector and independently derived inventory."""
    state = expected_state(corpus, height)
    return {key: state[key] for key in ("profile", "block", "inventory", "keyUniverse")} | {
        "transactions": [tx.record(ordinal) for ordinal, tx in enumerate(corpus.trace.blocks[height].transactions)]}


def check_snapshot(frames: list[dict], corpus: Corpus, height: int, *, native: bool = False,
                   keyed: bool = False) -> dict:
    """Check page boundaries, exact prefix and coin records, with explicit key scope.

    The native result is *only* a lookup comparison over observer-tracked keys.
    Its originVersion is a source comparison of tracker metadata, not a Zebra
    state response. Current keyed Lean snapshots independently expose the map
    key and the stored point; archived Lean snapshots expose only coin records.
    Unrelated pool/header records are checked for framing, not semantic equality.
    """
    require(not (native and keyed), "native snapshot cannot use keyed Lean encoding")
    label = f"{corpus.profile_id}/H{height}/" + ("native-lookups" if native else "candidate-inventory")
    require(len(frames) >= 2 and frames[0].get("outcome") == "snapshot_begin"
            and frames[-1].get("outcome") == "snapshot_end", f"{label}: incomplete state snapshot")
    require(all(type(row.get("schemaVersion")) is int and row["schemaVersion"] == 2 for row in frames),
            f"{label}: wrong snapshot protocol")
    begin = frames[0]
    if keyed:
        require_exact(begin.get("utxoKeyEncoding"), KEYED_ENCODING, label + "/utxoKeyEncoding")
    else:
        require("utxoKeyEncoding" not in begin, f"{label}: unexpected utxoKeyEncoding")
    expected = expected_state(corpus, height)
    state = begin["state"]
    require_exact({key: state.get(key) for key in ("profileId", "profileSha256", "height", "tip")},
                  {"profileId": corpus.profile_id, "profileSha256": corpus.profile_sha256, "height": height,
                   "tip": expected["block"]["blockHash"]}, label + "/state identity")
    # Require the key even at H0 (where a legitimate observation contains null).
    require("history" in state, f"{label}: missing epoch observation")
    history = state["history"]
    require_exact(None if history is None else {key: history.get(key) for key in ("branchId", "leafCount", "nodeCount")},
                  expected["epoch"], label + "/epoch")
    counts = frames[-1]["counts"]
    inactive = state["inactiveComponents"]
    require(isinstance(inactive, list) and all(pool in POOL_COMPONENTS for pool in inactive)
            and len(inactive) == len(set(inactive)), f"{label}: unknown inactive pool marker")
    components = PAGE_COMPONENTS.union(*(members for pool, members in POOL_COMPONENTS.items() if pool not in inactive))
    require(set(counts) == components and all(type(value) is int and value >= 0 for value in counts.values()),
            f"{label}: missing or invalid state component count")
    require_exact(counts["prefix"], len(expected["prefix"]), label + "/prefix count")
    require_exact(counts["utxos"], len(expected["inventory"]), label + "/UTXO count")
    require_exact(counts["headers"], min(height + 1, HEADER_CAPACITY), label + "/header count")
    consumed = dict.fromkeys(components, 0)
    entries: dict[str, list] = {"utxos": [], "prefix": []}
    page_ids = []
    for frame in frames[1:-1]:
        require(set(frame) == {"schemaVersion", "outcome", "component", "ordinal", "entries"}
                and frame["outcome"] == "snapshot_page", f"{label}: malformed page")
        component, ordinal, page = frame["component"], frame["ordinal"], frame["entries"]
        require(component in counts and type(ordinal) is int and isinstance(page, list), f"{label}: invalid page identity or entries")
        offset = consumed[component]
        require(ordinal == offset // PAGE_SIZE and offset < counts[component]
                and len(page) == min(PAGE_SIZE, counts[component] - offset),
                f"{label}: duplicate, truncated or out-of-sequence page {component}/{ordinal}")
        consumed[component] += len(page)
        page_ids.append({"component": component, "ordinal": ordinal, "entries": len(page)})
        if component in entries:
            entries[component].extend(page)
    require_exact(consumed, counts, label + "/page completion")
    prefix_without_parents = [{key: value for key, value in row.items() if key != "parentHash"} for row in expected["prefix"]]
    require_exact(entries["prefix"], prefix_without_parents, label + "/prefix pages")
    live = {(row["hash"], row["index"]): row for row in expected["inventory"]}
    seen = set()
    for row in entries["utxos"]:
        require(isinstance(row, dict) and type(row.get("index")) is int and isinstance(row.get("hash"), str),
                f"{label}: missing coin key")
        key = row["hash"], row["index"]
        require(key not in seen and key in live, f"{label}: extra, stale or duplicate coin {key}")
        seen.add(key)
        coin = live[key]
        if keyed:
            coin = {"pointHash": key[0], "pointIndex": key[1], **coin}
        require_exact(row, coin, f"{label}/coin/{key[0]}:{key[1]}")
    require(seen == live.keys(), f"{label}: missing live coins {sorted(live.keys() - seen)}")
    scope = KEYED_SCOPE if keyed else "native-tracked-key-lookups" if native else "lean-coin-records"
    return {"scope": scope, "state": expected, "pageIds": page_ids}


def _exchanges(capture: SessionCapture):
    """Stream request/response groups; keep exact original frame indexes as locators."""
    with ExitStack() as stack:
        streams = {direction: stack.enter_context(path.open("rb")) for direction, path in capture.paths.items()}
        frames = capture.frames
        i = 0
        while i < len(frames):
            frame = frames[i]
            require(frame["direction"] == "request", "response without captured request")
            request, = records(capture._read(streams["request"], frame))
            i += 1
            start = i
            while i < len(frames) and frames[i]["direction"] == "response":
                i += 1
            require(i > start, f"missing response to request {frame['sequence']}")
            yield request, frames[start:i], streams["response"], frame["sequence"]


def _response(capture: SessionCapture, frames: list[dict], stream) -> dict:
    require(len(frames) == 1, "expected one captured response")
    result, = records(capture._read(stream, frames[0]))
    return result


def _snapshot_frames(capture: SessionCapture, frames: list[dict], stream) -> list[dict]:
    return [records(capture._read(stream, frame))[0] for frame in frames]


def _check_projection(block: Block, dto: dict, label: str) -> None:
    for field, value in (("hash", block.block_hash), ("parentHash", block.parent_hash),
                         ("rawSha256", block.raw_sha256), ("rawSize", len(block.raw))):
        require_exact(dto.get(field), value, label + "/" + field)
    transactions = dto["transactions"]
    require(len(transactions) == len(block.transactions), f"{label}: incomplete source transaction vector")
    for ordinal, (projected, tx) in enumerate(zip(transactions, block.transactions, strict=True)):
        path = f"{label}/transaction/{ordinal}"
        require_exact({key: projected.get(key) for key in ("hash", "version", "overwintered", "rawSize", "outputs")},
                      {"hash": tx.txid, "version": tx.version, "overwintered": bool(tx.version_word >> 31),
                       "rawSize": tx.interval[1] - tx.interval[0],
                       "outputs": [{"value": value, "scriptPubKey": script.hex()} for value, script in tx.outputs]}, path)
        require_exact([[row["prevHash"], row["index"]] for row in projected["inputs"]],
                      [list(point) for point in tx.inputs], path + "/outpoints")


def require_rejection_receipts(name: str, receipts: list[dict], jobs: list[dict], targeted_kind: int) -> None:
    """Production replay stops at the first failed job, not at full coverage."""
    tx_index, code = REJECTION_USES[name]
    require(bool(receipts), f"{name}: missing failed native authorization receipt")
    require_exact([receipt["job"] for receipt in receipts], jobs[:len(receipts)], f"{name}/finalize job prefix")
    *earlier, failure = receipts
    require(all(row.get("ok") is True and row.get("code") == "ok" for row in earlier),
            f"{name}: native receipt prefix failed before the selected authorization")
    require_exact([failure.get("ok"), failure.get("code"), failure["job"].get("kind"), failure["job"].get("txIndex")],
                  [False, code, targeted_kind, tx_index], f"{name}/targeted native failure")


def reconcile_candidate_capture(runtime: Path, corpus: Corpus, *, snapshots: set[int],
                                contexts: set[tuple[int, int]], label: str = "primary-lean") -> dict:
    """Read old staged worker exchanges from configured genesis through the fixed prefix.

    Binds accepted DTOs, successful job-1 receipts, complete candidate state
    snapshots and selected rejection/repair sessions. This validates observed
    checked execution only; no computed producer or signing digest is inferred.
    """
    capture = SessionCapture.at(runtime, label)
    trace = corpus.trace
    height, pending = -1, None
    installed, previous_outputs, rejected, rejection_snapshots = {}, {}, {}, {}
    controls_by_raw = {block.raw_sha256: (name, row, block) for name, (row, block) in corpus.controls.items()}
    waiting_for_snapshot = None
    accepted = []
    for request, frames, stream, sequence in _exchanges(capture):
        if height == len(trace.blocks) - 1 and snapshots <= installed.keys() and contexts <= previous_outputs.keys() \
                and corpus.controls.keys() <= rejection_snapshots.keys():
            break
        command = request["command"]
        if command == "snapshot":
            if height in snapshots or waiting_for_snapshot is not None:
                snapshot = check_snapshot(_snapshot_frames(capture, frames, stream), corpus, height)
                location = {"capture": label, "requestSequence": sequence, "responseSequences": [row["sequence"] for row in frames]}
                if waiting_for_snapshot is not None:
                    rejection_snapshots[waiting_for_snapshot] = {"observation": snapshot, "location": location}
                    waiting_for_snapshot = None
                else:
                    installed[height] = {"observation": snapshot, "location": location}
            continue
        response = _response(capture, frames, stream)
        outcome = response.get("outcome")
        if command == "initialize":
            require(height == -1 and outcome == "initialized" and request.get("profileId") == corpus.profile_id
                    and request.get("profileSha256") == corpus.profile_sha256 and response.get("height") == 0
                    and response.get("blockHash") == trace.blocks[0].block_hash, "configured genesis initialization not observed")
            _check_projection(trace.blocks[0], request["block"], "genesis projection")
            height = 0
            accepted.append({"occurrence": trace.blocks[0].record(0), "response": response, "requestSequence": sequence})
        elif command == "prepare":
            require(height >= 0 and pending is None and height + 1 < len(trace.blocks), "unexpected historical preparation")
            dto = request["block"]
            control = controls_by_raw.get(dto["rawSha256"])
            if control is not None:
                name, row, block = control
                require(name not in rejected and row["parentHeight"] == height, f"{name}: duplicate or foreign competing candidate")
                _check_projection(block, dto, f"H{height + 1}/{name}")
            if outcome == "prepared":
                pending = (request, response, sequence, control)
            elif control is not None:
                require(waiting_for_snapshot is None, f"{name}: earlier rejection lacks its snapshot")
                require_exact((outcome, response.get("stage"), response.get("reasonCode")),
                              ("rejected", *REJECTIONS[name]), f"{name}/rejection")
                rejected[name] = {"request": request, "response": response, "requestSequence": sequence}
                waiting_for_snapshot = name
        elif command == "finalize":
            require(pending is not None, "finalization without captured preparation")
            prepared, preparation, prepare_sequence, control = pending
            pending = None
            if outcome != "accepted":
                if control is not None:
                    name = control[0]
                    require(waiting_for_snapshot is None, f"{name}: earlier rejection lacks its snapshot")
                    require_exact((outcome, response.get("stage"), response.get("reasonCode")),
                                  ("rejected", *REJECTIONS[name]), f"{name}/rejection")
                    require_rejection_receipts(name, request["receipts"], preparation["jobs"],
                                               control[1]["targetedNativeKind"])
                    rejected[name] = {"request": prepared, "finalize": request, "response": response,
                                      "requestSequence": sequence, "prepareSequence": prepare_sequence}
                    waiting_for_snapshot = name
                continue
            require(control is None and waiting_for_snapshot is None, "competing candidate acceptance or missing unchanged-parent snapshot")
            require_exact([receipt["job"] for receipt in request["receipts"]], preparation["jobs"], "accepted finalize job echoes")
            height += 1
            block = trace.blocks[height]
            _check_projection(block, prepared["block"], f"H{height}/accepted projection")
            require_exact({key: response.get(key) for key in ("height", "blockHash")},
                          {"height": height, "blockHash": block.block_hash}, "accepted occurrence")
            binding = block.record(height) | {"profileSha256": corpus.profile_sha256}
            stage = response.get("historyStage", {})
            require_exact({key: stage.get(key) for key in binding}, binding, "accepted checked-history binding")
            for h, ordinal in contexts:
                if h != height:
                    continue
                matches = [receipt for receipt in request["receipts"]
                           if receipt["job"].get("kind") == 1 and receipt["job"].get("txIndex") == ordinal]
                require(len(matches) == 1 and matches[0].get("ok") is True and matches[0].get("code") == "ok",
                        f"H{height}/transaction/{ordinal}: missing successful transparent authorization job")
                job = matches[0]["job"]
                require_exact({key: job.get(key) for key in binding}, binding, "transparent authorization binding")
                expected = [{"value": coin.output[0], "scriptPubKey": coin.output[1].hex()}
                            for coin in trace.contexts[height, ordinal]]
                require_exact(job.get("previousOutputs"), expected, f"H{height}/transaction/{ordinal}/previousOutputs")
                previous_outputs[height, ordinal] = {"context": trace.context(height, ordinal), "authorization": matches[0],
                    "prepareSequence": prepare_sequence, "finalizeSequence": sequence}
            accepted.append({"occurrence": block.record(height), "response": response, "requestSequence": sequence,
                             "prepareSequence": prepare_sequence})
        # Other commands (e.g. verdict probes) are outside the provenance lane.
    require(height == len(trace.blocks) - 1 and snapshots <= installed.keys() and contexts == previous_outputs.keys()
            and rejected.keys() == corpus.controls.keys() == rejection_snapshots.keys(), "incomplete selected candidate capture evidence")
    return {"scope": "observed-dto-checked-execution-not-computed-producer", "accepted": accepted,
            "snapshots": installed, "contexts": previous_outputs, "rejected": rejected,
            "afterRejection": rejection_snapshots}


def reconcile_native_snapshot(runtime: Path, corpus: Corpus, *, height: int, label: str) -> dict:
    """Read a native protocol snapshot, preserving native-lookup-only scope."""
    capture = SessionCapture.at(runtime, label)
    source_pin, stage, code_field, code = NATIVE_ROUTES[label]
    target = corpus.trace.blocks[height]
    hello, commit = None, None
    for request, frames, stream, sequence in _exchanges(capture):
        if request["command"] == "hello":
            response = _response(capture, frames, stream)
            require(hello is None and response.get("outcome") == "ok" and response.get("profileId") == corpus.profile_id
                    and response.get("profileSha256") == corpus.profile_sha256 and response.get("sourcePin") == source_pin,
                    f"{label}: missing or foreign native endpoint identity")
            genesis = corpus.trace.blocks[0]
            require_exact({key: response["genesis"].get(key) for key in ("hash", "rawSha256")},
                          {"hash": genesis.block_hash, "rawSha256": genesis.raw_sha256}, "native genesis identity")
            hello = {"response": response, "requestSequence": sequence}
        elif request["command"] == "validate" and request.get("commit") is True:
            response = _response(capture, frames, stream)
            if response.get("outcome") == "accepted" and response.get("height") == height:
                require(commit is None and response.get("blockHash") == target.block_hash
                        and request.get("rawBlock") == target.raw.hex()
                        and (response.get("stage"), response.get(code_field)) == (stage, code),
                        f"{label}: native accepted a foreign or wrong-stage occurrence")
                commit = {"response": response, "requestSequence": sequence}
        elif request["command"] == "snapshot" and hello is not None and (height == 0 or commit is not None):
            begin, = records(capture._read(stream, frames[0]))
            if (begin.get("state") or {}).get("height") == height:
                checked = check_snapshot(_snapshot_frames(capture, frames, stream), corpus, height, native=True)
                return checked | {"capture": label, "requestSequence": sequence,
                                  "responseSequences": [row["sequence"] for row in frames],
                                  "nativeSourcePin": hello["response"]["sourcePin"],
                                  "nativeCommit": hello if height == 0 else commit}
    raise ValueError(f"{label}: no production lookup snapshot at H{height}")


def reconcile_genuine_prefix(runtime: Path, profile: Path, case_id: str) -> dict:
    """Selected genuine prefix, with exact roles; this does not promote old captures.

    The collector still needs current computed-projection and signing-endpoint
    frames for the V5/V6 case report, bound to these same exact coordinates.
    """
    case = GENUINE_CASES[case_id]
    controls = () if case.control is None else (case.control,)
    contexts = set() if case.context is None else {case.context}
    corpus = load_corpus(runtime, profile, through=case.through, controls=controls)
    require(corpus.profile_id == case.profile_id, f"{case_id}: wrong configured profile")
    trace = corpus.trace
    if case.context is not None:
        height, tx_ordinal = case.context
        coins = trace.contexts[height, tx_ordinal]
        require(len(coins) == 1, f"{case_id}: missing distinct original previous output")
        coin = coins[0]
        require(all(live.point != coin.point for live in trace.boundary(height)), f"{case_id}: spent coin remains live")
        if case_id == "same-block-and-repair":
            require(coin.origin[:2] == (height, 1) and coin.origin_version == 5
                    and trace.boundary(height) and trace.blocks[height].transactions[tx_ordinal].version == 4,
                    f"{case_id}: missing earlier-in-block creator and retained positive")
            retained = set(trace.boundary(31)).intersection(trace.boundary(32))
            before, after = expected_epoch(corpus, 31), expected_epoch(corpus, 32)
            require(retained and before and after and before["branchId"] != after["branchId"] and after["leafCount"] == 1,
                    f"{case_id}: missing live-coin continuity across an active history reset")
        elif case_id == "epoch-retention-and-spend":
            # H8 is the first configured epoch boundary, not a change from
            # another active branch. The NU5 H32 witness above covers that.
            require(coin.origin[0] == 1 and coin.coinbase and coin.origin_version == 1
                    and height - coin.origin[0] == 100
                    and corpus.activations["heartwood"] == 8
                    and all(coin in trace.boundary(cut) for cut in (7, 8, 100)),
                    f"{case_id}: missing retained pre-reset creator subsequently spent at maturity")
        else:
            spend_version = 5 if case_id == "v5-history-consumer" else 6
            require(trace.blocks[height].transactions[tx_ordinal].version == spend_version
                    and coin.origin[0] == (413 if spend_version == 5 else 422) and coin.origin_version == 5
                    and coin in trace.boundary(height - 1), f"{case_id}: missing designated cross-block modern spend")
            if spend_version == 6:
                # The next block must spend the coin created by the actual V6
                # transaction, not just another older coin under a V6 policy.
                next_cut = (426, 2)
                continued, = trace.contexts[next_cut]
                require(trace.blocks[426].transactions[2].version == 6
                        and continued.origin[:2] == (425, 1) and continued.origin_version == 6
                        and continued in trace.boundary(425)
                        and all(live.point != continued.point for live in trace.boundary(426)),
                        f"{case_id}: missing V6 creator and later V6 spend")
                contexts.add(next_cut)
    candidate = reconcile_candidate_capture(runtime, corpus, snapshots=set(case.snapshots), contexts=contexts)
    native = reconcile_native_snapshot(runtime, corpus, height=case.through, label=case.native_label)
    return {"corpus": corpus, "candidate": candidate, "native": native}


def check_current_projection(corpus: Corpus, observed: dict) -> None:
    """Compare the normalized current computed producer, one record per original block.

    The collector must obtain these fields from actual successful computed
    projection frames on the selected source. An old DTO prepare request or
    normalized reference output is not such a collector.
    """
    require_exact(observed, {"stage": "computed-original-byte-projection", "profile": corpus.profile,
        "occurrences": [{"block": block.record(height),
                         "transactions": [tx.record(ordinal) for ordinal, tx in enumerate(block.transactions)]}
                        for height, block in enumerate(corpus.trace.blocks)]}, "current projection")


def check_current_signing(corpus: Corpus, case_id: str, observed: dict, *, target: str,
                          input_index: int | None, hash_type: int | None) -> None:
    """Check exact endpoint selection, full context and independent digest for one current call.

    Script-request fidelity and accepted authorization are separate observations.
    For example, a shielded digest request with transparent inputs still has
    this full context, but its result alone does not witness a shielded signature.
    """
    require(case_id in ("v5-history-consumer", "v6-history-consumer"), "wrong modern consumer case")
    case = GENUINE_CASES[case_id]
    require(corpus.profile_id == case.profile_id and case.through == len(corpus.trace.blocks) - 1,
            "wrong profile or prefix for modern consumer")
    height, ordinal = case.context
    require_exact(observed, {"stage": "prepared-original-signing", "profile": corpus.profile,
        "context": corpus.trace.context(height, ordinal),
        "signing": signing(corpus.trace, height, ordinal, target=target, input_index=input_index, hash_type=hash_type)},
        "current signing")
