"""Challenge the real ZIP 229 inventory, dispatch and comparison boundaries."""
from __future__ import annotations

from copy import deepcopy
from pathlib import Path

from historical_v5_bytes import _dump
from historical_v5_digests import _jsonl, compare_lean
from observations import identity
from qualification import require
from zip244_observations import Lane, reconcile_plan
from zip229_cases import _expected
import zip229_inventory as inventory


def run(root, output, cases, expected, batches, observations, domain, context, commands, artifacts, *,
        native_comparator, native_coverage, rebind, scope):
    controls = []
    by_id = {row["id"]: row for row in cases}

    def refuses(name, marker, check):
        try:
            check()
        except ValueError as error:
            detail = str(error)
        else:
            raise ValueError(f"ZIP229 poison {name} accepted")
        require(marker in detail, f"ZIP229 poison {name} was rejected at the wrong boundary: {detail}")
        controls.append({"id": f"zip229-evidence-{name}", "outcome": "rejected", "diagnostic": detail})

    for label, identifier in (("removed-mode", "zip229-mode-single"),
                              ("missing-anchor-pair-member", "zip229-anchor-ironwood-auth"),
                              ("missing-ciphertext-cell", "zip229-sapling-ciphertext-052")):
        changed = [row for row in cases if row["id"] != identifier]
        require(len(changed) + 1 == len(cases), f"{label}: fixture lacks its required cell")
        refuses(label, f"missing required ZIP229 cells: {identifier}", lambda: inventory.validate(changed))

    def regenerate(label, marker, receiver, donor):
        changed = deepcopy(cases)
        original = next(row for row in changed if row["id"] == receiver)
        for field in ("sourceHex", "start", "limit"):
            original["request"][field] = by_id[donor]["request"][field]
        for row in changed:
            # Keep candidate IDs and counts. Regenerate the candidate's actual
            # expected records, not a malformed approximation of their schema.
            if row["id"] != "zip229-v5-anchor-counterpath":
                row.pop("expected", None)
                row.pop("expectedRefusal", None)
                row.update(_expected(row["request"]))
        require(original["expected"] != by_id[receiver]["expected"], "unchanged ZIP229 poison")
        refuses(label, marker, lambda: inventory.validate(changed))

    regenerate("empty-rebound-as-all-pools", "zip229-all-pools", "zip229-all-pools", "zip229-empty-txid")
    regenerate("lost-ironwood-regenerated", "zip229-dual-actions", "zip229-dual-actions", "zip229-orchard-only")
    regenerate("spend-replaced-by-output", "zip229-sapling-spend-only", "zip229-sapling-spend-only",
               "zip229-sapling-output-only")

    exact_lane, exact_cases, exact_argv = batches[0]
    native_lane, native_cases, _ = batches[-1]
    exact_requests = [row["request"] for row in exact_cases]
    native_requests = [row["request"] for row in native_cases]
    lean_lanes = [entry[0] for entry in batches[:-1]]
    generated = tuple(item for lane in lean_lanes for item in lane.applicable)
    eligible = {key: value["dispatch"] for key, value in domain.items()}

    # Even a new self-consistent native plan with no signature requests must
    # disagree with independently determined eligibility.
    reduced = [req for req in native_requests if req["operation"] != "signature"]
    require(len(reduced) < len(native_requests), "native signature baseline did not dispatch")
    smaller = Lane("poison-native-category", native_lane.provider, (req["id"] for req in reduced), reduced)
    refuses("native-category-suppressed", "generated-to-native request bindings or eligibility",
            lambda: reconcile_plan(generated, lean_lanes, smaller, eligible, label="ZIP229"))

    def exact_replay():
        return Lane("poison-zip229-exact", exact_lane.provider, (req["id"] for req in exact_requests), exact_requests)

    worker_count = len(commands)
    refuses("cull-after-inventory", "dispatch differs from applicable plan", lambda: _jsonl(
        root, output, "zip229-poison-smaller-dispatch", exact_argv, exact_requests[:-1], commands, artifacts,
        lane=exact_replay(), scope=scope))
    require(len(commands) == worker_count, "ZIP229 incomplete dispatch launched a worker")

    original = observations[exact_lane.label]
    require(len(original) == len(exact_requests) and len(original) > 2, "no successful actual return to poison")

    def replay(name, returned):
        lane = exact_replay()
        lane.check_dispatch(exact_requests)
        path = output / f"zip229-poison-{name}.json"
        _dump(path, returned)
        captured = identity(path)
        artifacts.append(captured)
        # This is explicitly revalidation of a modified real transcript, not
        # a claim that the original worker returned the substitute bytes.
        lane.record_execution(captured, len(returned))
        return lane

    for label, altered in (("missing-return", original[:-1]), ("duplicate-return", [original[0], *original[:-1]]),
                           ("reordered-return", [original[1], original[0], *original[2:]])):
        lane = replay(label, altered)
        refuses(label, "returned observations differ", lambda: lane.record_return(altered))

    lane = replay("skipped-comparison", original)
    lane.record_return(original)
    for request, found in zip(exact_requests[:-1], original[:-1], strict=True):
        lane.record_comparison(compare_lean(request, found, expected[request["id"]], version=6))
    refuses("skipped-comparison", "omitted completed comparisons", lane.finish)
    refuses("unearned-count", "no comparison binding", lambda: lane.record_comparison(None))

    signed = next(row for row in original if row["request"]["id"] == "zip229-mode-all")
    substituted = deepcopy(signed)
    substituted["layers"][0]["requests"][0]["request"] += 1
    substituted["layers"][0]["replies"][0]["request"] += 1
    request = signed["request"]
    refuses("correct-width-foreign-signing-request", ".layers[0].requests[0].request",
            lambda: compare_lean(request, substituted, expected[request["id"]], version=6))

    block = {row["request"]["id"]: row for row in observations[batches[1][0].label]}
    earlier = block["zip229-occurrence-identical-1-txid"]
    later_occurrence = block["zip229-occurrence-identical-3-txid"]
    require(earlier["source"]["wireHex"] == later_occurrence["source"]["wireHex"] and
            earlier["digest"] == later_occurrence["digest"], "equal-byte occurrence poison lacks actual positives")
    swapped = deepcopy(earlier)
    swapped["layers"][0]["requests"][0]["occurrence"] = later_occurrence["request"]["occurrence"]
    swapped["layers"][0]["replies"][0]["occurrence"] = later_occurrence["request"]["occurrence"]
    original_request = earlier["request"]
    refuses("equal-bytes-foreign-occurrence", ".layers[0].requests[0].occurrence",
            lambda: compare_lean(original_request, swapped, expected[original_request["id"]], version=6))

    native = observations[native_lane.label]
    native_by_id = {row["request"]["id"]: row for row in native}
    for identifier in inventory.REQUIRED_READER_POSITIVES:
        require(native_by_id[identifier]["status"] == "ok", f"{identifier}: neighboring reader success is missing")
        suppressed = dict(domain, **{identifier: dict(domain[identifier], dispatch=False)})
        refuses(f"suppressed-{identifier}", f"omitted required typed successes: {identifier}",
                lambda: native_coverage(suppressed))
    for identifier in inventory.REQUIRED_READER_REFUSALS:
        refused = native_by_id[identifier]
        require((refused.get("kind"), refused.get("code")) == ("typed-reader", "rejected"),
                f"{identifier}: no actual typed reader refusal to poison")
        relabelled = dict(refused, kind="observer-precondition")
        refuses(f"relabelled-{identifier}", f"{identifier}.zebra.kind",
                lambda: native_comparator(refused["request"], relabelled, expected[identifier],
                                          domain[identifier]["refusal"]))

    later = next(row for row in native if (row.get("kind"), row.get("code")) == ("observer-precondition", "single-output"))
    request = later["request"]
    early = dict(later, kind="typed-reader", code="rejected")
    refuses("relabelled-native-precondition", ".zebra.kind",
            lambda: native_comparator(request, early, expected[request["id"]], domain[request["id"]]["refusal"]))
    wrong_source = deepcopy(signed)
    wrong_source["source"]["stop"] -= 1
    signed_request = signed["request"]
    refuses("substituted-source-interval", ".source.stop",
            lambda: compare_lean(signed_request, wrong_source, expected[signed_request["id"]], version=6))

    for key in ("source", "contract"):
        poisoned = dict(context, **{key: "0" * 64})
        refuses(f"changed-{key}", f"selected {key} changed", lambda: rebind(root, poisoned))
    for key in ("inputs", "executables"):
        poisoned = deepcopy(context)
        selected = next(row for row in poisoned[key] if key == "executables" or
                        Path(row["path"]).name == "zip229_reference.py")
        selected["sha256"] = "0" * 64
        refuses(f"changed-{key}", f"bound {key} changed", lambda: rebind(root, poisoned))
    return controls
