"""Deterministic control matrix; verdicts are fixed separately from observations."""

from copy import deepcopy
from dataclasses import dataclass
from typing import Callable

from history_source import (ACTION_KINDS, LAST, PAIRED, PROFILE, ZEBRA, History, action_receipts, block_coordinates,
                            bundle_key, derive, hash_bytes, raw_block, require, same)
from historical_checked import native_request
from orchard_action_reference import BundleExpectation, PALLAS_R

Site = tuple[int, str, int | None]

SWAP = "swap-equal-size-spend-signatures"
COPY = "copy-equal-size-binding-signature"
LATE = "late-ironwood-spend-negative"
OMIT_ACTION = "omit-zero-balance-action"
OMIT_BINDING = "omit-binding-readback"
OMIT_JOB = "omit-coinbase-job"
DISORDER = "disorder-mixed-action-jobs"
FOREIGN = "foreign-equal-size-authorization"
DIFFER = "fault-native-true-local-false"
UNSPLIT = "fault-native-false-local-true"


@dataclass(frozen=True)
class Variant:
    label: str
    height: int
    original: dict
    bundles: list[BundleExpectation]
    invalid: tuple[Site, ...]


def site_input(bundle: BundleExpectation, ordinal: int | None) -> tuple[str, str, str, list[int]]:
    obs, spans = bundle.observation, bundle.source_spans
    if ordinal is None:
        return "binding", obs["bindingKey"], obs["bindingSignature"], spans["bindingSignature"]
    action = obs["actions"][ordinal]
    return "spendAuth", action["rk"], action["signature"], spans["actions"][ordinal]["signature"]


def change(history: History, label: str, height: int, patches: dict[Site, str]) -> Variant:
    original = history.original(height)
    raw = raw_block(original)
    patched = bytearray(raw)
    expected = deepcopy(history.bundles[height])
    for (tx, pool, ordinal), sig in patches.items():
        bundle, = [b for b in expected if bundle_key(b) == (tx, pool)]
        _, _, before, (lo, hi) = site_input(bundle, ordinal)
        same(raw[lo:hi].hex(), before, f"{label}: original signature extent")
        require(sig != before and len(sig) == 128 and hi - lo == 64, f"{label}: distinguishing 64-byte replacement")
        patched[lo:hi] = bytes.fromhex(sig)
        if ordinal is None:
            bundle.observation["bindingSignature"] = sig
        else:
            bundle.observation["actions"][ordinal]["signature"] = sig
    new_sha = hash_bytes(patched)
    # The non-Action receipts below are rebound harness inputs ONLY. They did
    # not run on this changed block. The route must refuse before using them.
    receipts = [{**receipt, "job": {**receipt["job"], "rawSha256": new_sha}}
                for receipt in original["finalize"]["receipts"]]
    source = {**original, "request": {**original["request"], "sourceHex": patched.hex()},
              "finalize": {**original["finalize"], "receipts": receipts}}
    bundles = derive(history.profile, height, source)
    same(block_coordinates(raw)[:2], block_coordinates(patched)[:2], f"{label}: unchanged parent/header")
    for before, after in zip(expected, bundles, strict=True):
        same([before.observation, before.source_spans, {**before.job, "rawSha256": new_sha}],
             [after.observation, after.source_spans, after.job], f"{label}: only original signature bytes changed")
    return Variant(label, height, source, bundles, tuple(patches))


def variants(history: History) -> list[Variant]:
    left, right = history.bundles[413]
    left_tx, left_pool = bundle_key(left)
    right_tx, right_pool = bundle_key(right)
    require(left_pool == right_pool == "orchard" and left_tx != right_tx, "equal-sized distinct source occurrences")
    first_width = left.source_spans["bundle"][1] - left.source_spans["bundle"][0]
    second_width = right.source_spans["bundle"][1] - right.source_spans["bundle"][0]
    require(first_width == second_width and len(left.observation["actions"]) == len(right.observation["actions"]) == 1,
            "equal-size association prerequisite")
    for field in ("sighash", "bindingKey"):
        require(left.observation[field] != right.observation[field], f"distinct equal-size {field}")
    left_site, right_site = (left_tx, left_pool, 0), (right_tx, right_pool, 0)
    left_spend, right_spend = site_input(left, 0)[2], site_input(right, 0)[2]
    require(site_input(left, 0)[1] != site_input(right, 0)[1], "distinct equal-size SpendAuth keys")
    swap = change(history, SWAP, 413, {left_site: right_spend, right_site: left_spend})
    binding = site_input(left, None)[2]
    copy = change(history, COPY, 413, {(right_tx, right_pool, None): binding})
    same([site_input(b, None)[2] for b in copy.bundles], [binding, binding], "repeated copied signature bytes")

    last = history.bundles[428][-1]
    late_site = (*bundle_key(last), len(last.observation["actions"]) - 1)
    signature = bytes.fromhex(site_input(last, late_site[-1])[2])
    s = int.from_bytes(signature[32:], "little")
    replaced = signature[:32] + ((s + 1) % PALLAS_R).to_bytes(32, "little")
    late = change(history, LATE, 428, {late_site: replaced.hex()})
    return [*(Variant(f"original-{h}", h, history.original(h), history.bundles[h], ()) for h in PAIRED), swap, copy, late]


def audit_signature_equations(history: History, changed: list[Variant]) -> dict:
    from primitive import verify

    def check(label, bundles, invalid):
        signed = []
        for bundle in bundles:
            message = bytes.fromhex(bundle.observation["sighash"])
            for ordinal in (*range(len(bundle.observation["actions"])), None):
                site = (*bundle_key(bundle), ordinal)
                role, key, signature, _ = site_input(bundle, ordinal)
                verdict = verify(role, bytes.fromhex(key), message, bytes.fromhex(signature))
                same(verdict, site not in invalid, f"{label}: independent {role} equation at {site}")
                signed.append(verdict)
        return signed

    originals = sum(len(check(f"original-{height}", bundles, ())) for height, bundles in history.bundles.items())
    negatives = sum(sum(not result for result in check(item.label, item.bundles, item.invalid))
                    for item in changed if item.invalid)
    return {"originalSignaturesChecked": originals, "changedSignaturesRejected": negatives}


def native_schedule(call: Callable[[dict], dict], history: History, items: list[Variant]) -> dict[str, list[dict]]:
    greeting = call(native_request("hello"))
    same([greeting[key] for key in ("schemaVersion", "outcome", "profileSha256", "sourcePin")],
         [2, "ok", PROFILE, ZEBRA], "fresh native hello")
    observed = {}
    # The retained prefix predates source-bound V5/V6 Sapling recovery.
    # Refresh the four modern recovery jobs, preserving the already-issued
    # Ironwood trace and every previously observed field.
    for height, kind, field in ((108, 10, "saplingRecovery"), (280, 10, "saplingRecovery"),
                                (412, 10, "saplingRecovery"), (420, 17, "ironwoodRecovery")):
        original = history.original(height)
        issued, = [r for r in original["finalize"]["receipts"] if r["job"]["kind"] == kind]
        raw = raw_block(original)
        projected = call(native_request("project", rawBlock=raw.hex()))
        label = f"H{height} {field}"
        same([projected["schemaVersion"], projected["outcome"]], [2, "ok"], f"{label} project")
        same([projected["block"][k] for k in ("parentHash", "hash", "rawSha256")],
             list(block_coordinates(raw)), f"{label} exact original")
        response = call(native_request("execute", jobs=[issued["job"]]))
        same([response["schemaVersion"], response["outcome"]], [2, "ok"], f"{label} execute")
        receipt, = response["receipts"]
        expected = issued if field in issued else {**issued, field: receipt[field]}
        same(receipt, expected, f"{label} issued job and recovered outputs")
        require(len(receipt[field]) == len(issued["recoveredOutputs"]) > 0, f"{label} recovery cardinality")
        observed[f"recovery-{height}"] = [receipt]
    for case in items:
        raw = raw_block(case.original)
        parent, block, digest = block_coordinates(raw)
        projection = call(native_request("project", rawBlock=raw.hex()))
        same([projection["schemaVersion"], projection["outcome"]], [2, "ok"], f"{case.label}: native project")
        same([projection["block"][k] for k in ("parentHash", "hash", "rawSha256")],
             [parent, block, digest], f"{case.label}: native exact raw projection")
        replies = []
        for source, bundle in zip(action_receipts(case.original), case.bundles, strict=True):
            job = source["job"]
            label = f"{case.label}: native Item {bundle_key(bundle)}"
            # Execute only one job per call. The native actor stops a multi-job
            # execute at the first rejection, which would hide later readback.
            executed = call(native_request("execute", jobs=[job]))
            same([executed["schemaVersion"], executed["outcome"]], [2, "ok"], f"{label} execute")
            require(len(executed["receipts"]) == 1, f"{label} receipt inventory")
            receipt, = executed["receipts"]
            valid = bundle_key(bundle) not in {site[:2] for site in case.invalid}
            same(receipt["job"], job, f"{label} exact job")
            same(receipt["actionAuthorization"], bundle.observation, f"{label} exact Action readback")
            same([receipt[k] for k in ("ok", "code", "proofs", "spendSignatures", "bindingSignatures")],
                 [True, "ok", 1, len(bundle.observation["actions"]), 1] if valid else
                 [False, bundle.observation["pool"], 0, 0, 0], f"{label} native combined verdict")
            replies.append(receipt)
        observed[case.label] = replies
    same(call(native_request("close")), {"schemaVersion": 2, "outcome": "closed"}, "fresh native close")
    return observed


@dataclass(frozen=True)
class Attempt:
    height: int
    message: dict
    prepared: list[dict]
    reports: list[dict]
    kind: str | None = None
    code: str | None = None
    detail: dict | None = None
    input_origin: str = "issued original finalize"

    @property
    def label(self) -> str:
        return self.message["request"]["id"]


def attempts(history: History, items: list[Variant], native: dict[str, list[dict]], *, local: bool) -> list[Attempt]:
    result = []
    variants_by_label = {case.label: case for case in items}

    def add(height, label, original, bundles, *, finalize=None, kind=None, code=None, detail=None,
            input_origin="issued original finalize"):
        reports = [{"job": receipt["job"], "actionAuthorization": bundle.observation}
                   for receipt, bundle in zip(action_receipts(original), bundles, strict=True)]
        prepared = [receipt["job"] for receipt in original["finalize"]["receipts"]]
        if finalize is None:
            finalize = original["finalize"]
        if recovery := native.get(f"recovery-{height}"):
            replacement, = recovery
            finalize = {**finalize, "receipts": [replacement if r["job"] == replacement["job"] else r
                                                 for r in finalize["receipts"]]}
            input_origin += "; current native coinbase recovery trace"
        message = {**original, "request": {**original["request"], "id": label, "job": len(result) + 1},
                   "finalize": finalize}
        result.append(Attempt(height, message, prepared, reports, kind, code, detail, input_origin))

    def native_frame(original, receipts):
        replacement = iter(receipts)
        received = [next(replacement) if receipt["job"]["kind"] in ACTION_KINDS else receipt
                    for receipt in original["finalize"]["receipts"]]
        return {**original["finalize"], "receipts": received}

    def altered(label, contradictory=False):
        case = variants_by_label[label]
        tx, pool, ordinal = case.invalid[0]
        role = "binding" if ordinal is None else "spend"
        detail = {"txIndex": tx, "pool": pool, "action": ordinal}
        receipts = native[label]
        if contradictory:
            receipts = [({**receipt, "ok": True, "code": "ok", "proofs": 1,
                          "spendSignatures": len(receipt["actionAuthorization"]["actions"]), "bindingSignatures": 1}
                         if receipt["ok"] is False else receipt) for receipt in receipts]
        add(case.height, DIFFER if contradictory else label, case.original, case.bundles,
            finalize=native_frame(case.original, receipts), kind="disagreement" if contradictory else "signature-invalid",
            code=role, detail=detail,
            input_origin=("fault injection: overwrite genuine Item failure with success; not a native verdict" if contradictory
                          else "fresh native Action Items; other jobs are rebound issued inputs, not fresh execution"))

    def malformed(height, label):
        original = history.original(height)
        finalize = deepcopy(original["finalize"])
        receipts = finalize["receipts"]
        indices = [i for i, receipt in enumerate(receipts) if receipt["job"]["kind"] in ACTION_KINDS]
        first = indices[0]
        if label == OMIT_JOB:
            del receipts[first]
        elif label == OMIT_ACTION:
            del receipts[first]["actionAuthorization"]["actions"][0]
        elif label == OMIT_BINDING:
            # Keep the mandatory transport field; omit its entire payload.
            # A syntactically malformed frame is not a verifier disposition.
            receipts[first]["actionAuthorization"]["bindingSignature"] = ""
        elif label == DISORDER:
            left, right = indices
            receipts[left], receipts[right] = receipts[right], receipts[left]
        elif label == FOREIGN:
            left, right = indices
            receipts[right]["actionAuthorization"] = receipts[left]["actionAuthorization"]
        add(height, label, original, history.bundles[height], finalize=finalize, kind="association", code="redpallas-report",
            input_origin="fault injection: alter supplied Action receipt association or coverage")

    for height in range(1, LAST + 1):
        label = f"original-{height}"
        original = history.original(height)
        if local:
            if height == 413:
                altered(SWAP)
                altered(COPY)
                malformed(height, FOREIGN)
            elif height == 415:
                malformed(height, OMIT_ACTION)
            elif height == 420:
                malformed(height, OMIT_JOB)
            elif height == 424:
                malformed(height, OMIT_BINDING)
                malformed(height, DISORDER)
            elif height == 428:
                altered(LATE)
                altered(LATE, contradictory=True)
                receipts = list(native[label])
                receipts[-1] = {**receipts[-1], "ok": False, "code": "ironwood", "proofs": 0,
                                "spendSignatures": 0, "bindingSignatures": 0}
                add(height, UNSPLIT, original, history.bundles[height], finalize=native_frame(original, receipts),
                    kind="provider", code="redpallas-item",
                    input_origin="fault injection: overwrite genuine Item success with unsplit failure; not a native verdict")
        fresh = native.get(label) if local else None
        add(height, label, original, history.bundles[height],
            finalize=native_frame(original, fresh) if fresh is not None else None,
            input_origin="fresh native Action Items with issued other jobs" if fresh is not None else "issued original finalize")
    return result
