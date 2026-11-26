"""Neutral, independently derived component cases for upgrades and state transitions.

This module intentionally imports only the Python standard library.  Expectations are
kept beside, but never placed inside, the candidate input.  A driver must send only
``candidate_payload(case)`` to a candidate and bind its observation to
``input_sha256(case["input"])``.

Amounts are decimal strings, so the JSON transport never depends on a consumer's
native integer width.  These are component witnesses over explicitly supplied
contexts; none claims full history validation or cryptographic verification.
"""
from __future__ import annotations

import hashlib
import json
from collections.abc import Iterator, Mapping
from typing import Any


SCHEMA = "zpoon-neutral-transition-case-v1"
MAX_GENERATED_CASES = 256

PROFILE_ID = "configured-regtest-nu63"
NU5_BRANCH = "c2d6d0b4"
NU6_BRANCH = "c8e71055"
NU6_1_BRANCH = "4dec4df0"
NU6_2_BRANCH = "5437f330"
NU6_3_BRANCH = "37a5165b"
CANOPY_BRANCH = "e9ff75a6"
NU6_ACTIVATION = 280
NU6_1_ACTIVATION = 296
NU6_2_ACTIVATION = 412
NU6_3_ACTIVATION = 420
NU7_ACTIVATION = 480
ORCHARD_RESTRICTION_START = 408
Json = dict[str, Any]


def canonical_input_bytes(case_input: Mapping[str, Any]) -> bytes:
    """Return the sole canonical candidate transport for an input record."""
    return json.dumps(
        case_input,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    ).encode("utf-8")


def input_sha256(case_input: Mapping[str, Any]) -> str:
    """Hash exactly the canonical input bytes, never the expected outcome."""
    return hashlib.sha256(canonical_input_bytes(case_input)).hexdigest()


def candidate_payload(case: Mapping[str, Any]) -> bytes:
    """Return exactly the input object serialized for candidate transport."""
    payload = case.get("input")
    if not isinstance(payload, Mapping):
        raise ValueError("case has no JSON-object input")
    return canonical_input_bytes(payload)


def _origin(*, pinned: list[str], derivation: str, scope: str) -> Json:
    return {
        "pinned": pinned,
        "independentDerivation": derivation,
        "scope": scope,
    }

def _label_hash(label: str) -> str:
    value = 0
    for character in label:
        value = (value * 257 + ord(character)) % (1 << 256)
    return str(value)


def _point(text: str) -> Json:
    label, index = text.split(":")
    return {"hash": _label_hash(label), "index": int(index)}


def _output(value: str, script: str) -> Json:
    return {"value": str(int(value)), "script": [{"op-true": 0x51, "op-return": 0x6A}[script]]}


def _utxo(row: Json) -> Json:
    return {
        "point": _point(row["outpoint"]),
        "output": _output(row["value"], row["scriptClass"]),
        "originHeight": row["originHeight"],
        "coinbase": row["coinbase"],
        "originVersion": row["originVersion"],
    }


def _outpoint_order(row: Json) -> tuple[int, int]:
    label, index = row["outpoint"].split(":")
    return int(_label_hash(label)), int(index)


def _canonical_utxos(rows: list[Json]) -> list[Json]:
    return [_utxo(row) for row in sorted(rows, key=_outpoint_order)]


def _transaction(row: Json, *, inputs: list[str] | None = None) -> Json:
    resolved_inputs = row.get("inputs", []) if inputs is None else inputs
    return {
        "hash": _label_hash(row["txid"]),
        "version": 5,
        "inputs": [_point(point) for point in resolved_inputs],
        "outputs": [_output(output["value"], output["scriptClass"]) for output in row["outputs"]],
    }


def _receipt_job(row: Json) -> Json:
    hashes = ("parentHash", "blockHash", "rawSha256")
    return ({key: _label_hash(row[key]) for key in hashes}
            | {key: row[key] for key in ("kind", "height", "profileSha256", "txIndex", "joinSplitIndex")})


def _context(effective: Json | None) -> Json | None:
    if effective is None or "parentHeight" not in effective:
        return None
    return {
        "profile": PROFILE_ID,
        "parentHeight": effective["parentHeight"],
        "candidateHeight": effective["candidateHeight"],
    }


def _decoded(record: Json) -> Json:
    """Independent serialization expectation of the production arguments, not the result."""
    op = record["op"]
    effective = record.get("effectiveContext")
    context = _context(effective)
    if op == "upgrade-policy-selection":
        transaction = record["candidate"]["transaction"]
        branch = transaction.get("authorizationBranch")
        auth_digest = transaction.get("authDigest")
        return {
            "context": context,
            "activations": {
                "nu5": 108,
                "nu6": NU6_ACTIVATION,
                "nu6_1": NU6_1_ACTIVATION,
                "nu6_2": NU6_2_ACTIVATION,
                "nu6_3": NU6_3_ACTIVATION,
                "nu7": NU7_ACTIVATION,
            },
            "claimedHeight": record["candidate"].get("claimedHeight"),
            "version": int(transaction["format"][1:]),
            "branch": int(branch, 16) if branch is not None else None,
            "authDigest": str(auth_digest) if auth_digest is not None else None,
        }
    if op == "orchard-restriction-predicate":
        return {
            "height": int(record["effectiveHeight"]),
            "restrictionStart": ORCHARD_RESTRICTION_START,
            "nu6_2Activation": NU6_2_ACTIVATION,
            "nu6_3Activation": NU6_3_ACTIVATION,
        }
    if op == "orchard-proof-length":
        height = record["effectiveHeight"]
        return {
            "context": _context({"parentHeight": height - 1, "candidateHeight": height}),
            "effectiveHeight": height,
            "orchard": record["orchard"],
            "coinbase": record["coinbase"],
            "selectedEra": "nu6-2" if height >= NU6_2_ACTIVATION else "nu6-1",
            "orchardCanonicalProofs": height >= NU6_2_ACTIVATION,
        }
    if op == "history-commitment-transition":
        state = record["stateBefore"]
        return {"context": context, "history": state["history"], "poolBalances": state["poolBalances"]}
    if op in {"transparent-ordered-utxo", "transparent-output-overwrite"}:
        decoded = {
            "transactions": [_transaction(tx) for tx in record["transactions"]],
            "utxos": _canonical_utxos(record["footprint"]["utxos"]),
        }
        return decoded | {"context": context} if op == "transparent-ordered-utxo" else decoded
    if op == "transparent-output-indexing":
        return {
            "candidateHeight": effective["candidateHeight"],
            "transaction": _transaction(record["transaction"], inputs=[]),
        }
    if op == "transparent-coinbase-maturity":
        height = effective["candidateHeight"]
        policy = effective["policy"]
        return {
            "candidateHeight": height,
            "utxo": _utxo(record["utxo"]),
            "requiredMaturity": 101 if policy == "private-package-one" and height >= 200 else 100,
        }
    if op == "transparent-linked-coinbase-maturity":
        creation = record["creation"]
        selected = record["selectedOutputIndex"]
        return {
            "creationHeight": effective["creationHeight"],
            "candidateHeight": effective["candidateHeight"],
            "coinbase": True,
            "requiredMaturity": 100,
            "selectedOutputIndex": selected,
            "creation": _transaction(creation, inputs=[]),
            "spend": _transaction(record["spend"], inputs=[f"{creation['txid']}:{selected}"]),
        }
    if op == "receipt-completion":
        return {
            "planned": [_receipt_job(job) for job in record["prepared"]["jobs"]],
            "receipts": [{"job": _receipt_job(row["job"]), "ok": row["ok"], "code": row["code"]}
                         for row in record["receipts"]],
        }
    if op == "worker-rejection-continuation":
        parent = record["stateBefore"]
        height = parent["height"]
        return {
            "context": {"profile": PROFILE_ID, "parentHeight": height, "candidateHeight": height + 1},
            "parentTip": _label_hash(parent["tip"]),
            "parentUtxo": _utxo(parent["utxo"]),
            "rejectingCandidate": _label_hash(record["rejectingCandidate"]),
            "healthyCandidate": _label_hash(record["healthyCandidate"]),
            "rejectedAttempts": record["rejectedAttempts"],
        }
    raise ValueError(f"no supplied-context decoding contract for {op}")



def _case(
    case_id: str,
    domain: str,
    obligation: str,
    input_record: Json,
    expected: Json,
    origin: Json,
) -> Json:
    input_scope = input_record.pop("scope", None)
    if input_scope is not None:
        origin = {**origin, "componentScope": input_scope}
    if input_record.get("op") is not None:
        expected = {**expected, "nativeCrypto": expected.get("nativeCrypto", "not-executed-supplied-context")}
    if input_record.get("op") == "receipt-completion" and expected.get("outcome") == "reject":
        expected = {key: value for key, value in expected.items() if key != "bindingField"}
        expected["reason"] = "receipt-invalid"
    case = {
        "id": case_id,
        "domain": domain,
        "obligation": obligation,
        "level": "component",
        "input": input_record,
        "decodedInput": _decoded(input_record),
        "expected": expected,
        "origin": origin,
    }
    if not case_id.replace("-", "").isalnum() or case_id.lower() != case_id:
        raise ValueError(f"case id is not stable kebab form: {case_id}")
    canonical_input_bytes(input_record)
    return case


def _scope(*assumptions: str, excludes: list[str]) -> Json:
    return {
        "level": "component",
        "assumptions": list(assumptions),
        "excludes": excludes,
    }


def _upgrade_input(
    *,
    parent_height: int,
    candidate_height: int,
    branch: str | None,
    version: str = "5",
    auth_digest: int | None = None,
    claimed_height: int | None = None,
) -> Json:
    transaction: Json = {"format": f"v{version}"}
    if branch is not None:
        transaction["authorizationBranch"] = branch
    if auth_digest is not None or version in ("5", "6"):
        transaction["authDigest"] = 1 if auth_digest is None else auth_digest
    return {
        "schema": SCHEMA,
        "op": "upgrade-policy-selection",
        "scope": _scope(
            "the configured-regtest-nu63 profile is loaded by the component runner",
            "transaction layout and cryptographic authorization are supplied except for the serialized fields under test",
            excludes=["public deployment", "full history", "cryptographic signature verification"],
        ),
        "effectiveContext": {
            "parentHeight": parent_height,
            "candidateHeight": candidate_height,
        },
        "candidate": {"transaction": transaction}
        | ({"claimedHeight": claimed_height} if claimed_height is not None else {}),
    }


def _upgrade_cases() -> Iterator[Json]:
    origin = _origin(
        pinned=[
            "ZIP 200, Activation mechanism and Block validation",
            "ZIP 253, NU6 deployment (branch 0xC8E71055)",
            "ZIP 255, NU6.1 deployment (branch 0x4DEC4DF0)",
            "ZIP 257, NU6.2 deployment (branch 0x5437F330)",
            "ZIP 258, NU6.3 deployment (branch 0x37A5165B)",
            "ZIP 259, NU7 deployment",
            "profiles/configured-regtest-nu63.json activations 108/280/296/412/420/480",
        ],
        derivation="Select the policy from candidateHeight = parentHeight + 1. V5 and V6 supply their selected branch; V5 also supplies its authorization digest. V4 must project both fields as absent. The production rejection category is transaction-version, which does not distinguish a malformed V4 projection from a V5 branch mismatch.",
        scope="Policy selection and transaction-field projection only. Contextual V4 signature authorization and V5/V6 proof authorization belong to the native controls, not these component cases.",
    )
    yield _case(
        "upgrade-context-before-nu6",
        "upgrade",
        "rule:upgrades:effective-selection",
        _upgrade_input(parent_height=278, candidate_height=279, branch=NU5_BRANCH),
        {
            "stage": "policy-selection",
            "outcome": "accept",
            "policy": {"era": "nu5", "branchId": NU5_BRANCH, "format": "v5", "historyReset": False},
        },
        origin,
    )
    yield _case(
        "upgrade-context-at-nu6",
        "upgrade",
        "obligation:nu6:deployment-and-branch-context",
        _upgrade_input(parent_height=279, candidate_height=280, branch=NU6_BRANCH),
        {
            "stage": "policy-selection",
            "outcome": "accept",
            "policy": {"era": "nu6", "branchId": NU6_BRANCH, "format": "v5", "historyReset": True},
        },
        origin,
    )
    yield _case(
        "upgrade-context-after-nu6",
        "upgrade",
        "rule:upgrades:effective-selection",
        _upgrade_input(parent_height=280, candidate_height=281, branch=NU6_BRANCH),
        {
            "stage": "policy-selection",
            "outcome": "accept",
            "policy": {"era": "nu6", "branchId": NU6_BRANCH, "format": "v5", "historyReset": False},
        },
        origin,
    )
    yield _case(
        "upgrade-context-at-nu61",
        "upgrade",
        "obligation:nu61:activation-and-branch",
        _upgrade_input(parent_height=295, candidate_height=296, branch=NU6_1_BRANCH),
        {
            "stage": "policy-selection",
            "outcome": "accept",
            "policy": {"era": "nu6-1", "branchId": NU6_1_BRANCH, "format": "v5", "historyReset": True},
        },
        origin,
    )
    for case_id, parent_height, candidate_height, era, branch, reset in (
        ("upgrade-v4-before-nu6-without-branch", 278, 279, "nu5", NU5_BRANCH, False),
        ("upgrade-v4-at-nu6-without-branch", 279, 280, "nu6", NU6_BRANCH, True),
    ):
        yield _case(
            case_id,
            "upgrade",
            "obligation:nu6:deployment-and-branch-context",
            _upgrade_input(parent_height=parent_height, candidate_height=candidate_height, version="4", branch=None),
            {
                "stage": "policy-selection",
                "outcome": "accept",
                "policy": {"era": era, "branchId": branch, "format": "v4", "historyReset": reset},
            },
            origin,
        )
    for case_id, branch in (
        ("upgrade-v4-rejects-embedded-previous-branch", NU5_BRANCH),
        ("upgrade-v4-rejects-embedded-selected-branch", NU6_BRANCH),
    ):
        yield _case(
            case_id,
            "upgrade",
            "obligation:nu6:deployment-and-branch-context",
            _upgrade_input(parent_height=279, candidate_height=280, version="4", branch=branch),
            {
                "stage": "prepare",
                "outcome": "reject",
                "reason": "transaction-version",
                "selectedBranchId": NU6_BRANCH,
                "state": "not-installed",
            },
            origin,
        )
    yield _case(
        "upgrade-v4-rejects-embedded-auth-digest",
        "upgrade",
        "obligation:nu6:deployment-and-branch-context",
        _upgrade_input(parent_height=279, candidate_height=280, version="4", branch=None, auth_digest=1),
        {
            "stage": "prepare",
            "outcome": "reject",
            "reason": "transaction-version",
            "selectedBranchId": NU6_BRANCH,
            "state": "not-installed",
        },
        origin,
    )
    yield _case(
        "upgrade-v5-rejects-previous-branch",
        "upgrade",
        "obligation:nu6:deployment-and-branch-context",
        _upgrade_input(parent_height=279, candidate_height=280, branch=NU5_BRANCH),
        {
            "stage": "prepare",
            "outcome": "reject",
            "reason": "transaction-version",
            "selectedBranchId": NU6_BRANCH,
            "state": "not-installed",
        },
        origin,
    )
    yield _case(
        "upgrade-nu61-rejects-embedded-previous-branch",
        "upgrade",
        "obligation:nu61:activation-and-branch",
        _upgrade_input(parent_height=295, candidate_height=296, branch=NU6_BRANCH),
        {
            "stage": "prepare",
            "outcome": "reject",
            "reason": "transaction-version",
            "selectedBranchId": NU6_1_BRANCH,
            "state": "not-installed",
        },
        origin,
    )
    yield _case(
        "upgrade-non-successor-context",
        "upgrade",
        "rule:upgrades:effective-selection",
        _upgrade_input(parent_height=279, candidate_height=281, branch=NU6_BRANCH),
        {
            "stage": "policy-selection",
            "outcome": "unsupported",
            "reason": "unresolved-candidate-context",
            "nativeJobs": [],
        },
        origin,
    )
    for label, height, era, branch, reset in (
        ("upgrade-nu62-predecessor", 411, "nu6-1", NU6_1_BRANCH, False),
        ("upgrade-context-at-nu62", 412, "nu6-2", NU6_2_BRANCH, True),
        ("upgrade-context-after-nu62", 413, "nu6-2", NU6_2_BRANCH, False),
    ):
        yield _case(
            label, "upgrade", "obligation:nu62:activation-and-branch",
            _upgrade_input(parent_height=height - 1, candidate_height=height, branch=branch),
            {"stage": "policy-selection", "outcome": "accept",
             "policy": {"era": era, "branchId": branch, "format": "v5", "historyReset": reset}},
            origin,
        )
    for label, version, branch, accepted in (
        ("upgrade-nu62-v4-without-wire-branch", "4", None, True),
        ("upgrade-nu62-rejects-previous-v5-branch", "5", NU6_1_BRANCH, False),
        ("upgrade-nu62-rejects-v6", "6", NU6_2_BRANCH, False),
    ):
        yield _case(
            label, "upgrade", "obligation:nu62:activation-and-branch",
            _upgrade_input(parent_height=411, candidate_height=412, version=version, branch=branch),
            ({"stage": "policy-selection", "outcome": "accept",
              "policy": {"era": "nu6-2", "branchId": NU6_2_BRANCH, "format": "v4", "historyReset": True}}
             if accepted else {"stage": "prepare", "outcome": "reject", "reason": "transaction-version",
                               "selectedBranchId": NU6_2_BRANCH, "state": "not-installed"}),
            origin,
        )
    for label, height, era, branch, reset in (
        ("upgrade-nu63-predecessor", 419, "nu6-2", NU6_2_BRANCH, False),
        ("upgrade-context-at-nu63", 420, "nu6-3", NU6_3_BRANCH, True),
        ("upgrade-context-after-nu63", 421, "nu6-3", NU6_3_BRANCH, False),
    ):
        yield _case(
            label, "upgrade", "obligation:nu63:activation-and-version-applicability",
            _upgrade_input(parent_height=height - 1, candidate_height=height, branch=branch),
            {"stage": "policy-selection", "outcome": "accept",
             "policy": {"era": era, "branchId": branch, "format": "v5", "historyReset": reset}},
            origin,
        )
    yield _case(
        "upgrade-nu63-rejects-v6-preactivation",
        "upgrade",
        "obligation:nu63:activation-and-version-applicability",
        _upgrade_input(parent_height=NU6_3_ACTIVATION - 2, candidate_height=NU6_3_ACTIVATION - 1,
                       version="6", branch=NU6_3_BRANCH),
        {"stage": "prepare", "outcome": "reject", "reason": "transaction-version",
         "selectedBranchId": NU6_2_BRANCH, "state": "not-installed"},
        origin,
    )
    yield _case(
        "upgrade-nu63-v6-at-activation",
        "upgrade",
        "obligation:nu63:activation-and-version-applicability",
        _upgrade_input(parent_height=NU6_3_ACTIVATION - 1, candidate_height=NU6_3_ACTIVATION,
                       version="6", branch=NU6_3_BRANCH),
        {"stage": "policy-selection", "outcome": "accept",
         "policy": {"era": "nu6-3", "branchId": NU6_3_BRANCH, "format": "v6", "historyReset": True}},
        origin,
    )
    for label, claimed in (
        ("upgrade-nu7-cutoff-no-native-dispatch", None),
        ("upgrade-nu7-false-height-no-native-dispatch", NU7_ACTIVATION - 1),
    ):
        yield _case(
            label, "upgrade", "obligation:nu7:unsupported-capability",
            _upgrade_input(parent_height=NU7_ACTIVATION - 1, candidate_height=NU7_ACTIVATION,
                           branch=NU6_3_BRANCH, claimed_height=claimed),
            {"stage": "prepare", "outcome": "unsupported", "reason": "nu7", "nativeJobs": [],
             "state": "not-installed", "selectedHeight": NU7_ACTIVATION, "claimedHeight": claimed or NU7_ACTIVATION},
            _origin(
                pinned=["ZIP 200, half-open height-selected epochs", "ZIP 258, NU6.3 deployment",
                        "ZIP 259, NU7 deployment", "profiles/configured-regtest-nu63.json NU6.3 H420 and NU7 H480"],
                derivation="The accepted H479 parent's successor is H480 independently of the coinbase claim. The candidate is an otherwise valid V5 projection with the selected NU6.3 branch and authorization digest, so the independent capability boundary is the first refusal.",
                scope="Actual worker prepare classification and absence of dispatched native work, with a supplied parent state.",
            ),
        )

def _orchard_restriction_cases() -> Iterator[Json]:
    origin = _origin(
        pinned=[
            "ZIP 257, temporary Orchard action restriction",
            "vendor/zebra/zebra-chain/src/parameters/network.rs is_orchard_temporarily_disabled",
            "profiles/configured-regtest-nu61.json orchard restriction 408 and NU6.2 412",
        ],
        derivation="Evaluate the configured half-open deployment predicate directly: the lower bound is inclusive and the NU6.2 upper bound is exclusive.",
        scope="Deployment-predicate component only; no transaction, native verification, or unsupported-capability dispatch is invoked.",
    )
    for case_id, height, disabled in (
        ("orchard-restriction-active-at-start", ORCHARD_RESTRICTION_START, True),
        ("orchard-restriction-inactive-at-nu62-end", NU6_2_ACTIVATION, False),
    ):
        yield _case(
            case_id,
            "upgrade",
            "obligation:nu61:orchard-restriction",
            {
                "schema": SCHEMA,
                "op": "orchard-restriction-predicate",
                "scope": _scope(
                    "the configured deployment with NU6.2 at H412 is loaded",
                    "the predicate is observed directly, independently of full block admission",
                    excludes=["transaction validation", "native verification", "full history"],
                ),
                "effectiveHeight": height,
            },
            {
                "stage": "orchard-restriction",
                "outcome": "accepted",
                "disabled": disabled,
            },
            origin,
        )


def _orchard_length_cases() -> Iterator[Json]:
    origin = _origin(
        pinned=["ZIP 257, canonical Orchard Action proof length", "Protocol §7.5, Action Description Encoding and Consensus"],
        derivation="From NU6.2 a present proof has 2720 + 2272 bytes per serialized Action. Both flags are irrelevant to the count. Before the restriction, the length rule is not yet active.",
        scope="Transaction checks with supplied projection; no native parser, signatures, proof verification or full block acceptance.",
    )
    for label, height, coinbase, actions, length, spends, outputs, rejection in (
        ("pre-nu62-padded", 407, False, 1, 4993, True, True, None),
        ("nu62-activation-exact", 412, False, 1, 4992, True, True, None),
        ("nu62-activation-short", 412, False, 1, 4991, True, True, "orchard-proof-length"),
        ("nu62-activation-long", 412, False, 1, 4993, True, True, "orchard-proof-length"),
        ("nu62-coinbase-exact", 412, True, 1, 4992, False, True, None),
        ("nu62-coinbase-padded", 412, True, 1, 4993, False, True, "orchard-proof-length"),
        ("nu62-two-spend-only-actions", 413, False, 2, 7264, True, False, None),
        ("nu62-three-output-only-actions", 413, False, 3, 9536, False, True, None),
        ("nu62-absent-bundle", 412, True, 0, 0, False, False, None),
    ):
        yield _case(
            f"orchard-proof-length-{label}", "upgrade", "obligation:nu62:orchard-proof-length",
            {"schema": SCHEMA, "op": "orchard-proof-length", "effectiveHeight": height, "coinbase": coinbase,
             "orchard": ({"actions": actions, "proofLength": length, "enableSpends": spends,
                          "enableOutputs": outputs} if actions else None)},
            ({"stage": "transaction-checks", "outcome": "accept"} if rejection is None
             else {"stage": "transaction-checks", "outcome": "reject", "reason": rejection}),
            origin,
        )


def _history_input() -> Json:
    return {
        "schema": SCHEMA,
        "op": "history-commitment-transition",
        "scope": _scope(
            "an otherwise valid prepared NU5 activation and successful opaque native receipts are supplied",
            "history roots are opaque receipt values; only their role and ordering are modeled",
            excludes=["MMR hash computation", "original-byte validation", "public ancestry"],
        ),
        "effectiveContext": {
            "parentHeight": 107,
            "candidateHeight": 108,
        },
        "stateBefore": {
            "history": {"branch": int(CANOPY_BRANCH, 16), "leafCount": 1},
            "poolBalances": {
                "transparent": "101",
                "sprout": "202",
                "sapling": "303",
                "orchard": "404",
                "deferred": "505",
            },
        },
    }


def _history_cases() -> Iterator[Json]:
    origin = _origin(
        pinned=[
            "ZIP 221, preceding-upgrade history leaves and branch-bound history commitments",
            "ZIP 200, height-selected activation",
            "requirements/model.json obligation:nu5:parent-history-before-reset",
        ],
        derivation="At an activation, the candidate commitment consumes the accepted parent history, while reset selects an empty append input and therefore a one-leaf new epoch. Zero supplied monetary deltas preserve the unrelated coordinates.",
        scope="Opaque history/commitment receipts are supplied; this checks transition wiring and state installation, not MMR cryptography or public history.",
    )
    yield _case(
        "transition-history-parent-commit-before-reset",
        "transition",
        "obligation:nu5:parent-history-before-reset",
        _history_input(),
        {
            "stage": "state-installation",
            "outcome": "accept",
            "commitmentHistoryInput": "parent-history",
            "appendHistoryInput": None,
            "historyAfter": {"branchId": NU5_BRANCH, "leafCount": "1"},
            "poolBalancesAfter": {
                "transparent": "101",
                "sprout": "202",
                "sapling": "303",
                "orchard": "404",
                "deferred": "505",
            },
        },
        origin,
    )
    yield _case(
        "transition-history-reset-append-input",
        "transition",
        "obligation:nu5:parent-history-before-reset",
        _history_input(),
        {
            "stage": "state-installation",
            "outcome": "accept",
            "commitmentHistoryInput": "parent-history",
            "appendHistoryInput": None,
            "historyAfter": {"branchId": NU5_BRANCH, "leafCount": "1"},
            "poolBalancesAfter": {
                "transparent": "101",
                "sprout": "202",
                "sapling": "303",
                "orchard": "404",
                "deferred": "505",
            },
        },
        origin,
    )
    yield _case(
        "transition-history-reset-preserves-unrelated-state",
        "transition",
        "rule:commitments:merkle-and-history",
        _history_input(),
        {
            "stage": "state-installation",
            "outcome": "accept",
            "commitmentHistoryInput": "parent-history",
            "appendHistoryInput": None,
            "historyAfter": {"branchId": NU5_BRANCH, "leafCount": "1"},
            "poolBalancesAfter": {
                "transparent": "101",
                "sprout": "202",
                "sapling": "303",
                "orchard": "404",
                "deferred": "505",
            },
        },
        origin,
    )
    nu62 = _history_input()
    nu62["scope"]["assumptions"][0] = "an otherwise valid prepared NU6.2 activation and successful opaque native receipts are supplied"
    nu62["effectiveContext"] = {"parentHeight": 411, "candidateHeight": 412}
    nu62["stateBefore"]["history"]["branch"] = int(NU6_1_BRANCH, 16)
    yield _case(
        "transition-nu62-parent-commit-before-reset", "transition", "obligation:nu62:contextual-commitment-transition",
        nu62,
        {"stage": "state-installation", "outcome": "accept", "commitmentHistoryInput": "parent-history",
         "appendHistoryInput": None, "historyAfter": {"branchId": NU6_2_BRANCH, "leafCount": "1"},
         "poolBalancesAfter": nu62["stateBefore"]["poolBalances"]},
        origin,
    )


def _transparent_input(
    *,
    op: str,
    candidate_height: int,
    utxos: list[Json],
    transactions: list[Json],
    assumptions: list[str],
) -> Json:
    record: Json = {
        "schema": SCHEMA,
        "scope": _scope(
            *assumptions,
            excludes=["genesis-to-tip history", "script cryptography", "full transaction codec"],
        ),
        "op": op,
        "footprint": {"utxos": utxos},
        "transactions": transactions,
    }
    if op == "transparent-ordered-utxo":
        record["effectiveContext"] = {
            "candidateHeight": candidate_height,
            "parentHeight": candidate_height - 1,
        }
    return record


def _ordinary(txid: str, inputs: list[str], outputs: list[Json]) -> Json:
    return {"txid": txid, "inputs": inputs, "outputs": outputs}


def _out(value: str, script: str = "op-true") -> Json:
    return {"value": value, "scriptClass": script}


def _state_utxo(
    outpoint: str,
    value: str,
    *,
    script: str = "op-true",
    origin_height: int,
    coinbase: bool = False,
    origin_version: int = 4,
) -> Json:
    return {
        "outpoint": outpoint,
        "value": value,
        "scriptClass": script,
        "originHeight": origin_height,
        "coinbase": coinbase,
        "originVersion": origin_version,
    }


def _created_utxos(transaction: Json, height: int, *, coinbase: bool) -> list[Json]:
    return [
        _state_utxo(
            f"{transaction['txid']}:{index}",
            output["value"],
            script=output["scriptClass"],
            origin_height=height,
            coinbase=coinbase,
            origin_version=5,
        )
        for index, output in enumerate(transaction["outputs"])
        if output["scriptClass"] != "op-return"
    ]


def _transparent_cases() -> Iterator[Json]:
    state_origin = _origin(
        pinned=[
            "Protocol Specification transactions/blockchain/nullifier-set provisions as catalogued by rule:transparent:state-transition",
            "requirements/inherited-bitcoin.json IBR-DUPLICATES and IBR-COINBASE-MATURITY",
        ],
        derivation="Resolve each input against the evolving ordered footprint, erase it before the next resolution, and install each output at its serialized index only after its producing transaction has run. Compare the entire final ordered table, including unrelated entries and stored metadata.",
        scope="Explicit finite-footprint component model. Input scripts, transaction layout, and any preceding coinbase/reward checks are supplied preconditions, not independently proven here.",
    )
    parent = _state_utxo("parent-fund:0", "14", origin_height=150)
    unrelated = _state_utxo("unrelated-fund:7", "23", origin_height=149)
    initial = [parent, unrelated]
    positive = _transparent_input(
        op="transparent-ordered-utxo",
        candidate_height=200,
        utxos=initial,
        transactions=[
            _ordinary("same-block-a", ["parent-fund:0"], [_out("11")]),
            _ordinary("same-block-b", ["same-block-a:0"], [_out("10")]),
        ],
        assumptions=["ordinary transaction syntax and scripts are valid", "the candidate has a valid preceding coinbase"],
    )
    positive_after = _canonical_utxos([
        unrelated,
        _state_utxo("same-block-b:0", "10", origin_height=200, origin_version=5),
    ])
    yield _case(
        "transparent-same-block-dependency",
        "transparent",
        "obligation:transparent:non-null-prevout-unique-prior-utxo",
        positive,
        {
            "stage": "state-preparation",
            "outcome": "accept",
            "feeTotal": "4",
            "utxosAfter": positive_after,
        },
        state_origin,
    )
    for case_id, transactions in (
        (
            "transparent-forward-reference-rejected",
            [
                _ordinary("same-block-b", ["same-block-a:0"], [_out("10")]),
                _ordinary("same-block-a", ["parent-fund:0"], [_out("11")]),
            ],
        ),
        (
            "transparent-duplicate-use-rejected",
            [
                _ordinary("duplicate-a", ["parent-fund:0"], [_out("11")]),
                _ordinary("duplicate-b", ["parent-fund:0"], [_out("10")]),
            ],
        ),
    ):
        yield _case(
            case_id,
            "transparent",
            "obligation:transparent:non-null-prevout-unique-prior-utxo",
            _transparent_input(
                op="transparent-ordered-utxo",
                candidate_height=200,
                utxos=initial,
                transactions=transactions,
                assumptions=["ordinary transaction syntax and scripts are valid", "the candidate has a valid preceding coinbase"],
            ),
            {
                "stage": "state-preparation",
                "outcome": "reject",
                "reason": "forward-or-missing-utxo",
                "state": "not-installed",
                "stateUnchanged": True,
                "utxosAfter": _canonical_utxos(initial),
            },
            state_origin,
        )

    maturity_origin = _origin(
        pinned=[
            "requirements/inherited-bitcoin.json IBR-COINBASE-MATURITY",
            "decision:seeded-test-maturity101-at-200",
        ],
        derivation="A coinbase at birth h is spendable at candidate H exactly when H - h is at least the selected maturity. The declared private policy is 100 before H=200 and 101 at or after it.",
        scope="Seeded maturity-helper component only. The package-one 101 rule is an intentional private variation, not a source or public-consensus claim.",
    )
    for case_id, candidate_height, birth_height, maturity, outcome in (
        ("transparent-maturity-public-at-boundary", 200, 100, 100, "accept"),
        ("transparent-maturity-public-one-too-young", 200, 101, 100, "reject"),
        ("transparent-maturity-private-before-switch", 199, 99, 100, "accept"),
        ("transparent-maturity-private-at-switch", 200, 100, 101, "reject"),
        ("transparent-maturity-private-after-switch", 201, 100, 101, "accept"),
    ):
        policy = "public-regtest-100" if case_id.startswith("transparent-maturity-public-") else "private-package-one"
        expected: Json = {
            "stage": "state-preparation",
            "outcome": outcome,
            "age": str(candidate_height - birth_height),
            "requiredMaturity": str(maturity),
        }
        if outcome == "reject":
            expected.update({"reason": "immature-coinbase", "state": "not-installed"})
        yield _case(
            case_id,
            "transparent",
            "obligation:transparent:coinbase-transparent-output-maturity",
            {
                "schema": SCHEMA,
                "scope": _scope(
                    "the UTXO is in the helper's supported stored-origin domain",
                    excludes=["full state resolution", "public deployment for the private policy"],
                ),
                "op": "transparent-coinbase-maturity",
                "effectiveContext": {"candidateHeight": candidate_height, "policy": policy},
                "utxo": _state_utxo(
                    "coinbase-source:0",
                    "50000",
                    origin_height=birth_height,
                    coinbase=True,
                ),
            },
            expected,
            maturity_origin,
        )

    linked_origin = _origin(
        pinned=[
            "requirements/inherited-bitcoin.json IBR-COINBASE-MATURITY",
            "lean/Zcash/Pools/Transparent/Historical/Exec.lean::addOutputs",
            "lean/Zcash/Validation/Historical/Exec.lean::spendInputs",
        ],
        derivation="Create the coinbase UTXO with production addOutputs, then spend its indexed output with production spendInputs. The selected output is index 2 because index 1 is OP_RETURN and remains absent from the UTXO table while still contributing value.",
        scope="Linked finite-table creation and maturity component using the loaded configured profile's 100-block maturity; it does not claim chain persistence or public ancestry.",
    )
    creation = {
        "txid": "linked-coinbase",
        "outputs": [_out("37"), _out("9", "op-return"), _out("50")],
    }
    spend = {"txid": "linked-spend", "outputs": [_out("49")]}
    created = _created_utxos(creation, 100, coinbase=True)
    linked_after = _canonical_utxos([
        _state_utxo("linked-coinbase:0", "37", origin_height=100, coinbase=True, origin_version=5),
        _state_utxo("linked-spend:0", "49", origin_height=200, origin_version=5),
    ])
    for case_id, candidate_height, outcome in (
        ("transparent-linked-coinbase-one-before-maturity", 199, "reject"),
        ("transparent-linked-coinbase-at-maturity", 200, "accept"),
    ):
        expected: Json = {
            "stage": "state-preparation",
            "outcome": outcome,
            "createdOutputValue": "96",
            "createdIndices": [0, 2],
            "utxosCreated": _canonical_utxos(created),
        }
        if outcome == "accept":
            expected.update({
                "spentInputValue": "50",
                "spentCoinbase": True,
                "utxosAfter": linked_after,
            })
        else:
            expected.update({
                "reason": "immature-coinbase",
                "state": "not-installed",
                "stateUnchanged": True,
                "utxosAfter": _canonical_utxos(created),
            })
        yield _case(
            case_id,
            "transparent",
            "obligation:transparent:coinbase-transparent-output-maturity",
            {
                "schema": SCHEMA,
                "scope": _scope(
                    "the creation transaction and its output scripts are valid",
                    excludes=["chain persistence", "public ancestry", "script cryptography"],
                ),
                "op": "transparent-linked-coinbase-maturity",
                "effectiveContext": {"creationHeight": 100, "candidateHeight": candidate_height},
                "creation": creation,
                "selectedOutputIndex": 2,
                "spend": spend,
            },
            expected,
            linked_origin,
        )

    output_origin = _origin(
        pinned=[
            "Protocol Specification transactions/blockchain provisions as catalogued by rule:transparent:state-transition",
            "requirements/inherited-bitcoin.json IBR-DUPLICATES",
        ],
        derivation="Increment the serialized output index for every output. Keep only spendable outputs in the UTXO index, but add every output value to the transaction accounting. Reject a reused transaction hash when any existing outpoint has that hash.",
        scope="Historical transparent insertion component. Script classification and the finite parent footprint are supplied; this does not claim a complete BIP30 or chain-history proof.",
    )
    indexed_transaction = {
        "txid": "indexed-output",
        "outputs": [_out("5"), _out("7", "op-return"), _out("6")],
    }
    yield _case(
        "transparent-output-index-over-unspendable",
        "transparent",
        "obligation:transparent:non-null-prevout-unique-prior-utxo",
        {
            "schema": SCHEMA,
            "op": "transparent-output-indexing",
            "scope": _scope("the supplied script bytes classify OP_RETURN as unspendable",
                            excludes=["genesis-to-tip history", "script cryptography"]),
            "effectiveContext": {"candidateHeight": 200},
            "transaction": indexed_transaction,
        },
        {
            "stage": "state-preparation",
            "outcome": "accept",
            "trackedOutputValue": "18",
            "createdIndices": [0, 2],
            "utxosAfter": _canonical_utxos(_created_utxos(indexed_transaction, 200, coinbase=False)),
        },
        output_origin,
    )
    yield _case(
        "transparent-existing-output-overwrite-rejected",
        "transparent",
        "obligation:transparent:non-null-prevout-unique-prior-utxo",
        _transparent_input(
            op="transparent-output-overwrite",
            candidate_height=200,
            utxos=[
                _state_utxo("overwrite-source:0", "10", origin_height=150),
                _state_utxo("reused-txid:7", "1", origin_height=149),
            ],
            transactions=[_ordinary("reused-txid", ["overwrite-source:0"], [_out("9")])],
            assumptions=["ordinary transaction syntax and scripts are valid", "the reused transaction identity is otherwise well-formed"],
        ),
        {
            "stage": "state-preparation",
            "outcome": "reject",
            "reason": "applicable-output-overwrite",
            "state": "not-installed",
        },
        output_origin,
    )


def _job(kind: str, *, height: int = 280, tx_index: int = 0) -> Json:
    return {
        "kind": kind,
        "height": height,
        "parentHash": "parent-279",
        "blockHash": "candidate-280",
        "rawSha256": "raw-candidate-280",
        "profileSha256": "configured-regtest-nu6-profile",
        "txIndex": tx_index,
        "joinSplitIndex": 0,
    }


def _receipt(job: Json, *, ok: bool = True, code: str = "ok") -> Json:
    return {
        "job": job,
        "ok": ok,
        "code": code,
    }


def _receipt_input(receipts: list[Json]) -> Json:
    jobs = [_job("scripts", tx_index=0), _job("scripts", tx_index=1)]
    return {
        "schema": SCHEMA,
        "scope": _scope(
            "the prepared plan and all unmodified receipt payloads are supplied valid component values",
            "receipt hash and cryptographic payload meanings are opaque",
            excludes=["native cryptography", "raw block decoding", "full accepted history"],
        ),
        "op": "receipt-completion",
        "prepared": {"jobs": jobs},
        "receipts": receipts,
    }


def _receipt_cases() -> Iterator[Json]:
    origin = _origin(
        pinned=[
            "requirements/model.json operation:validation:nu6-continuous",
            "ZIP 200, incoming block context is selected by known height",
            "ZIP 221, branch-bound history/commitment context",
        ],
        derivation="A completion contains exactly one successful receipt for each planned job in plan order, and each receipt carries the complete job identity. A failed primitive cannot become a successful completion.",
        scope="Receipt-contract component over a supplied prepared plan and opaque valid payloads; it does not claim native cryptographic correctness.",
    )
    base_jobs = [_job("scripts", tx_index=0), _job("scripts", tx_index=1)]
    yield _case(
        "transition-receipt-ordered-success",
        "transition",
        "operation:validation:nu6-continuous",
        _receipt_input([_receipt(base_jobs[0]), _receipt(base_jobs[1])]),
        {
            "stage": "receipt-validation",
            "outcome": "accept",
            "coverage": {"plannedJobs": "2", "receipts": "2", "ordered": True},
        },
        origin,
    )
    for field, replacement in (
        ("height", 281),
        ("parentHash", "foreign-parent"),
        ("blockHash", "foreign-block"),
        ("rawSha256", "foreign-raw"),
        ("profileSha256", "foreign-profile"),
    ):
        substituted = dict(base_jobs[0])
        substituted[field] = replacement
        yield _case(
            f"transition-receipt-{field.lower()}-substitution",
            "transition",
            "operation:validation:nu6-continuous",
            _receipt_input([_receipt(substituted), _receipt(base_jobs[1])]),
            {
                "stage": "receipt-validation",
                "outcome": "reject",
                "reason": "receipt-binding",
                "bindingField": field,
                "state": "candidate-not-installed",
            },
            origin,
        )
    yield _case(
        "transition-receipt-missing",
        "transition",
        "operation:validation:nu6-continuous",
        _receipt_input([_receipt(base_jobs[0])]),
        {
            "stage": "receipt-validation",
            "outcome": "reject",
            "reason": "missing-receipt",
            "state": "candidate-not-installed",
        },
        origin,
    )
    yield _case(
        "transition-receipt-duplicate",
        "transition",
        "operation:validation:nu6-continuous",
        _receipt_input([_receipt(base_jobs[0]), _receipt(base_jobs[1]), _receipt(base_jobs[1])]),
        {
            "stage": "receipt-validation",
            "outcome": "reject",
            "reason": "duplicate-receipt",
            "state": "candidate-not-installed",
        },
        origin,
    )
    yield _case(
        "transition-receipt-reordered",
        "transition",
        "operation:validation:nu6-continuous",
        _receipt_input([_receipt(base_jobs[1]), _receipt(base_jobs[0])]),
        {
            "stage": "receipt-validation",
            "outcome": "reject",
            "reason": "receipt-order",
            "state": "candidate-not-installed",
        },
        origin,
    )
    foreign = _job("scripts", tx_index=2)
    foreign["blockHash"] = "foreign-block"
    yield _case(
        "transition-receipt-foreign-job",
        "transition",
        "operation:validation:nu6-continuous",
        _receipt_input([_receipt(base_jobs[0]), _receipt(foreign)]),
        {
            "stage": "receipt-validation",
            "outcome": "reject",
            "reason": "foreign-receipt",
            "state": "candidate-not-installed",
        },
        origin,
    )
    yield _case(
        "transition-receipt-negative-primitive",
        "transition",
        "operation:validation:nu6-continuous",
        _receipt_input([_receipt(base_jobs[0]), _receipt(base_jobs[1], ok=False, code="script")]),
        {
            "stage": "receipt-validation",
            "outcome": "reject",
            "reason": "negative-primitive-result",
            "state": "candidate-not-installed",
        },
        origin,
    )
    yield _case(
        "transition-rejection-does-not-contaminate-continuation",
        "transition",
        "operation:validation:nu6-continuous",
        {
            "schema": SCHEMA,
            "scope": _scope(
                "both prepared plans are valid except for the designated script failure on each rejected attempt",
                "all successful receipt payloads are supplied opaque component values",
                excludes=["durable restart behavior", "native cryptography", "full history"],
            ),
            "op": "worker-rejection-continuation",
            "stateBefore": {
                "height": 280,
                "tip": "parent-280",
                "utxo": _state_utxo("parent-spend:0", "1", origin_height=150),
            },
            "rejectingCandidate": "bad-281",
            "healthyCandidate": "healthy-281",
            "rejectedAttempts": 2,
        },
        {
            "stage": "worker-sequence",
            "outcome": "accept",
            "steps": [
                *[{
                    "candidate": "bad-281",
                    "outcome": "reject",
                    "reason": "negative-primitive-result",
                    "state": "not-installed",
                    "pending": "cleared",
                    "stateUnchanged": True,
                    "parentUtxoPresent": True,
                    "candidateUtxoPresent": False,
                } for _ in range(2)],
                {
                    "candidate": "healthy-281",
                    "outcome": "accept",
                    "stateAfter": {
                        "height": 281,
                        "tip": "healthy-281",
                        "parentUtxoPresent": False,
                        "candidateUtxoPresent": True,
                        "candidateUtxosChanged": True,
                    },
                },
            ],
        },
        origin,
    )


def _seed_slug(seed: int) -> str:
    return f"s{seed}" if seed >= 0 else f"n{-seed}"


def _next_lcg(state: int) -> int:
    return (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)


def _generated_transparent(seed: int, ordinal: int, value: int) -> Json:
    first_output = 5 + value % 40
    unspendable = 1 + (value >> 8) % 20
    second_output = first_output - 1
    parent_value = first_output + unspendable + 2
    candidate_height = 200 + (ordinal % 70)
    slug = _seed_slug(seed)
    parent_point = f"generated-parent-{slug}-{ordinal}:0"
    tx_a = f"generated-a-{slug}-{ordinal}"
    tx_b = f"generated-b-{slug}-{ordinal}"
    mode = ("accepted-chain", "forward-reference", "duplicate-use", "unspendable-reference")[value % 4]
    parent = _state_utxo(parent_point, str(parent_value), origin_height=150)
    unrelated = _state_utxo(
        f"generated-unrelated-{slug}-{ordinal}:7",
        str(1 + (value >> 16) % 30),
        origin_height=149,
    )
    first = _ordinary(tx_a, [parent_point], [_out(str(first_output)), _out(str(unspendable), "op-return")])
    second_input = {
        "accepted-chain": f"{tx_a}:0",
        "forward-reference": f"{tx_a}:0",
        "duplicate-use": parent_point,
        "unspendable-reference": f"{tx_a}:1",
    }[mode]
    second = _ordinary(tx_b, [second_input], [_out(str(second_output))])
    transactions = [first, second]
    if mode == "forward-reference":
        transactions = [second, first]
    input_record = _transparent_input(
        op="transparent-ordered-utxo",
        candidate_height=candidate_height,
        utxos=[parent, unrelated],
        transactions=transactions,
        assumptions=["ordinary transaction syntax and scripts are valid", "op-return is unspendable", "the candidate has a valid preceding coinbase"],
    )
    input_record["generator"] = {
        "name": "transition-cases-lcg-v1",
        "seed": str(seed),
        "ordinal": ordinal,
        "mode": mode,
    }
    if mode == "accepted-chain":
        expected: Json = {
            "stage": "state-preparation",
            "outcome": "accept",
            "feeTotal": "3",
            "utxosAfter": _canonical_utxos([
                unrelated,
                _state_utxo(f"{tx_b}:0", str(second_output), origin_height=candidate_height, origin_version=5),
            ]),
        }
    else:
        expected = {
            "stage": "state-preparation",
            "outcome": "reject",
            "reason": "forward-or-missing-utxo",
            "state": "not-installed",
            "stateUnchanged": True,
            "utxosAfter": _canonical_utxos([parent, unrelated]),
        }
    return _case(
        f"generated-transparent-{slug}-{ordinal}",
        "transparent",
        "obligation:transparent:non-null-prevout-unique-prior-utxo",
        input_record,
        expected,
        _origin(
            pinned=["rule:transparent:state-transition", "IBR-DUPLICATES"],
            derivation="Generated modes independently model accepted same-block resolution, forward references, double use, and an unspendable indexed output. Each expectation compares the entire canonical finite table rather than only fees or entry count.",
            scope="Generated finite-footprint component; no candidate or reference helper constructs its expected result.",
        ),
    )


def _generated_upgrade(seed: int, ordinal: int, value: int) -> Json:
    heights = (279, 280, 281, 295, 296, 297, 411, 412, 413, 419, 420, 421, 479, 480)
    height = heights[value % len(heights)]
    parent = height - 1
    if height == NU7_ACTIVATION:
        branch = NU6_3_BRANCH
        expected: Json = {
            "stage": "prepare",
            "outcome": "unsupported",
            "reason": "nu7",
            "nativeJobs": [],
            "state": "not-installed",
            "selectedHeight": NU7_ACTIVATION,
            "claimedHeight": NU7_ACTIVATION,
        }
    else:
        era, correct = (
            ("nu5", NU5_BRANCH) if height < NU6_ACTIVATION else
            ("nu6", NU6_BRANCH) if height < NU6_1_ACTIVATION else
            ("nu6-1", NU6_1_BRANCH) if height < NU6_2_ACTIVATION else
            ("nu6-2", NU6_2_BRANCH) if height < NU6_3_ACTIVATION else
            ("nu6-3", NU6_3_BRANCH)
        )
        branch = correct if (value >> 9) & 1 else (NU6_BRANCH if correct == NU5_BRANCH else NU5_BRANCH)
        if branch == correct:
            expected = {
                "stage": "policy-selection",
                "outcome": "accept",
                "policy": {
                    "era": era,
                    "branchId": correct,
                    "format": "v5",
                    "historyReset": height in (NU6_ACTIVATION, NU6_1_ACTIVATION, NU6_2_ACTIVATION,
                                                NU6_3_ACTIVATION),
                },
            }
        else:
            expected = {
                "stage": "prepare",
                "outcome": "reject",
                "reason": "transaction-version",
                "selectedBranchId": correct,
                "state": "not-installed",
            }
    input_record = _upgrade_input(parent_height=parent, candidate_height=height, branch=branch)
    input_record["generator"] = {"name": "transition-cases-lcg-v1", "seed": str(seed), "ordinal": ordinal}
    return _case(
        f"generated-upgrade-{_seed_slug(seed)}-{ordinal}",
        "upgrade",
        "rule:upgrades:effective-selection",
        input_record,
        expected,
        _origin(
            pinned=["ZIP 200", "ZIP 253", "ZIP 255", "ZIP 257", "ZIP 258", "ZIP 259",
                    "configured-regtest-nu63 activation table"],
            derivation="Choose before, activation, continuation, and unsupported-cutoff candidate heights first, then derive branch acceptance from the candidate context rather than any transaction claim.",
            scope="Generated policy and branch component; cryptographic authorization is supplied.",
        ),
    )


def _generated_transition(seed: int, ordinal: int, value: int) -> Json:
    jobs = [_job("scripts", tx_index=0), _job("scripts", tx_index=1)]
    mode = ("success", "missing", "duplicate", "reordered", "foreign", "negative")[value % 6]
    if mode == "success":
        receipts = [_receipt(jobs[0]), _receipt(jobs[1])]
        expected: Json = {"stage": "receipt-validation", "outcome": "accept", "coverage": {"plannedJobs": "2", "receipts": "2", "ordered": True}}
    elif mode == "missing":
        receipts = [_receipt(jobs[0])]
        expected = {"stage": "receipt-validation", "outcome": "reject", "reason": "missing-receipt", "state": "candidate-not-installed"}
    elif mode == "duplicate":
        receipts = [_receipt(jobs[0]), _receipt(jobs[1]), _receipt(jobs[1])]
        expected = {"stage": "receipt-validation", "outcome": "reject", "reason": "duplicate-receipt", "state": "candidate-not-installed"}
    elif mode == "reordered":
        receipts = [_receipt(jobs[1]), _receipt(jobs[0])]
        expected = {"stage": "receipt-validation", "outcome": "reject", "reason": "receipt-order", "state": "candidate-not-installed"}
    elif mode == "foreign":
        foreign = dict(jobs[1])
        foreign["profileSha256"] = "foreign-profile"
        receipts = [_receipt(jobs[0]), _receipt(foreign)]
        expected = {"stage": "receipt-validation", "outcome": "reject", "reason": "receipt-binding", "state": "candidate-not-installed"}
    else:
        receipts = [_receipt(jobs[0]), _receipt(jobs[1], ok=False, code="script")]
        expected = {"stage": "receipt-validation", "outcome": "reject", "reason": "negative-primitive-result", "state": "candidate-not-installed"}
    input_record = _receipt_input(receipts)
    input_record["generator"] = {"name": "transition-cases-lcg-v1", "seed": str(seed), "ordinal": ordinal, "mode": mode}
    return _case(
        f"generated-transition-{_seed_slug(seed)}-{ordinal}",
        "transition",
        "operation:validation:nu6-continuous",
        input_record,
        expected,
        _origin(
            pinned=["operation:validation:nu6-continuous", "ZIP 200 Block validation"],
            derivation="A generated completion is accepted only for exactly ordered, identity-equal, successful receipts; all other modes preserve the candidate state.",
            scope="Generated receipt-contract component over supplied opaque primitive payloads.",
        ),
    )


def _generated_case(seed: int, ordinal: int, state: int) -> Json:
    family = ordinal % 3
    if family == 0:
        return _generated_transparent(seed, ordinal, state)
    if family == 1:
        return _generated_upgrade(seed, ordinal, state)
    return _generated_transition(seed, ordinal, state)


def iter_cases(*, seed: int, generated: int) -> Iterator[Json]:
    """Yield fixed witnesses then ``generated`` cases for each of three domains.

    The interleaving makes the seed prefix stable as the budget increases.
    """
    if isinstance(seed, bool) or not isinstance(seed, int):
        raise ValueError("seed must be an integer")
    if isinstance(generated, bool) or not isinstance(generated, int) or not 0 <= generated <= MAX_GENERATED_CASES:
        raise ValueError(f"generated must be between 0 and {MAX_GENERATED_CASES}")

    seen: set[str] = set()
    for factory in (_upgrade_cases, _orchard_restriction_cases, _orchard_length_cases, _history_cases,
                    _transparent_cases, _receipt_cases):
        for case in factory():
            if case["id"] in seen:
                raise ValueError(f"duplicate case id: {case['id']}")
            seen.add(case["id"])
            yield case

    state = seed & ((1 << 64) - 1)
    for ordinal in range(3 * generated):
        state = _next_lcg(state)
        case = _generated_case(seed, ordinal, state)
        if case["id"] in seen:
            raise ValueError(f"duplicate case id: {case['id']}")
        seen.add(case["id"])
        yield case
