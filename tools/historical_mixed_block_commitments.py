"""Bounded qualification of original mixed block construction and its checked consumer."""
from __future__ import annotations

from collections import Counter
from collections.abc import Iterable, Iterator
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import shlex
import sys
from tempfile import TemporaryDirectory

from historical_v5_bytes import _dump, _expect_refusal, _strict_equal, _strict_load
from historical_note_tree_reference import DEPTH, EMPTY_VECTOR_LE, compression_request, read_node
from integrity import read_contract
import mixed_block_cases as fixtures
import mixed_block_reference as reference
from observations import canonical_hash, identity, source_closure
import orchard_action_balance_mutation as action_balance
import orchard_action_context as action_context
import orchard_action_omission as action_omission
import orchard_action_prepared as action_prepared
import orchard_action_relation as action_relation
import orchard_action_wiring_mutation as action_wiring
from orchard_action_evidence import FAMILIES as ACTION_SOURCE_FAMILIES
from orchard_action_mutation import ID as ACTION_INSTANCE_MUTATION
from qualification import (PartialQualification, QualificationError, require, run_action_source_refusal, run_process,
                           run_unittest_controls)

GATE = "mixed-v1-v6-block-commitments"
TARGET = "mixed_block_commitments_probe"
ZEBRA_TARGET = "mixed-block-zebra-observe"
ACCOUNTING_SOURCE = "cross_pool_accounting_source_probe"
ACCOUNTING_PROBE = "cross_pool_accounting_probe"
ACTION_WITNESS = "orchard_action_witness"
ACTION_PRIMITIVES = "orchard_action_primitives"
ACTION_CONTEXT_GENERATOR = "historical-nu5-fixture"
ACTION_SPEND_SLOTS = "orchard-action-per-slot"
ACTION_SLOT_CONTROLS = "orchard-action-slot-inventory-controls"
ACTION_DEPENDENCIES = "orchard-action-consumer-dependencies"
ACTION_GENERATION = "orchard-action-known-generation"
ACTION_PROOF_MODELS = "orchard-action-model-counterexamples"
ACTION_SOURCE_REFUSAL = "orchard-action-native-source-check-refusal"
ACTION_SOURCE_TEST = "nu5_primitives::action_tests::original_action_component_rejects_reordered_source_signatures"
_AUTHORIZATION = "Zcash.Validation.Historical.ActionAuthorization."
_OBSERVED = "Zcash.Validation.Historical.UtxoProvenance.MixedStepObservation."
_PROVENANCE = "Zcash.Validation.Historical.UtxoProvenance."
ACTION_CONSUMERS = frozenset({
    "Tests.OrchardActionConsumers.original_action", "Tests.OrchardActionConsumers.ordinary_both",
    "Tests.OrchardActionConsumers.installed_both",
    "Tests.OrchardActionConsumers.shielded_both",
    *(_PROVENANCE + name for name in (
        "MixedExecutionHistory.sourceShieldedHistory", "MixedExecutionHistory.shieldedInventories",
        "FixedNoteHistory.checkedTrees", "FixedNoteHistory.anchorTree", "FixedNoteHistory.acceptedCut",
        "FixedNoteStep.verifiedCheckedActionAt", "FixedNoteStep.checkedActionContribution",
        "FixedNoteStep.installedLeaf", "FixedNoteHistory.checkedPublication_refusal",
    )),
    *(_OBSERVED + name for name in ("actionAuthorization", "actionComposition", "actionInstalledDeltas")),
    *(_AUTHORIZATION + name for name in ("AcceptedUse.hiddenBalance", "installed_action_deltas",
                                        "buildPlan_sound", "buildPlan_complete", "canonical_verify_jobs",
                                        "SourcePlan.instanceAt", "accepted_use_of_receipt")),
})
ACTION_MODELS = frozenset("Tests.OrchardActionStatement." + name for name in (
    "modelPreNu62", "modelFixedPreNu63", "modelPostNu63", "instanceOrderAndArity",
    "oldNoteSeparates", "newNoteSeparates", "addressSeparates", "merkleSeparates",
    "commitmentSeparates", "nullifierSeparates", "spendAuthoritySeparates", "enableSpendSeparates",
    "enableOutputSeparates", "exceptionalCommitmentsAndAddress", "exceptionalMerkleHash", "dummyEnabledSpend",
    "crossAddressSeparatesDummyBase", "crossAddressSeparatesDummyTransmission",
    "fieldBoundary", "pointEncodingsAndNonidentity", "noncanonicalPointX", "nonCurveXStillAField",
    "nonexceptionalConclusions", "dummyWithDisabledFlags", "crossAddressPermittedDummyPostNu63",
    "crossAddressPermittedDummyPreNu63", "authorizationKeyBothSigns", "valueAndRandomnessDomains",
    "canonicalScalarSeparates", "nullifierReducesInBaseFieldBeforeLift", "newNoteRhoIsPublicNullifier",
    "noteCommitMessageOrder", "merkleOrderAndNoncanonical", "bindingKeySignAndMultiplicity",
    "presentZeroCanHaveGrossFlow", "oppositePoolErrorsMustNotCancel", "residualSharpSingleAction",
    "smallModelNoWrapRequired",
))
_ACTION_GENERATION_FIXTURES = (("orchard-v5", "orchard", 5), ("ironwood-v6", "ironwood", 6),
                               ("ironwood-output-only", "ironwood", 6))
_ACTION_GENERATION_STAGES = (
    ("original", None), ("wrong-spend-signature", "spend-authorization"),
    ("wrong-spend-signature-1", "spend-authorization"),
    ("wrong-binding-signature", "binding-authorization"), ("wrong-anchor", "aggregate-proof"),
    ("wrong-message", "binding-authorization"),
)
POOL_ACCOUNTING_FAMILIES = {
    "cross-pool-complete-inventory", "cross-pool-gross-net", "cross-pool-checked-stages",
    "cross-pool-authoritative-projection", "cross-pool-installed-roles", "cross-pool-source-mutations",
    "cross-pool-coupled-mutation", "cross-pool-stage-mutations", "cross-pool-installed-mutations",
    "cross-pool-evidence-controls",
}
POOL_MIXED_FAMILIES = {
    "cross-pool-mixed-source-inventory", "cross-pool-mixed-original-route", "cross-pool-mixed-native-positive",
    "cross-pool-mixed-state-association", "cross-pool-mixed-late-refusal-retry", "cross-pool-mixed-evidence-controls",
    "cross-pool-mixed-state-mutations", "cross-pool-mixed-exact-state-reference",
} | ACTION_SOURCE_FAMILIES | action_context.FAMILIES
POOL_CONSUMERS = {
    "Zcash.Chain.Historical.SourcePreparedStep.ledgerDelta",
    "Zcash.Chain.Historical.SourcePreparedStep.poolComposition",
    "Zcash.Chain.Historical.SourcePreparedStep.orchard_empty",
    "Zcash.Chain.Historical.SourcePreparedStep.ironwood_empty",
    "Zcash.Validation.Historical.PoolStateEffects.sourceInstalledPoolEffects_of_source",
    "Zcash.Validation.Historical.UtxoProvenance.MixedStepObservation.poolComposition",
    "Zcash.Validation.Historical.MixedBlockValidation.validateExact_success_poolComposition",
    "Zcash.Validation.Historical.MixedBlockValidation.staged_success_poolComposition",
    "Zcash.Validation.Historical.UtxoProvenance.MixedStepObservation.poolContext",
    "Zcash.Validation.Historical.UtxoProvenance.MixedExecutionHistory.poolHistory",
}
POOL_DEPENDENCIES = "cross-pool-consumer-dependencies"
NOTE_PREFLIGHT_FAMILY = "mixed-block-note-preflight-continuations"
SHIELDED_HISTORY_FAMILY = "mixed-block-genuine-shielded-history"
FAMILIES = {
    "mixed-block-source", "mixed-block-transaction-tree", "mixed-block-authorization-tree", "mixed-block-combined",
    "mixed-block-policy", "mixed-block-admission", "mixed-block-zebra", "mixed-block-transport",
    "mixed-block-noninterference", "mixed-block-mutations", "mixed-block-omission-controls",
    "mixed-block-observation-poisons", "mixed-block-continuation", "mixed-block-continuation-reset-control",
    "mixed-block-v6-context", "mixed-block-v6-zebra", "mixed-block-v6-controls",
    "mixed-block-v6-continuation", "mixed-block-v6-continuation-reset-control",
    "mixed-block-received-at", "mixed-block-v5-orchard-admission", "mixed-block-history-receipts",
    "mixed-block-history-stream-recovery", "mixed-block-history-bypasses", "mixed-block-v6-common-mode",
    "mixed-block-verified-note-installation", "mixed-block-note-comparison-continuations",
    NOTE_PREFLIGHT_FAMILY,
    SHIELDED_HISTORY_FAMILY,
    "mixed-block-full-checked-shielded-history", "mixed-block-shielded-history-adequacy",
    "mixed-block-context-evidence-controls", "mixed-block-v6-sha256d",
    *POOL_ACCOUNTING_FAMILIES, *POOL_MIXED_FAMILIES, POOL_DEPENDENCIES,
    ACTION_DEPENDENCIES, ACTION_GENERATION, ACTION_PROOF_MODELS, ACTION_INSTANCE_MUTATION, ACTION_SOURCE_REFUSAL,
    ACTION_SPEND_SLOTS, ACTION_SLOT_CONTROLS, action_relation.MUTATION_ID, action_wiring.CLAUSE_ID,
    *action_prepared.FAMILIES, action_prepared.STREAM_CONTROLS, *action_omission.FAMILIES,
    action_omission.UNIT_CONTROLS, *action_relation.FAMILIES, *action_balance.REQUIRED_FAMILIES, action_balance.OMISSION_ID,
}

# Required IDs belong to the consumer independently of the case generator.
SOURCE_CASES = {
    "mixed-count-0-empty", "mixed-count-1-v1", "mixed-count-2-pre-v5", "mixed-count-3-pre-v5",
    "mixed-count-5-all-formats", "mixed-count-8-repeated-v5", "mixed-duplicate-not-tail", "mixed-offset-exact",
    "mixed-trailing-refusal", "mixed-late-malformed-refusal", "mixed-v5-dto-refusal",
    "mixed-nested-noncanonical-compact", "mixed-fingerprint-leading-zero", "mixed-v6-malformed-refusal",
    "mixed-auth-only-change-before", "mixed-auth-only-change-after", "mixed-parent-context-old",
    "mixed-parent-context-new", "mixed-native-zebra-test-842421", "mixed-resource-limit",
    "mixed-count-1-v6", "mixed-v5-v6", "mixed-legacy-v5-v6", "mixed-count-8-repeated-v6",
    "mixed-count-1-v5",
    "mixed-v6-nonempty-pools", "mixed-v6-offset-exact", "mixed-v6-auth-only-change-before", "mixed-v6-auth-only-change-after",
    "mixed-v6-indexed-positive", "mixed-v6-unknown-group-refusal", "mixed-unflagged-v6-effective-v2",
    "mixed-v6-orchard-dto-refusal", "mixed-v6-ironwood-dto-refusal", "mixed-v6-late-malformed-refusal",
}
COUNT_CASES = {f"mixed-count-{n}-{suffix}": n for n, suffix in (
    (1, "v1"), (1, "v5"), (1, "v6"), (2, "pre-v5"), (3, "pre-v5"), (5, "all-formats"),
    (8, "repeated-v5"), (8, "repeated-v6"))}
REFUSALS = {
    "mixed-count-0-empty": ("authorization", "empty-leaves"), "mixed-trailing-refusal": ("source", "trailing-bytes"),
    "mixed-late-malformed-refusal": ("source", "truncated"),
    "mixed-v6-malformed-refusal": ("source", "truncated"),
    "mixed-v6-unknown-group-refusal": ("source", "unsupported-version"),
    "mixed-v6-late-malformed-refusal": ("source", "truncated"),
    "mixed-v6-orchard-dto-refusal": ("dto", "orchard-flags"),
    "mixed-v6-ironwood-dto-refusal": ("dto", "ironwood-flags"),
    "mixed-v5-dto-refusal": ("dto", "orchard-flags"), "mixed-resource-limit": ("resource", "raw-limit"),
    "mixed-nested-noncanonical-compact": ("source", "noncanonical-compact"),
}
OCCURRENCE_REFUSALS = {
    "mixed-late-malformed-refusal": 1, "mixed-v5-dto-refusal": 1,
    "mixed-v6-unknown-group-refusal": 1,
    "mixed-nested-noncanonical-compact": 0, "mixed-v6-malformed-refusal": 1,
    "mixed-v6-orchard-dto-refusal": 2, "mixed-v6-ironwood-dto-refusal": 2, "mixed-v6-late-malformed-refusal": 2,
}
RECEIVED_TOO_EARLY = "mixed-block-nu63-received-too-early"
RAW_V5_REFUSALS = {
    "mixed-block-nu63-v5-orchard-inflow": "orchard-restricted",
    "mixed-block-nu63-v5-orchard-coinbase": "coinbase",
}
HISTORY_SHAPE = "mixed-block-v6-history-native-shape"
HISTORY_DISAGREEMENT = "mixed-block-v6-history-disagreement"
HISTORY_STREAMS = {
    "mixed-block-v6-history-parent-foreign-echo": (0, "foreign"),
    "mixed-block-v6-history-next-malformed": (1, "malformed"),
    "mixed-block-v6-history-next-eof": (1, "eof"),
}
REVIEW_CONTEXTS = {RECEIVED_TOO_EARLY, *RAW_V5_REFUSALS, HISTORY_SHAPE, HISTORY_DISAGREEMENT, *HISTORY_STREAMS}
H424 = "configured-regtest-nu63-h424-dual-v6-orchard-ironwood"
H425 = "mixed-block-nu63-v6-combined-receipt-followup"
NOTE_COMPARISON_CONTROLS = {
    "mixed-block-note-activation-root-disagreement": (420, "ironwoodRoot"),
    "mixed-block-note-continuation-frontier-disagreement": (424, "ironwoodFrontier"),
}
NOTE_PREFLIGHT_CASES = {f"mixed-block-note-preflight-{pool}-{fault}": (pool, fault)
                        for pool in ("orchard", "ironwood") for fault in ("large", "full")}

CONTEXT_CASES = {
    "configured-regtest-nu5-h34-mixed-v4-v5", "mixed-block-heartwood-sentinel", "mixed-block-canopy-old-parent",
    "mixed-block-nu5-before", "mixed-block-nu5-at", "mixed-block-nu5-after-all-pre-v5", "mixed-block-nu5-wrong-branch",
    "mixed-block-nu6-reset-old-parent", "mixed-block-missing-parent", "mixed-block-foreign-parent",
    "mixed-block-header-transaction-root", "mixed-block-nonzero-terminator", "mixed-block-native-combined-receipt-poison",
    "mixed-block-native-combined-receipt-healthy", "mixed-block-native-combined-receipt-followup",
    "mixed-block-live-continuation", "mixed-block-live-continuation-reset-control", "mixed-block-echo-truthful",
    "configured-regtest-nu63-h420-v6-ironwood", "configured-regtest-nu63-h422-mixed-v5-v6",
    "configured-regtest-nu63-h424-dual-v6-orchard-ironwood", "configured-regtest-nu7-h481-mixed-v5-v6",
    "mixed-block-nu63-v6-wrong-branch", "mixed-block-v6-header-transaction-root",
    "mixed-block-v6-nonzero-terminator", "mixed-block-v6-foreign-parent", "mixed-block-v6-missing-parent",
    "mixed-block-nu63-v6-combined-receipt-poison", "mixed-block-nu63-v6-combined-receipt-healthy",
    "mixed-block-nu63-v6-combined-receipt-followup", "mixed-block-nu63-v6-live-continuation",
    "mixed-block-nu63-v6-live-continuation-reset-control",
    "configured-regtest-nu63-h419-before-v6-activation", "mixed-block-nu63-activation-child-history-root",
    "mixed-block-nu63-v6-before-activation", "mixed-block-nu7-v4-post-activation",
    "mixed-block-nu63-v5-wrong-branch",
    *REVIEW_CONTEXTS, *NOTE_COMPARISON_CONTROLS, *NOTE_PREFLIGHT_CASES,
    "shielded-history-nu63-h419", "shielded-history-nu63-h420-reset", "shielded-history-nu63-h422",
    "shielded-history-nu63-h424", "shielded-history-nu63-h425-continuation",
    "shielded-history-nu7-h480-reset", "shielded-history-nu7-h481",
    "checked-shielded-genesis", "checked-shielded-orchard-parent", "checked-shielded-orchard-activation",
    "checked-shielded-fixed-v5-coinbase", "checked-shielded-multiple-orchard", "checked-shielded-zero-balance",
    "checked-shielded-ironwood-parent", "checked-shielded-ironwood-activation", "checked-shielded-v5-after-activation",
    "checked-shielded-live-refusal", "checked-shielded-mixed-replacement", "checked-shielded-live-successor",
    "checked-shielded-nu7-reset", "checked-shielded-nu7-successor", "checked-shielded-full-route",
    "checked-shielded-omitted-transition", "checked-shielded-compatibility-substitution",
    "checked-shielded-fabricated-success", "checked-shielded-foreign-occurrence",
    "checked-shielded-dormant-case-substitution", "checked-shielded-duplicate-transition",
    "shielded-history-source-countermodels", "shielded-history-arbitrary-parent-premise",
    "shielded-history-opaque-append-premise",
}
V6_COMPLETIONS = {
    "configured-regtest-nu63-h420-v6-ironwood": ("configured-regtest-nu63", 420, (), ("ironwood",)),
    "configured-regtest-nu63-h422-mixed-v5-v6": ("configured-regtest-nu63", 422, ("v5",), ()),
    "configured-regtest-nu63-h424-dual-v6-orchard-ironwood": ("configured-regtest-nu63", 424, (), ("orchard", "ironwood")),
    "configured-regtest-nu7-h481-mixed-v5-v6": ("configured-regtest-nu7", 481, ("v5",), ()),
}
MUTATION_CASES = {
    "mixed-mutation-literals-positive", "mixed-v5-identity-replaced-with-authorization",
    "mixed-occurrence-reassociated", "mixed-authorization-padding", "mixed-combined-parent-composition",
    "mixed-pre-v5-placeholder-coupled", "mixed-combined-receipt-bypass",
    "mixed-fingerprint-header-representation-coupled",
    "mixed-v6-authorization-placeholder", "mixed-v6-single-sha-transaction-id", "mixed-v6-omit-late-occurrence",
    "mixed-v6-copy-next-occurrence", "mixed-v6-version-scope-cross-tag", "mixed-v6-crossed-identity-authorization",
    "mixed-v6-preflight-bypass", "mixed-v6-stale-refusal", "mixed-v6-contextual-header-bypass",
    "mixed-v6-authorization-source-exec-coupled",
    "mixed-v6-authorization-leaf-whole-block-coupled", "mixed-v6-sha256d-transaction-id",
    "mixed-v6-history-installation-bypass", "mixed-v6-history-stream-retirement-bypass",
    ACTION_INSTANCE_MUTATION,
}
# Keep legacy SHA and block authorization attacks. Also target an inherited
# transaction-tree role in the last of two independently distinguished V6s.
TRANSPORT_TARGETS = {"sha": (1, "transactions:second"), "blake": (2, "blockAuthParent"), "zip229": (2, "v5Header")}
_OLD_FAULTS = {"missing": "cardinality", "duplicate": "echo", "reordered": "echo",
               "foreign": "echo", "width": "width", "false-digest": None}
TRANSPORT_FAULTS = {**_OLD_FAULTS, "v5-echo": "echo", "other-occurrence": "echo"}
TRANSPORT_CONTROLS = {f"mixed-{primitive}-{fault}": (primitive, fault)
                      for primitive in TRANSPORT_TARGETS
                      for fault in (TRANSPORT_FAULTS if primitive == "zip229" else _OLD_FAULTS)}

_REPEATED = "mixed-count-8-repeated-v5"
_MULTI_V6 = "mixed-legacy-v5-v6"
_COMBINED = "mixed-parent-context-old"
OBSERVATION_CONTROLS = {
    "mixed-omitted-case": (_REPEATED, None),
    "mixed-duplicate-case": (_REPEATED, None),
    "mixed-omit-blockAuthParent": (_COMBINED, ".trace"),
    "mixed-omit-blockCommitment": (_COMBINED, ".trace"),
    "mixed-coordinate-corrected-donor": (_REPEATED, ".block.transactions[5]"),
    "mixed-foreign-time": (_REPEATED, ".block.time"),
    "mixed-foreign-transactions": (_REPEATED, ".block.transactions[7]"),
    "mixed-missing-terminator": (_COMBINED, ".combined"),
    "mixed-omit-multi-v6": (_MULTI_V6, None),
    "mixed-v5-only-substitute": (_MULTI_V6, ".block"),
    "mixed-v6-coordinate-corrected-donor": (_MULTI_V6, ".block.transactions"),
    "mixed-nonzero-terminator": (_COMBINED, ".combined"),
    "mixed-swapped-roots": (_COMBINED, ".combined"),
    "mixed-transaction-root": (_COMBINED, ".combined"),
}
RESULT_FIELDS = (
    "block", "span", "headerSpan", "countSpan", "occurrences", "transactionRoot", "authorizationRoot",
    "legacyTailMutated", "duplicateTxids",
)
NATIVE_FIELDS = ("block", "transactionRoot", "authorizationRoot", "combined")


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[dict]:
    del archives
    paths = [root / item for item in (
        "Cargo.lock", "crates/offline-native/Cargo.lock", "requirements/vendor-zebra.json",
        "requirements/current-contract.json", "toolchains.lock.toml", "atlas/source/source.lock.json",
        "atlas/source/zcash-zips-source/zips/zip-0244.rst", "atlas/source/zcash-zips-source/protocol/protocol.tex",
        "atlas/source/zcash-zips-source/zips/zip-0229.md",
        "vendor/zebra/zebra-test/src/vectors/block-test-1-842-421.txt",
        "profiles/configured-regtest-nu5.json", "profiles/configured-regtest-nu6.json",
        "profiles/configured-regtest-nu63.json", "profiles/configured-regtest-nu7.json",
    )]
    if assets is not None:
        paths.extend(assets / "corpora" / era / name for era in ("nu5", "nu6", "nu63", "nu7")
                     for name in ("manifest.json", "prefix.index.jsonl", "controls.index.jsonl"))
        paths.extend(assets / f"corpora/nu63/blocks/{height:010}.raw" for height in (420, 422, 424))
    return [identity(path) for path in paths]


def bind_inputs(root: Path, assets: Path | None, executables: list[Path], reports: list[Path], *, source: str) -> dict:
    selected = root / "requirements/current-contract.json"
    return {"contract": read_contract(selected)["digest"], "source": source,
            "inputs": input_identities(root, assets, None) + [identity(path) for path in reports],
            "executables": [identity(path, executable=True) for path in executables]}


def require_current_bindings(binding: dict, *, contract: str, source: str) -> None:
    require(binding["contract"] == contract and binding["source"] == source, "selected contract or source closure differs")
    for key in ("inputs", "executables"):
        for file in binding[key]:
            require(identity(Path(file["path"]), executable=key == "executables") == file,
                    f"bound {key} identity changed: {file['path']}")


def mixed_result(request: dict) -> dict:
    """Independent expectation in the Lean transport schema; no provider data."""
    common = {"request": request, "provider": "lean-staged"}
    try:
        answer = reference.evaluate(request)
    except reference.ReferenceError as refusal:
        ordinal = {} if refusal.ordinal is None else {"ordinal": refusal.ordinal}
        return {**common, "status": "refused", "trace": [], "kind": refusal.kind, "code": refusal.code, **ordinal}
    return {**common, "status": "ok", **{field: answer[field] for field in RESULT_FIELDS},
            "combined": answer["combinedCommitment"], "trace": reference.expected_trace(request, answer)}

def compare_result(expected: dict, observed: dict) -> None:
    _strict_equal(observed, expected, expected["request"]["id"])


def compare_native(expected: dict, observed: dict) -> None:
    require(expected["status"] == "ok", "native comparison requires supported original bytes")
    # The historical Zebra transport encodes every optional field, while the
    # Lean result omits absent values. Translate only the expectation, and
    # require all native keys (including nulls) on the wire.
    block = {**expected["block"], "transactions": [
        {"consensusBranchId": None, "authDigest": None, "orchard": None, "ironwood": None, **row}
        for row in expected["block"]["transactions"]
    ]}
    _strict_equal(observed, {"request": expected["request"], "provider": "zebra-production", "status": "ok",
                             **{field: expected[field] for field in NATIVE_FIELDS}, "block": block},
                  "Zebra complete block projection and roots")


def reconcile(expected: list[dict], observed: list[dict]) -> None:
    ids = [row["request"]["id"] for row in expected]
    actual = [row["request"]["id"] for row in observed]
    require(actual == ids and len(set(actual)) == len(actual), "observed mixed-block case inventory differs")
    for want, got in zip(expected, observed, strict=True):
        compare_result(want, got)


def _read_frames(path: Path, label: str) -> list[dict]:
    frames = [_strict_load(line, f"{label} frame {ordinal}")
              for ordinal, line in enumerate(path.read_text(encoding="utf-8").splitlines())]
    require(all(isinstance(frame, dict) for frame in frames), f"{label}: JSONL frame is not an object")
    return frames


def _dispatch(root: Path, output: Path, label: str, command: list[str], requests: list[dict],
              launches: list[dict], artifacts: list[dict]) -> None:
    query = output / f"{label}.stdin.jsonl"
    with query.open("x", encoding="utf-8") as stream:
        for request in requests:
            stream.write(json.dumps(request, separators=(",", ":")) + "\n")
    artifacts.append(identity(query))
    run_process(root, output, label, command, launches, timeout=100, stdin=query)


def _bound_frames(output: Path, label: str, command: list[str], requests: list[dict],
                  launch: dict, artifacts: list[dict]) -> list[dict]:
    _strict_equal(launch.get("label"), label, f"{label}.invocation")
    _strict_equal(launch.get("command"), command, f"{label}.command")
    _strict_equal(launch.get("exitCode"), 0, f"{label}.exitCode")
    require(launch.get("timedOut") is False, f"{label}: completed launch has no checked deadline")
    paths = {"stdin": output / f"{label}.stdin.jsonl", "stdout": output / f"{label}.stdout.log",
             "stderr": output / f"{label}.stderr.log"}
    for stream, path in paths.items():
        require(path.is_file() and not path.is_symlink() and launch.get(stream) == identity(path),
                f"{label}: {stream} identity is not bound to this launch")
    _strict_equal(_read_frames(paths["stdin"], label), requests, f"{label}.invocation requests")
    artifacts.extend(launch[stream] for stream in ("stdout", "stderr"))
    return _read_frames(paths["stdout"], label)


def invoke(root: Path, output: Path, label: str, command: list[str], requests: list[dict],
           launches: list[dict], artifacts: list[dict]) -> list[dict]:
    start = len(launches)
    _dispatch(root, output, label, command, requests, launches, artifacts)
    require(len(launches) == start + 1, f"{label}: missing or duplicate invocation")
    return _bound_frames(output, label, command, requests, launches[-1], artifacts)


def _require_controls(group: str, required, executed) -> None:
    counts = Counter(executed)
    missing, unexpected = required.keys() - counts.keys(), counts.keys() - required.keys()
    duplicate = {name for name, count in counts.items() if count > 1}
    require(not (missing or unexpected or duplicate), f"mixed-block {group} differ: "
            f"missing={sorted(missing)}, duplicate={sorted(duplicate)}, unexpected={sorted(unexpected)}")


def _resource_request(candidate: dict) -> dict:
    # Change only the solution encoding. This keeps the original later V6
    # after its complete prefix and exceeds the existing raw limit by one.
    request = candidate["request"]
    raw = bytes.fromhex(request["sourceHex"])
    count_and_body = raw[candidate["headerSpan"][1]:request["limit"]]
    length = 2_000_001 - 140 - 5 - len(count_and_body)
    source = raw[:140] + b"\xfe" + length.to_bytes(4, "little") + bytes(length) + count_and_body
    return {"id": "mixed-resource-limit", "job": 1001, "sourceHex": source.hex(),
            "start": 0, "limit": len(source), "parentHistoryRoot": None}


def _expected(originals: list[dict], native: list[dict], *, witnesses: dict | None = None) -> list[dict]:
    try:
        sites = fixtures.validate_cases(originals)
    except ValueError as error:
        raise QualificationError(str(error)) from error
    _require_controls("refusal witnesses", OCCURRENCE_REFUSALS, sites.keys())
    if witnesses is not None:
        witnesses.update(sites)
    cases = [case for case in [*originals, *native] if "request" in case]
    ids = [case["id"] for case in cases]
    supplemental = {"mixed-resource-limit", "mixed-count-1-v5"}
    require(len(ids) == len(set(ids)) and set(ids).isdisjoint(supplemental) and
            set(ids) | supplemental == SOURCE_CASES,
            "required mixed-block source case inventory differs")
    result = []
    for case in cases:
        request = case["request"]
        require(case["id"] == request["id"], "source case request id is not bound to its inventory member")
        raw = bytes.fromhex(request["sourceHex"])[request["start"]:request["limit"]]
        require(hashlib.sha256(raw).hexdigest() == case["rawSha256"], f"{request['id']}: original input identity differs")
        # The public pinned Zebra block is a parsing/root witness, not a
        # supplied parent state. Use a distinct explicit parent to compare
        # its production combined constructor on the same original block.
        if case["id"] == "mixed-native-zebra-test-842421":
            request = {**request, "parentHistoryRoot": "0123456789abcdef" * 4}
        site = sites.get(case["id"])
        if site is not None:
            want = {"request": request, "provider": "lean-staged", "status": "refused", "trace": [],
                    "kind": site["kind"], "code": site["code"], "ordinal": site["ordinal"]}
        else:
            want = mixed_result(request)
        if failure := REFUSALS.get(case["id"]):
            require(want["status"] == "refused" and (want["kind"], want["code"]) == failure,
                    f"{case['id']}: intended independent refusal is absent")
            _strict_equal(want.get("ordinal"), OCCURRENCE_REFUSALS.get(case["id"]), f"{case['id']}.independent ordinal")
        else:
            require(want["status"] == "ok", f"{case['id']}: independent source did not frame")
            _strict_equal([row["format"] for row in want["occurrences"]], case["expected"]["formats"], f"{case['id']}.formats")
            if anchor := case["expected"].get("anchors"):
                _strict_equal({"rawSha256": want["block"]["rawSha256"], "headerHash": want["block"]["hash"],
                               "transactionRoot": want["transactionRoot"], "authorizationRoot": want["authorizationRoot"],
                               "combinedCommitment": want["combined"]}, anchor, f"{case['id']}.literal")
        result.append(want)
    resource = _resource_request(next(row for row in result if row["request"]["id"] == _MULTI_V6))
    pure_resource = reference.evaluate(resource)
    require(pure_resource["block"]["rawSize"] == 2_000_001 and
            [occurrence["format"] for occurrence in pure_resource["occurrences"]][-2:] == ["v6", "v6"],
            "raw-limit witness must frame through its complete late V6")
    result.append({"request": resource, "provider": "lean-staged", "status": "refused", "trace": [],
                   "kind": "resource", "code": "raw-limit"})
    # Build the V5-only observation donor from an actual exact V5 occurrence,
    # not from a renamed all-format trace or an absent multi-V6 record.
    original = next(row for row in result if row["request"]["id"] == "mixed-count-5-all-formats")
    v5, = [item for item in original["occurrences"] if item["format"] == "v5"]
    raw = bytes.fromhex(original["request"]["sourceHex"])
    start, stop = v5["span"]
    single_v5 = raw[:original["headerSpan"][1]] + b"\x01" + raw[start:stop]
    result.append(mixed_result({"id": "mixed-count-1-v5", "job": 1002, "sourceHex": single_v5.hex(),
                                "start": 0, "limit": len(single_v5), "parentHistoryRoot": None}))
    jobs = [row["request"]["job"] for row in result]
    require(len(set(jobs)) == len(jobs), "block invocations have non-distinct primitive scopes")
    return result


def _v6_obligations(rows: dict[str, dict]) -> None:
    singleton = rows["mixed-count-1-v6"]
    item, = singleton["occurrences"]
    require(item["format"] == "v6" and singleton["transactionRoot"] == item["txid"]
            and singleton["authorizationRoot"] == item["authorizationLeaf"]
            and item["authorizationLeaf"] not in ("ff" * 32, "00" * 32),
            "V6 singleton does not carry its own two leaves")
    mixed = rows[_MULTI_V6]
    occurrences = mixed["occurrences"]
    formats = [item["format"] for item in occurrences]
    require(formats == ["v1", "v5", "v6", "v6"], "mixed V6 resource and transport source lost its late V6 pair")
    require(occurrences[-2]["txid"] != occurrences[-1]["txid"] and
            occurrences[-2]["authorizationLeaf"] != occurrences[-1]["authorizationLeaf"],
            "mixed transport source does not have distinguishable V6 roles")
    only_modern = [item["format"] for item in rows["mixed-v5-v6"]["occurrences"]]
    require(only_modern == ["v5", "v6"], "modern source must exercise V5 followed by V6")
    for row in (singleton, mixed, rows["mixed-v6-nonempty-pools"], rows["mixed-count-8-repeated-v6"]):
        source = bytes.fromhex(row["request"]["sourceHex"])
        for item, dto in zip(row["occurrences"], row["block"]["transactions"], strict=True):
            if item["format"] != "v6":
                continue
            start, stop = item["span"]
            wire = source[start:stop]
            old_identity = hashlib.sha256(hashlib.sha256(wire).digest()).digest()[::-1].hex()
            require(wire[:4] == b"\x06\0\0\x80" and item["txid"] == dto["hash"] != old_identity and
                    item["authorizationLeaf"] == dto.get("authDigest") not in ("ff" * 32, "00" * 32),
                    "V6 DTO/leaf is not tied to its source role")
    repeated = rows["mixed-count-8-repeated-v6"]
    source = bytes.fromhex(repeated["request"]["sourceHex"])
    old = next((item for item in repeated["occurrences"] if item["format"] == "effective-v2"), None)
    require(old is not None and source[old["span"][0]:][:4] == b"\x06\0\0\0",
            "unflagged word six did not remain effective V2")
    equal_bytes = {}
    for item in repeated["occurrences"]:
        if item["format"] == "v6":
            start, stop = item["span"]
            equal_bytes.setdefault(source[start:stop], []).append(item)
    require(any(len(items) > 1 and len({tuple(item["span"]) for item in items}) == len(items) and
                len({item["txid"] for item in items}) == 1 and len({item["authorizationLeaf"] for item in items}) == 1
                for items in equal_bytes.values()), "equal raw V6 occurrences lost separate intervals")
    pool_case = rows["mixed-v6-nonempty-pools"]
    pools = pool_case["block"]["transactions"]
    require(len(pools) == 3 and any(item["format"] == "v6" for item in pool_case["occurrences"]),
            "odd V6 tree witness lost its three real leaves")
    pair_round, = [batch for batch in pool_case["trace"] if batch["requests"][0]["stage"] == "blockAuthParent"
                   and batch["requests"][0]["occurrence"] == 0]
    require(len(pair_round["requests"]) == 2 and
            pair_round["requests"][1]["input"][64:] == "00" * 32,
            "odd V6 tree pads the authorization tail with a literal zero leaf")
    require(any((orchard := tx.get("orchard")) and (ironwood := tx.get("ironwood")) and
                orchard["actions"] and ironwood["actions"] and orchard["actions"] != ironwood["actions"] for tx in pools),
            "nonempty independently distinguishable V6 Orchard and Ironwood are absent")
    offset = rows["mixed-v6-offset-exact"]
    require(offset["request"]["start"] > 0 and offset["request"]["limit"] * 2 < len(offset["request"]["sourceHex"])
            and offset["block"] == mixed["block"] and offset["transactionRoot"] == mixed["transactionRoot"]
            and offset["authorizationRoot"] == mixed["authorizationRoot"],
            "V6 backing-offset witness lost its surrounding bytes or changed the bounded projection")
    before, after = (rows[f"mixed-v6-auth-only-change-{name}"] for name in ("before", "after"))
    require([item["txid"] for item in before["occurrences"]] == [item["txid"] for item in after["occurrences"]]
            and before["transactionRoot"] == after["transactionRoot"]
            and before["authorizationRoot"] != after["authorizationRoot"]
            and before["occurrences"][-1]["span"][0] != after["occurrences"][-1]["span"][0],
            "authorization-length change did not separate identity, authorization and later framing")


def _structural_obligations(rows: dict[str, dict]) -> Counter:
    _v6_obligations(rows)
    for identifier, count in COUNT_CASES.items():
        require(len(rows[identifier]["occurrences"]) == count, f"{identifier}: missing tree-shape distinction")
    all_formats = rows["mixed-count-5-all-formats"]
    formats = [row["format"] for row in all_formats["occurrences"]]
    require(formats == ["v1", "effective-v2", "v3", "v4", "v5"], "all-format case changed representation")
    old = all_formats["occurrences"][1]
    source = bytes.fromhex(all_formats["request"]["sourceHex"])
    require(source[old["span"][0]:][:4] == b"\x05\0\0\0", "effective V2 did not retain unflagged word five")
    require(all(row["authorizationLeaf"] == "ff" * 32 and "authDigest" not in tx
                for row, tx in zip(all_formats["occurrences"][:4], all_formats["block"]["transactions"][:4], strict=True)),
            "pre-V5 placeholders became transaction authorization commitments")
    single = rows["mixed-count-1-v1"]
    require(single["authorizationRoot"] == "ff" * 32 and len(single["trace"]) == 5,
            "singleton acquired an extra tree hash")
    fingerprint = rows["mixed-fingerprint-leading-zero"]["block"]
    raw_hex = fingerprint["rawSha256"]
    require(len(raw_hex) == 64 and raw_hex.startswith("00") and not raw_hex.endswith("00")
            and raw_hex != fingerprint["hash"],
            "leading-zero raw fingerprint no longer distinguishes the header identity convention")
    offset = rows["mixed-offset-exact"]
    require(offset["span"][0] == 17 and offset["block"] == all_formats["block"], "bounded offset did not retain the exact block DTO")
    repeated = rows["mixed-count-8-repeated-v5"]["occurrences"]
    require(repeated[4]["txid"] == repeated[6]["txid"] and repeated[4]["span"] != repeated[6]["span"]
            and len({repeated[i]["txid"] for i in (4, 5, 7)}) == 3,
            "repeated or distinguishable V5 occurrence absent")
    distinct = rows["mixed-duplicate-not-tail"]
    require(distinct["duplicateTxids"] is True and distinct["legacyTailMutated"] is False,
            "duplicate IDs were equated with the historical tail observation")
    authorization = [batch for batch in all_formats["trace"] if batch["requests"][0]["stage"] == "blockAuthParent"]
    require([len(batch["requests"]) for batch in authorization] == [4, 2, 1], "missing padded authorization levels")
    last_pair, zero_pair = authorization[0]["requests"][2:]
    require(last_pair["input"][64:] == "00" * 32 and last_pair["input"][:64] != "00" * 32
            and zero_pair["input"] == "00" * 64 and authorization[0]["replies"][3]["digest"] != "00" * 32,
            "mixed and completely padded subtrees are not independently distinguished")
    before, after = (rows[f"mixed-auth-only-change-{member}"] for member in ("before", "after"))
    require([o["txid"] for o in before["occurrences"]] == [o["txid"] for o in after["occurrences"]]
            and before["transactionRoot"] == after["transactionRoot"]
            and before["authorizationRoot"] != after["authorizationRoot"]
            and before["block"]["rawSha256"] != after["block"]["rawSha256"], "missing authorization-only discriminator")
    parents = [rows[f"mixed-parent-context-{member}"] for member in ("old", "new")]
    require(parents[0]["block"] == parents[1]["block"] and parents[0]["combined"] != parents[1]["combined"],
            "same candidate with a second supplied parent did not distinguish combined values")
    for row in parents:
        parent = bytes.fromhex(row["request"]["parentHistoryRoot"])[::-1]
        auth = bytes.fromhex(row["authorizationRoot"])[::-1]
        request, = row["trace"][-1]["requests"]
        require(request["stage"] == "blockCommitment" and request["input"] == (parent + auth + bytes(32)).hex()
                and request["personalization"] == b"ZcashBlockCommit".hex(), "combined commitment missed its exact source roles")
    return Counter({"mixed-block-source": len(rows), "mixed-block-transaction-tree": len(COUNT_CASES) + 1,
                    "mixed-block-authorization-tree": len(COUNT_CASES), "mixed-block-combined": len(parents),
                    "mixed-block-noninterference": 2})


def _transport_case(primitive: str, rows: dict[str, dict]) -> tuple[dict, str, int | None]:
    _, stage = TRANSPORT_TARGETS[primitive]
    if primitive == "zip229":
        candidate = rows[_MULTI_V6]
        occurrences = candidate["occurrences"]
        require([item["format"] for item in occurrences[-2:]] == ["v6", "v6"], "late V6 target missing")
        return candidate, stage, occurrences[-1]["ordinal"]
    return rows["mixed-count-5-all-formats"], stage, None if primitive == "sha" else 0


def _transport_invocation(root: Path, output: Path, command: list[str], job: int, stage: str,
                          occurrence: int | None, label: str, primitive: str, fault: str) -> tuple[Path, str, list[str]]:
    backend, _ = TRANSPORT_TARGETS[primitive]
    wrapper = output / f"{label}.provider.sh"
    args = [sys.executable, str(root / "tools/mixed_block_fault_backend.py"), command[backend], str(job), stage,
            "-" if occurrence is None else str(occurrence), fault]
    altered = command.copy()
    altered[backend] = str(wrapper)
    return wrapper, "#!/bin/sh\nexec " + shlex.join(args) + "\n", altered


def _exercise_transport(root: Path, output: Path, command: list[str], rows: dict[str, dict],
                        launches: list[dict], artifacts: list[dict]) -> None:
    continuation = rows["mixed-count-1-v1"]["request"]
    for label, (primitive, fault) in TRANSPORT_CONTROLS.items():
        candidate, stage, occurrence = _transport_case(primitive, rows)
        candidate = candidate["request"]
        wrapper, text, altered = _transport_invocation(root, output, command, candidate["job"], stage, occurrence,
                                                       label, primitive, fault)
        with wrapper.open("x", encoding="utf-8") as script:
            script.write(text)
        wrapper.chmod(0o755)
        artifacts.append(identity(wrapper, executable=True))
        _dispatch(root, output, label, altered, [candidate, continuation], launches, artifacts)


def _poisoned_replies(original: list[dict], fault: str, slot: int) -> list[dict]:
    """Expected wire edits, independently of the wrapper/backend being tested."""
    first = original[slot]
    changed = list(original)
    peer = 1 if slot == 0 else 0
    match fault:
        case "missing":
            del changed[slot:]
        case "duplicate":
            changed[slot] = original[peer]
        case "reordered":
            changed[slot], changed[peer] = original[peer], first
        case "foreign":
            changed[slot] = {**first, "job": first["job"] + 1}
        case "other-occurrence":
            changed[slot] = {**first, "occurrence": first["occurrence"] - 1}
        case "v5-echo":
            changed[slot] = {key: value for key, value in first.items() if key != "version"}
        case "width":
            changed[slot] = {**first, "digest": first["digest"][2:]}
        case "false-digest":
            head = int(first["digest"][:2], 16) ^ 1
            changed[slot] = {**first, "digest": f"{head:02x}" + first["digest"][2:]}
        case _:
            raise QualificationError(f"unreviewed mixed-block transport fault {fault}")
    return changed


def _consume_transport(root: Path, output: Path, command: list[str], rows: dict[str, dict],
                       launches: list[dict], artifacts: list[dict]) -> list[dict]:
    _require_controls("transport executions", TRANSPORT_CONTROLS, (step.get("label", "") for step in launches))
    continuation = rows["mixed-count-1-v1"]
    results = []
    for launch in launches:
        label = launch["label"]
        primitive, fault = TRANSPORT_CONTROLS[label]
        candidate, stage, occurrence = _transport_case(primitive, rows)
        query = [candidate["request"], continuation["request"]]
        job = candidate["request"]["job"]
        true_trace = candidate["trace"]
        wrapper, text, altered = _transport_invocation(root, output, command, job, stage, occurrence,
                                                       label, primitive, fault)
        require(wrapper.is_file() and not wrapper.is_symlink() and wrapper.read_text(encoding="utf-8") == text
                and identity(wrapper, executable=True) in artifacts, f"{label}: wrong fault provider for invocation")
        frames = _bound_frames(output, label, altered, query, launch, artifacts)
        require(len(frames) == 2, f"{label}: missing candidate or same-invocation continuation")
        observed, next_case = frames
        compare_result(continuation, next_case)
        _strict_equal(observed.get("request"), candidate["request"], f"{label}.source")
        _strict_equal(observed.get("provider"), "lean-staged", f"{label}.provider")
        targets = [(i, slot) for i, batch in enumerate(true_trace) for slot, request in enumerate(batch["requests"])
                   if request["stage"] == stage and request.get("occurrence") == occurrence]
        require(targets and (len(targets) == 1 or primitive != "zip229"), f"{label}: no inherited target")
        target, slot = targets[0]  # The legacy bulk controls retain their original first-slot target.
        trace = observed.get("trace")
        require(isinstance(trace, list) and len(trace) > target, f"{label}: targeted reply was not observed")
        _strict_equal(trace[:target], true_trace[:target], f"{label}.preceding")
        batch = true_trace[target]
        requests = batch["requests"]
        if primitive == "zip229":
            expected = requests[slot]
            require(expected.get("version") == 6 and "request" not in expected and
                    any(request["stage"] == stage and request.get("occurrence") == occurrence - 1
                        and request.get("version") == 6 for previous in true_trace[:target] for request in previous["requests"])
                    and any(request["stage"] == stage and "version" not in request
                            for previous in true_trace[:target] for request in previous["requests"]),
                    f"{label}: inherited V5 or preceding V6 control is absent")
        replies = _poisoned_replies(batch["replies"], fault, slot)
        _strict_equal(trace[target], {"requests": requests, "replies": replies}, f"{label}.poisoned replies")
        code = TRANSPORT_FAULTS[fault]
        algorithm = "sha" if primitive == "sha" else "blake"
        if code is not None:
            _strict_equal(observed, {"request": query[0], "provider": "lean-staged", "status": "refused",
                                     "kind": "association", "code": f"{algorithm}-{code}", "trace": trace[:target + 1]},
                          f"{label}.refusal")
            diagnostic = f"association:{algorithm}-{code}"
        else:
            require(observed.get("status") == "ok" and len(trace) == len(true_trace),
                    f"{label}: exact echo did not pass association")
            root_field = "authorizationRoot" if primitive == "blake" else "transactionRoot"
            require(observed.get(root_field) not in (None, candidate[root_field]),
                    f"{label}: false digest did not affect its root")
            diagnostic = _expect_refusal(lambda: compare_result(candidate, observed), label)
        results.append({"id": label, "kind": "checked-association" if code else "independent-comparison",
                        "launch": label, "fault": fault, "diagnostic": diagnostic,
                        "target": {"batch": target, "stage": stage, "job": job, "occurrence": occurrence,
                                   "slot": slot, "version": requests[slot].get("version"),
                                   "indices": [request["index"] for request in requests]},
                        "wrapper": identity(wrapper, executable=True), "stdout": launch["stdout"],
                        "inputSha256": canonical_hash(query[0]), "observedSha256": canonical_hash(observed),
                        "executions": 1})
    return results


def challenge_observations(observed: list[dict]) -> Iterator[tuple[str, list[dict]]]:
    """Supply concrete perturbations of the compiled result, not credits."""
    eight = next(i for i, row in enumerate(observed) if row["request"]["id"] == _REPEATED)
    combined = next(i for i, row in enumerate(observed) if row["request"]["id"] == _COMBINED)
    modern = next(i for i, row in enumerate(observed) if row["request"]["id"] == _MULTI_V6)
    donor = observed[eight]["occurrences"][7]

    yield "mixed-omitted-case", observed[:eight] + observed[eight + 1:]
    yield "mixed-duplicate-case", [*observed[:eight], observed[eight + 1], *observed[eight + 1:]]
    yield "mixed-omit-multi-v6", observed[:modern] + observed[modern + 1:]
    v5_only = next(row for row in observed if row["request"]["id"] == "mixed-count-1-v5")
    changed = {**v5_only, "request": observed[modern]["request"]}
    yield "mixed-v5-only-substitute", [*observed[:modern], changed, *observed[modern + 1:]]
    changed = deepcopy(observed[modern])
    target, v6_donor = changed["occurrences"][-1], changed["occurrences"][-2]
    changed["occurrences"][-1] = {**v6_donor, "ordinal": target["ordinal"], "span": target["span"]}
    changed["block"]["transactions"][-1] = changed["block"]["transactions"][-2]
    yield "mixed-v6-coordinate-corrected-donor", [*observed[:modern], changed, *observed[modern + 1:]]
    for phase in ("blockAuthParent", "blockCommitment"):
        changed = deepcopy(observed[combined])
        changed["trace"] = [batch for batch in changed["trace"] if batch["requests"][0]["stage"] != phase]
        yield "mixed-omit-" + phase, [*observed[:combined], changed, *observed[combined + 1:]]
    changed = deepcopy(observed[eight])
    target = changed["occurrences"][5]
    changed["occurrences"][5] = {**donor, "ordinal": target["ordinal"], "span": target["span"]}
    changed["block"]["transactions"][5] = changed["block"]["transactions"][7]
    yield "mixed-coordinate-corrected-donor", [*observed[:eight], changed, *observed[eight + 1:]]
    for field in ("time", "transactions"):
        changed = deepcopy(observed[eight])
        if field == "time":
            changed["block"][field] += 1
        else:
            changed["block"][field][-1] = changed["block"][field][-2]
        yield f"mixed-foreign-{field}", [*observed[:eight], changed, *observed[eight + 1:]]
    for rule in ("missing-terminator", "nonzero-terminator", "swapped-roots", "transaction-root"):
        changed = deepcopy(observed[combined])
        request = changed["trace"][-1]["requests"][0]
        reply = changed["trace"][-1]["replies"][0]
        parent, auth, zero = (request["input"][i:i + 64] for i in (0, 64, 128))
        value = {"missing-terminator": parent + auth, "nonzero-terminator": parent + auth + "01" * 32,
                 "swapped-roots": auth + parent + zero,
                 "transaction-root": parent + bytes.fromhex(changed["transactionRoot"])[::-1].hex() + zero}[rule]
        request["input"] = reply["input"] = value
        digest = hashlib.blake2b(bytes.fromhex(value), digest_size=32, person=b"ZcashBlockCommit").digest()
        reply["digest"] = digest.hex()
        changed["combined"] = digest[::-1].hex()
        yield f"mixed-{rule}", [*observed[:combined], changed, *observed[combined + 1:]]


def _check_poison(label: str, original: dict, changed: dict) -> None:
    """Require the named changed record, not another fault at the same comparator path."""
    wanted = deepcopy(original)
    match label:
        case "mixed-omit-blockAuthParent" | "mixed-omit-blockCommitment":
            stage = label.removeprefix("mixed-omit-")
            wanted["trace"] = [batch for batch in original["trace"] if batch["requests"][0]["stage"] != stage]
        case "mixed-coordinate-corrected-donor":
            occurrence = wanted["occurrences"][5]
            donor = original["occurrences"][7]
            wanted["occurrences"][5] = {**donor, "ordinal": occurrence["ordinal"], "span": occurrence["span"]}
            wanted["block"]["transactions"][5] = original["block"]["transactions"][7]
        case "mixed-v5-only-substitute":
            require(changed["request"] == original["request"] and
                    [item["format"] for item in changed["occurrences"]] == ["v5"],
                    f"{label}: donor must have V5 but no V6")
            return
        case "mixed-v6-coordinate-corrected-donor":
            occurrence = wanted["occurrences"][-1]
            donor = original["occurrences"][-2]
            wanted["occurrences"][-1] = {**donor, "ordinal": occurrence["ordinal"], "span": occurrence["span"]}
            wanted["block"]["transactions"][-1] = original["block"]["transactions"][-2]
        case "mixed-foreign-time":
            wanted["block"]["time"] = original["block"]["time"] + 1
        case "mixed-foreign-transactions":
            wanted["block"]["transactions"][7] = original["block"]["transactions"][6]
        case "mixed-missing-terminator" | "mixed-nonzero-terminator" | "mixed-swapped-roots" | "mixed-transaction-root":
            parent = bytes.fromhex(original["request"]["parentHistoryRoot"])[::-1]
            authorization = bytes.fromhex(original["authorizationRoot"])[::-1]
            transactions = bytes.fromhex(original["transactionRoot"])[::-1]
            match label:
                case "mixed-missing-terminator":
                    message = parent + authorization
                case "mixed-nonzero-terminator":
                    message = parent + authorization + b"\x01" * 32
                case "mixed-swapped-roots":
                    message = authorization + parent + bytes(32)
                case _:
                    message = parent + transactions + bytes(32)
            digest = hashlib.blake2b(message, digest_size=32, person=b"ZcashBlockCommit").digest()
            wanted["trace"][-1]["requests"][0]["input"] = message.hex()
            wanted["trace"][-1]["replies"][0].update(input=message.hex(), digest=digest.hex())
            wanted["combined"] = digest[::-1].hex()
        case _:
            raise QualificationError(f"unreviewed live mixed-block poison {label}")
    _strict_equal(changed, wanted, f"{label}.changed observation")


def _consume_observation_poisons(output: Path, expected: list[dict], observed: list[dict],
                                 stdout: dict, artifacts: list[dict]) -> list[dict]:
    poisons = list(challenge_observations(observed))
    require(all(isinstance(row, tuple) and len(row) == 2 and isinstance(row[0], str) and isinstance(row[1], list)
                for row in poisons), "mixed-block poison does not contain a changed observation")
    _require_controls("live observation poisons", OBSERVATION_CONTROLS, (label for label, _ in poisons))
    indices = {row["request"]["id"]: i for i, row in enumerate(observed)}
    for_artifact, completed = [], []
    for label, changed in poisons:
        identifier, path = OBSERVATION_CONTROLS[label]
        index = indices[identifier]
        base = observed[index]
        if path is None:
            replacement = [observed[index + 1]] if label == "mixed-duplicate-case" else []
            target = "observed mixed-block case inventory differs"
        else:
            require(len(changed) == len(observed), f"{label}: changed the case inventory")
            replacement = [changed[index]]
            _check_poison(label, base, replacement[0])
            target = identifier + path
        _strict_equal(changed, [*observed[:index], *replacement, *observed[index + 1:]], f"{label}.scope")
        diagnostic = _expect_refusal(lambda: reconcile(expected, changed), label)
        rejected_at = diagnostic.partition(": ")[0]
        require(rejected_at == target or (path is not None and
                rejected_at.startswith((target + ".", target + "["))),
                f"{label}: comparator rejected at the wrong target: {diagnostic}")
        witness = {"id": label, "case": identifier, "method": "reconcile", "target": target,
                   "diagnostic": diagnostic, "index": index, "originalSha256": canonical_hash(base)}
        for_artifact.append({**witness, "replacement": replacement})
        completed.append({**witness, "stdout": stdout, "replacementSha256": canonical_hash(replacement), "executions": 1})
    artifact = output / "observation-poisons.json"
    _dump(artifact, {"method": "reconcile", "stdout": stdout, "witnesses": for_artifact})
    artifacts.append(identity(artifact))
    return completed

def note_tree_args(backend: Path) -> list[str]:
    return ["--note-tree", str(backend.resolve(strict=True))]


def require_note_tree_launch(launch: dict, backend: Path, label: str) -> None:
    require(launch["command"][-2:] == note_tree_args(backend)
            and launch.get("noteTreeBackend") == identity(backend.resolve(strict=True), executable=True),
            f"{label}: wrong note-tree backend binding")


def check_note_trace(trace: object, block: dict, label: str, *, active: bool | None) -> int | None:
    """Check trace framing and echoes only; callers must separately audit the schedule."""
    require(isinstance(trace, list), f"{label}: completion omitted the note-tree trace")
    if not trace:
        require(active is not True, f"{label}: active completion omitted note-tree construction")
        return None
    require(active is not False and len(trace) >= DEPTH, f"{label}: wrong note-tree activation or missing empty roots")
    require(all(isinstance(row, dict) and isinstance(row.get("request"), dict) for row in trace),
            f"{label}: malformed note-tree trace")
    job = trace[0].get("request", {}).get("job")
    require(type(job) is int and 0 < job < 2**64, f"{label}: invalid note-tree job")
    empty = EMPTY_VECTOR_LE[0]
    for round_, row in enumerate(trace):
        request = row.get("request", {})
        pool, phase = request.get("pool"), request.get("phase")
        position, level = request.get("position"), request.get("level")
        require(type(position) is int and 0 <= position < 2**DEPTH and type(level) is int and 0 <= level < DEPTH,
                f"{label}: invalid note-tree position or level at round {round_}")
        if round_ < DEPTH:
            require((pool, phase, position, level, request.get("left"), request.get("right"))
                    == ("shared", "empty", 0, round_, empty, empty),
                    f"{label}: disconnected shared empty-root chain at round {round_}")
        else:
            require(pool in ("orchard", "ironwood") and phase in ("parent", "append", "next"),
                    f"{label}: invalid pool or phase at round {round_}")
        try:
            left, right = (read_node(bytes.fromhex(request[key])) for key in ("left", "right"))
            replies = row["replies"]
            require(isinstance(replies, list) and len(replies) == 1, f"{label}: invalid note-tree reply cardinality")
            value = replies[0]["result"]
            if value is not None:
                require(read_node(bytes.fromhex(value)).to_bytes(32, "little").hex() == value,
                        f"{label}: noncanonical note-tree result")
        except (KeyError, TypeError, ValueError) as error:
            raise QualificationError(f"{label}: malformed note-tree round {round_}") from error
        expected = compression_request(DEPTH - 1 - level, left, right, job=job, round=round_,
            candidate=block["hash"], parent=block["parentHash"], raw_sha256=block["rawSha256"],
            pool=pool, phase=phase, position=position)
        _strict_equal(row, {"request": expected, "replies": [{"request": expected, "result": value}]},
                      f"{label}.noteTreeTrace[{round_}]")
        if round_ < DEPTH:
            empty = value if value is not None else "00" * 32
    require(empty == EMPTY_VECTOR_LE[DEPTH], f"{label}: wrong shared empty note-tree root")
    return job


def _context_frames(output: Path, label: str, launches: list[dict], command: list[str], extra_args: int, *,
                    note_tree_backend: Path | None = None) -> tuple[dict, dict]:
    matches = [launch for launch in launches if launch.get("label") == label]
    require(len(matches) == 1, f"{label}: missing or duplicate genuine execution")
    launch = matches[0]
    argv = launch.get("command")
    width = len(command) + extra_args + (2 if note_tree_backend is not None else 0)
    require(isinstance(argv, list) and argv[:len(command)] == command and len(argv) == width,
            f"{label}: wrong genuine execution scope or executable")
    if note_tree_backend is not None:
        require_note_tree_launch(launch, note_tree_backend, label)
    require(launch.get("exitCode") == 0 and launch.get("timedOut") is False,
            f"{label}: genuine execution did not complete")
    stdout = output / f"{label}.stdout.log"
    require(stdout.is_file() and not stdout.is_symlink() and identity(stdout) == launch.get("stdout"),
            f"{label}: genuine stdout identity changed")
    frames = _read_frames(stdout, label)
    require(len(frames) == 1, f"{label}: expected exactly one original invocation on stdout")
    return frames[0], launch


def _require_v6_contexts(output: Path, cases: list[dict], launches: list[dict], command: list[str],
                         native: Path, note_tree_backend: Path) -> None:
    summaries = {row["id"]: row for row in cases}
    require(set(V6_COMPLETIONS) <= summaries.keys(), "missing required genuine NU6.3 or NU7 completion")
    for label, (profile, height, other_formats, pools) in V6_COMPLETIONS.items():
        response, launch = _context_frames(output, label, launches, command, 3, note_tree_backend=note_tree_backend)
        require(response.get("status") == "ok" and response.get("scope") == "completion" and
                response.get("provider") == "lean-staged", f"{label}: actual invocation did not install a candidate")
        request = response.get("request", {})
        require(request.get("id") == label and request.get("parentHistoryRoot") is None,
                f"{label}: imported or mislabeled parent context")
        argv = launch["command"]
        require(Path(argv[5]).name == f"{label}.finalize.jsonl" and Path(argv[3]).name == f"{label}.prefix.jsonl",
                f"{label}: launch did not consume the retained prefix and finalize frames")
        query = output / f"{label}.request.jsonl"
        require(query.is_file() and not query.is_symlink() and launch.get("stdin") == identity(query),
                f"{label}: genuine stdin identity changed")
        _strict_equal(_read_frames(query, label), [request], f"{label}.source")
        for field, summary, expected_height in (("beforeSnapshot", "before", height - 1), ("nextSnapshot", "next", height)):
            frames, state = response.get(field), response.get(summary)
            require(isinstance(frames, list) and len(frames) > 2 and isinstance(state, dict) and
                    frames[0].get("outcome") == "snapshot_begin" and frames[-1].get("outcome") == "snapshot_end" and
                    state.get("profile") == profile and state.get("height") == expected_height,
                    f"{label}: {field} is not a full contextual state")
            metadata = frames[0].get("state", {})
            require(metadata.get("profileId") == profile and metadata.get("height") == expected_height and
                    metadata.get("tip") == state.get("tip"), f"{label}: snapshot does not match the actual {summary}")
        history = response.get("historyTrace")
        require(isinstance(history, list) and {round_["request"]["occurrence"] for round_ in history} == {0, 1}
                and [round_["request"]["occurrence"] for round_ in history] ==
                sorted(round_["request"]["occurrence"] for round_ in history),
                f"{label}: missing or misordered kept-parent and candidate history phases")
        derived_request = {**request, "parentHistoryRoot": response["before"]["historyRoot"]}
        expected = reference.evaluate(derived_request)
        formats = {item["format"] for item in expected["occurrences"]}
        require({"v6", *other_formats} <= formats and all(any(
                    item["format"] == "v6" and (bundle := tx.get(pool)) and bundle["actions"]
                    for item, tx in zip(expected["occurrences"], expected["block"]["transactions"], strict=True))
                    for pool in pools), f"{label}: decoded V6/pool coverage differs")
        from mixed_block_context import _assert_note_installation
        finalize, = _read_frames(Path(argv[5]), label + ".finalize")
        _assert_note_installation(expected["block"], finalize["receipts"],
                                  response["beforeSnapshot"][0]["state"], response["nextSnapshot"][0]["state"],
                                  response.get("noteTreeTrace"), label)
        require(expected["combinedCommitment"] == response.get("combined") == expected["block"]["commitment"] and
                expected["transactionRoot"] == expected["block"]["merkleRoot"] and
                response["next"].get("tip") == expected["block"]["hash"] and
                summaries[label].get("sourceRawSha256") == expected["block"]["rawSha256"],
                f"{label}: installed state or header did not bind the exact raw candidate")
        native_response, _ = _context_frames(output, label + "-zebra", launches, [str(native.resolve(strict=True))], 0)
        compare_native({"request": derived_request, "status": "ok", "block": expected["block"],
                        "transactionRoot": expected["transactionRoot"], "authorizationRoot": expected["authorizationRoot"],
                        "combined": expected["combinedCommitment"]}, native_response)


def _exercise_v6_header_bypass(root: Path, output: Path, command: list[str], mutation: dict,
                               launches: list[dict], artifacts: list[dict], note_tree_backend: Path) -> None:
    """Run the real consumer with the same genuine H424 input and a false, exact-width header reply."""
    identifier = mutation["id"]
    probe = mutation.get("probe")
    require(isinstance(probe, dict) and isinstance(probe.get("path"), str) and probe in artifacts,
            f"{identifier}: no compiled contextual mutant")
    binary = Path(probe["path"])
    require(binary.is_relative_to(output / "mixed-mutations" / identifier) and not binary.is_symlink() and
            identity(binary, executable=True) == probe, f"{identifier}: wrong contextual mutant binary")
    label = "configured-regtest-nu63-h424-dual-v6-orchard-ironwood"
    genuine, launch = _context_frames(output, label, launches, command, 3, note_tree_backend=note_tree_backend)
    original = output / f"{label}.request.jsonl"
    require(identity(original) == launch["stdin"], f"{identifier}: original request changed")
    target = genuine["trace"][-1]
    request, = target["requests"]
    require(request["stage"] == "blockCommitment" and request["occurrence"] == 0,
            f"{identifier}: did not select the actual header combination")
    wrapper = output / f"{identifier}.provider.sh"
    with wrapper.open("x", encoding="utf-8") as script:
        script.write(f"#!/bin/sh\nif [ \"$#\" -gt 0 ]; then exec {shlex.quote(command[2])} \"$@\"; fi\n")
        script.write("exec " + shlex.join([sys.executable, str(root / "tools/mixed_block_fault_backend.py"),
                     command[2], str(request["job"]), "blockCommitment", "0", "false-digest"]) + "\n")
    wrapper.chmod(0o755)
    artifacts.append(identity(wrapper, executable=True))
    expected_trace = [*genuine["trace"][:-1],
                      {"requests": [request], "replies": _poisoned_replies(target["replies"], "false-digest", 0)}]
    selected = launch["command"][3:]
    observations = []
    for mode, probe_path in (("original", command[0]), ("mutant", str(binary))):
        trial = f"{identifier}-{mode}"
        argv = [probe_path, command[1], str(wrapper), *selected]
        run_process(root, output, trial, argv, launches, timeout=120, stdin=original)
        launches[-1]["noteTreeBackend"] = launch["noteTreeBackend"]
        observation, bound = _context_frames(output, trial, launches, argv[:3], 3, note_tree_backend=note_tree_backend)
        require(bound["stdin"] == launch["stdin"], f"{trial}: not the same genuine request")
        observations.append(observation)
        artifacts.extend((bound["stdout"], bound["stderr"]))
    refused, accepted = observations
    kept = {field: genuine[field] for field in ("request", "provider", "scope", "before", "effective",
            "restored", "beforeSnapshot", "headerRule", "historyReset", "branch")}
    _strict_equal(refused, {**kept, "status": "refused", "kind": "header", "code": "combined-commitment",
                            "trace": expected_trace, "historyTrace": [], "noteTreeTrace": [],
                            "saplingTreeTrace": []}, f"{identifier}.intact")
    _strict_equal(accepted, {**genuine, "trace": expected_trace, "combined": None}, f"{identifier}.full-state-bypass")
    require(identity(binary, executable=True) == probe, f"{identifier}: mutant changed during execution")
    mutation["genuineAfterPath"] = {
        "input": launch["stdin"], "originalRefusal": canonical_hash(refused), "mutantAcceptance": canonical_hash(accepted),
        "installedState": canonical_hash(accepted["nextSnapshot"]),
    }
    mutation["executions"] += 2


def _execution_accounting(counts: dict, cases: list[dict], launches: list[dict], tests: list[dict],
                          mutations: list[dict], native: Path, *, accounting: Iterable[dict] = ()) -> dict:
    """Keep family overlap, command records and framed session requests separate."""
    sessions = {"sessions": 0, "submitted": 0, "observed": 0}
    provider_starts = 0
    for row in launches:
        if row["command"][3:4] not in (["--continuation"], ["--continuation-reset-after-healthy"],
                                       ["--supplied-installed-total-continuation"]):
            continue
        sessions["sessions"] += 1
        for field, role in (("stdin", "submitted"), ("stdout", "observed")):
            path = Path(row[field]["path"])
            require(identity(path) == row[field], f"{row['label']}: session {field} changed before accounting")
            sessions[role] += len(_read_frames(path, row["label"]))
        if provider := row.get("historyProvider"):
            ledger = provider["ledger"]
            path = Path(ledger["path"])
            require(identity(path) == ledger, f"{row['label']}: History provider ledger changed before accounting")
            provider_starts += sum(event.get("event") == "start" for event in _read_frames(path, row["label"]))
    native_command = [str(native.resolve(strict=True))]
    probes = len(launches) - sum(row["command"] == native_command for row in launches)
    commands = {"mixedProbe": probes, "nativeObserver": len(launches) - probes, "unittestScripts": len(tests),
                "mutationProofAndWitness": sum(len(row.get("commands", [])) for row in mutations),
                "proofAndComponent": sum(len(row.get("commands", [])) for row in accounting)}
    result = {"unit": "semantic-family hits", "semanticFamilyHits": sum(counts.values()), "logicalCaseRows": len(cases),
              "directCommands": {**commands, "total": sum(commands.values())}, "mixedSessionRequests": sessions,
              "recordedHistoryFaultProviderStarts": provider_starts}
    checked_history = [row["checkedHistory"] for row in launches if row["command"][3:4] == ["--checked-history"]]
    if checked_history:
        require(len(checked_history) == 1, "duplicate full checked history actor")
        result["checkedHistory"] = {"sessions": 1, **checked_history[0]}
    corrective = {row["id"]: row["executionAccounting"] for row in accounting if "executionAccounting" in row}
    if corrective:
        result["correctiveActionEvidence"] = corrective
    return result


def _audit_pool_consumers(root: Path, output: Path) -> tuple[dict, list[dict]]:
    commands: list[dict] = []
    _, stdout, _ = run_process(root / "lean", output, POOL_DEPENDENCIES,
        [os.environ.get("ZPOON_LAKE", "lake"), "env", "lean", "Tests/CrossPoolDependencies.lean"],
        commands, timeout=60)
    declarations = [line.removeprefix("cross-pool-proof: ") for line in Path(stdout).read_text().splitlines()
                    if line.startswith("cross-pool-proof: ")]
    require(len(declarations) == len(POOL_CONSUMERS) and set(declarations) == POOL_CONSUMERS,
            "cross-pool kernel consumer audit did not cover the required declarations")
    return {"id": POOL_DEPENDENCIES, "declarations": declarations, "commands": commands,
            "executions": 1}, [commands[0][stream] for stream in ("stdout", "stderr")]

def _require_action_audit(proofs: list[str]) -> None:
    expected = ACTION_CONSUMERS | ACTION_MODELS
    counts = Counter(proofs)
    missing = expected - counts.keys()
    extra = counts.keys() - expected
    duplicate = {name for name, count in counts.items() if count != 1}
    require(not (missing or extra or duplicate), "Action audit declaration inventory differs: "
            f"missing={sorted(missing)}, unexpected={sorted(extra)}, duplicate={sorted(duplicate)}")


def _require_action_generation(rows: list[dict]) -> None:
    expected = [
        {"case": f"{fixture}/{control}", "pool": pool, "version": version,
         "itemAccepted": stage is None, **({"directRejected": stage} if stage is not None else {})}
        for fixture, pool, version in _ACTION_GENERATION_FIXTURES
        for control, stage in _ACTION_GENERATION_STAGES
    ]
    fields = ("case", "pool", "version", "itemAccepted", "directRejected")
    _strict_equal([{key: row[key] for key in fields if key in row} for row in rows], expected,
                  "known-generation exact case identities and verification stages")


def _action_fixture_evidence(root, output, arguments, stage, native, corpus, mutant_root, commands):
    """Keep the witness only across the direct check, native acquisition and Lean replay."""
    from orchard_action_witness import run

    with TemporaryDirectory(prefix="known-action-", dir=output) as temp:
        fixture = Path(temp) / "generated"
        run_process(root, output, ACTION_GENERATION, [native["path"], str(fixture), "--retained", str(corpus)],
                    commands, timeout=120)
        report = run(fixture, corpus)
        captured = action_prepared.capture(root, output / action_prepared.FAMILY, fixture, report, stage, native,
                                           arguments.partial_qualification.artifacts)
        replay = action_relation.run(root, output, fixture, arguments.action_primitives, mutant_root=mutant_root)
    return report, captured, replay


def _action_component_evidence(root: Path, output: Path, arguments, stage) -> tuple[dict, list[dict], list[dict]]:
    from orchard_action_witness import REQUIRED_OMISSION_CASES, REQUIRED_RETAINED_CASES

    commands: list[dict] = []
    _, stdout, _ = run_process(root / "lean", output, ACTION_DEPENDENCIES,
        [os.environ.get("ZPOON_LAKE", "lake"), "env", "lean", "Tests/OrchardActionConsumers.lean"],
        commands, timeout=60)
    prefix = "orchard-action-proof: "
    proofs = [line.removeprefix(prefix) for line in Path(stdout).read_text().splitlines() if line.startswith(prefix)]
    _require_action_audit(proofs)

    native = identity(arguments.action_witness, executable=True)
    corpus = Path(arguments.inputs) / "corpora/nu63"
    mutant_root, domain, domain_artifacts = action_wiring.prepare_domain(
        root, output / "mixed-mutations" / action_relation.MUTATION_ID)
    report, captured, (replay, replay_cases, replay_artifacts) = _action_fixture_evidence(
        root, output, arguments, stage, native, corpus, mutant_root, commands)
    prepared, prepared_cases, prepared_artifacts = action_prepared.validate(captured)
    profile_path = root / "profiles" / f"{action_prepared.LANE}.json"
    omission, omission_cases, omission_artifacts = action_omission.run(
        root, output, captured, stage, profile_path, arguments.partial_qualification.artifacts)
    _require_action_generation(report["cases"])
    _strict_equal([row["case"] for row in report["retainedCases"]], list(REQUIRED_RETAINED_CASES),
                  "retained original per-slot identities")
    _strict_equal([row["case"] for row in report["omissionControls"]], list(REQUIRED_OMISSION_CASES),
                  "per-slot omission control identities")
    require(all(row["tier"] == "retained-direct-zebra-item" and row["directRejected"] == "spend-authorization"
                for row in report["retainedCases"]), "retained per-slot result changed verification tier")
    require(all(row["tier"] == "evidence-consumer" and row["rejected"] is True
                for row in report["omissionControls"]), "a per-slot omission was not refused")
    require(set(replay) == action_relation.FAMILIES | {action_relation.MUTATION_ID}
            and tuple(row["id"] for row in replay_cases) == (*action_relation.CASE_IDS, action_relation.MUTATION_ID),
            "authentic Action relation case or family inventory differs")
    replay_cases[-1].update(mutationSource=domain, commands=domain["commands"])
    replay_summary = json.loads(Path(replay_artifacts[0]["path"]).read_bytes())
    replay_cases[0]["executionAccounting"] = {key: replay_summary[key] for key in
        ("nativeProcessStarts", "nativeSubmissions", "nativeReplies", "leanProcessStarts")}
    slots = [*(row for row in report["cases"] if "ordinal" in row), *report["retainedCases"]]
    require(len(slots) == 10 and all(row["proofVerified"] is True and row["bindingVerified"] is True
                                     and row["healthyRetry"] is True and row["itemAccepted"] is False
                                     for row in slots), "genuine per-slot signature separation was incomplete")
    receipt = output / "orchard-action-known-generation.json"
    _dump(receipt, {**report, "executable": native})
    cases = [{"id": ACTION_DEPENDENCIES, "declarations": proofs, "commands": commands[:1], "executions": 1},
             {"id": ACTION_GENERATION, "cases": report["cases"], "commands": commands[1:],
              "receipt": identity(receipt), "executions": len(report["cases"])},
             {"id": ACTION_SPEND_SLOTS, "cases": slots, "executions": len(slots)},
             {"id": ACTION_SLOT_CONTROLS, "cases": report["omissionControls"],
              "executions": len(report["omissionControls"])},
             *prepared_cases, *omission_cases, *replay_cases]
    return {ACTION_DEPENDENCIES: len(ACTION_CONSUMERS), ACTION_PROOF_MODELS: len(ACTION_MODELS),
            ACTION_GENERATION: len(report["cases"]), ACTION_SPEND_SLOTS: len(slots),
            ACTION_SLOT_CONTROLS: len(report["omissionControls"]), **prepared, **omission, **replay}, cases, [
                identity(receipt), *prepared_artifacts, *omission_artifacts, *domain_artifacts, *replay_artifacts,
                *(launch[stream] for launch in commands for stream in ("stdout", "stderr"))]



def run(root: Path, output: Path, arguments) -> tuple[dict, list[dict], list[dict]]:
    from cross_pool_accounting_evidence import run as pool_accounting
    from cross_pool_mixed_evidence import run as pool_mixed
    from mixed_block_common_mode import run as common_mode
    from mixed_block_context import contexts
    from mixed_block_mutations import HISTORY_BYPASS_ID, STREAM_BYPASS_ID, run as mutations
    from mixed_block_review_evidence import challenge_context_evidence, exercise_history_bypass, require_review_contexts
    from orchard_action_mutation import run as mutate_action_instance

    partial: PartialQualification = arguments.partial_qualification
    launches, artifacts = [], partial.artifacts
    completed = partial.cases
    partial.report = lambda: {"completed": [row["id"] for row in completed], "launched": launches}
    worker = [arguments.mixed_probe, arguments.sha_backend, arguments.blake_backend]
    note_tree_backend = arguments.note_tree_backend
    files = [*worker, arguments.mixed_native, note_tree_backend,
             arguments.pool_accounting_source, arguments.pool_accounting_probe,
             arguments.action_witness, arguments.action_primitives, arguments.action_context_generator]
    command = [str(path.resolve(strict=True)) for path in worker]
    reports = [arguments.nu5_observation, arguments.nu6_observation, arguments.nu63_observation, arguments.nu7_observation]
    binding = bind_inputs(root, arguments.inputs, files, reports, source=source_closure(root))
    binding_path = output / "bindings.json"
    _dump(binding_path, binding)
    artifacts.append(identity(binding_path))
    witnesses: dict = {}
    expected = _expected(fixtures.cases(), fixtures.native_overlap_cases(root), witnesses=witnesses)
    sites = output / "negative-sites.json"
    _dump(sites, witnesses)
    artifacts.append(identity(sites))
    model = output / "original-byte-expectations.json"
    _dump(model, expected)
    artifacts.append(identity(model))
    requests = [row["request"] for row in expected]
    observed = invoke(root, output, "mixed-staged", command, requests, launches, artifacts)
    staged_stdout = launches[-1]["stdout"]
    reconcile(expected, observed)
    rows = {row["request"]["id"]: row for row in observed}
    counts = _structural_obligations(rows)
    for want, got in zip(expected, observed, strict=True):
        completed.append({"id": got["request"]["id"], "inputSha256": canonical_hash(got["request"]),
                          "expectedSha256": canonical_hash(want), "observedSha256": canonical_hash(got),
                          "status": got["status"], "executions": 1})
    standalone = rows["mixed-native-zebra-test-842421"]
    native, = invoke(root, output, "mixed-native-overlap", [str(arguments.mixed_native.resolve(strict=True))],
                     [standalone["request"]], launches, artifacts)
    compare_native(standalone, native)
    counts["mixed-block-zebra"] = 1
    completed.append({"id": "mixed-native-overlap", "inputSha256": canonical_hash(standalone["request"]),
                      "nativeSha256": canonical_hash(native), "scope": "production projection and roots only", "executions": 1})
    start = len(launches)
    _exercise_transport(root, output, command, rows, launches, artifacts)
    transport = _consume_transport(root, output, command, rows, launches[start:], artifacts)
    completed.extend(transport)
    counts["mixed-block-transport"] = len(transport)
    tests, test_rows, test_artifacts = run_unittest_controls(root, output, gate=GATE,
        tests=("mixed_block_reference_controls.py", "mixed_block_integrity.py", "mixed_block_runner_controls.py",
               "mixed_block_context_regressions.py", "cross_pool_accounting_evidence.py",
               "orchard_action_context.py", "orchard_action_relation.py",
               "orchard_action_omission_rehearsal_controls.py",
               "shielded_history_reference.py", "shielded_history_evidence.py"),
        family="mixed-block-omission-controls")
    counts.update(tests)
    completed.extend({"id": row["label"], **row} for row in test_rows)
    artifacts.extend(test_artifacts)
    challenges = _consume_observation_poisons(output, expected, observed, staged_stdout, artifacts)
    completed.extend(challenges)
    counts["mixed-block-observation-poisons"] = len(challenges)
    context = contexts(root, output, arguments)
    context_ids = [row["id"] for row in context.cases]
    require(len(context_ids) == len(CONTEXT_CASES) and set(context_ids) == CONTEXT_CASES,
            "mixed-block contextual observation inventory differs")
    _require_v6_contexts(output, context.cases, context.launches, command, arguments.mixed_native, note_tree_backend)
    require_review_contexts(root, output, context.cases, context.launches, command, note_tree_backend)
    review_controls = challenge_context_evidence(root, output, context.cases, context.launches, command, note_tree_backend)
    counts["mixed-block-context-evidence-controls"] = len(review_controls)
    completed.extend(review_controls)
    counts.update(context.families)
    completed.extend(context.cases)
    artifacts.extend(context.artifacts)
    launches.extend(context.launches)
    arithmetic_families, arithmetic_cases, arithmetic_artifacts = pool_accounting(
        root, output / "cross-pool-accounting", source_lean=arguments.pool_accounting_source,
        projection_lean=arguments.pool_accounting_probe)
    mixed_pools = pool_mixed(root, output, arguments, context)
    require(set(arithmetic_families) == POOL_ACCOUNTING_FAMILIES and set(mixed_pools.families) == POOL_MIXED_FAMILIES,
            "required cross-pool accounting or accepted-route evidence inventory differs")
    pool_cases = [*arithmetic_cases, *mixed_pools.cases]
    ids = {row["id"] for row in pool_cases}
    require(arithmetic_cases and mixed_pools.cases and len(pool_cases) == len(ids),
            "cross-pool evidence must contain distinct accounting and accepted-route case records")
    dependencies, dependency_artifacts = _audit_pool_consumers(root, output)
    counts[POOL_DEPENDENCIES] = len(dependencies["declarations"])
    counts.update(arithmetic_families)
    counts.update(mixed_pools.families)
    completed.extend([*pool_cases, dependencies])
    artifacts.extend((*arithmetic_artifacts, *mixed_pools.artifacts, *dependency_artifacts))
    action_counts, action_cases, action_artifacts = _action_component_evidence(root, output, arguments, mixed_pools.action_stage)
    counts.update(action_counts)
    completed.extend(action_cases)
    artifacts.extend(action_artifacts)
    stream_counts, stream_tests, stream_artifacts = run_unittest_controls(root, output, gate=GATE,
        tests=("orchard_action_prepared.py",), family=action_prepared.STREAM_CONTROLS)
    counts.update(stream_counts)
    completed.extend({"id": row["label"], **row} for row in stream_tests)
    artifacts.extend(stream_artifacts)
    omission_unit_counts, omission_unit_tests, omission_unit_artifacts = run_unittest_controls(
        root, output, gate=GATE, tests=("orchard_action_omission.py",), family=action_omission.UNIT_CONTROLS)
    counts.update(omission_unit_counts)
    completed.extend({"id": row["label"], **row} for row in omission_unit_tests)
    artifacts.extend(omission_unit_artifacts)
    clause, clause_artifacts = action_wiring.run_clause(root, output / "mixed-mutations" / action_wiring.CLAUSE_ID)
    balance_counts, balance_cases, balance_artifacts = action_balance.run(root, output / "action-balance-mutations")
    action_balance.validate_families(balance_counts, balance_cases)
    counts[action_wiring.CLAUSE_ID] = 1
    counts.update(balance_counts)
    completed.extend((clause, *balance_cases))
    artifacts.extend((*clause_artifacts, *balance_artifacts))
    source_refusal, source_refusal_artifacts = run_action_source_refusal(
        root, output, ACTION_SOURCE_REFUSAL, ACTION_SOURCE_TEST)
    counts[ACTION_SOURCE_REFUSAL] = source_refusal["executions"]
    completed.append(source_refusal)
    artifacts.extend(source_refusal_artifacts)
    launches.extend(mixed_pools.launches)
    mutation_rows, mutation_artifacts = mutations(root, output / "mixed-mutations")
    artifacts.extend(mutation_artifacts)
    header_mutation = next(row for row in mutation_rows if row["id"] == "mixed-v6-contextual-header-bypass")
    _exercise_v6_header_bypass(root, output, command, header_mutation, launches, artifacts, note_tree_backend)
    for identifier, retirement in ((HISTORY_BYPASS_ID, False), (STREAM_BYPASS_ID, True)):
        mutation = next(row for row in mutation_rows if row["id"] == identifier)
        exercise_history_bypass(root, output, command, mutation, launches, artifacts, note_tree_backend,
                                retirement=retirement)
    common, common_artifacts = common_mode(root, output / "mixed-mutations" / "mixed-v6-authorization-leaf-whole-block-coupled",
                                          arguments.sha_backend, arguments.blake_backend)
    mutation_rows.append(common)
    artifacts.extend(common_artifacts)
    action_mutation, action_mutation_artifacts = mutate_action_instance(
        root, output / "mixed-mutations" / ACTION_INSTANCE_MUTATION)
    mutation_rows.append(action_mutation)
    artifacts.extend(action_mutation_artifacts)
    mutation_ids = {row["id"] for row in mutation_rows}
    require(len(mutation_rows) == len(MUTATION_CASES) and mutation_ids == MUTATION_CASES
            and all(row["outcome"] == ("accepted" if row["id"] == "mixed-mutation-literals-positive"
                                       else "semantic-mismatch") for row in mutation_rows),
            "mixed-block compiled mutation inventory or result differs")
    counts["mixed-block-mutations"] = len(mutation_rows)
    counts["mixed-block-history-bypasses"] = 2
    counts["mixed-block-v6-common-mode"] = 1
    counts["mixed-block-v6-sha256d"] = 1
    counts[ACTION_INSTANCE_MUTATION] = 1
    completed.extend(mutation_rows)
    require_current_bindings(binding, contract=read_contract(root / "requirements/current-contract.json")["digest"],
                             source=source_closure(root))
    require(set(counts) == FAMILIES and all(value > 0 for value in counts.values()), "mandatory mixed-block families missing")
    execution_log = output / "launches.json"
    _dump(execution_log, launches)
    artifacts.append(identity(execution_log))
    partial.execution_accounting = _execution_accounting(
        counts, completed, launches, [*test_rows, *stream_tests, *(row for row in mixed_pools.cases if "testsRun" in row)],
        mutation_rows, arguments.mixed_native,
        accounting=[*arithmetic_cases, *mixed_pools.cases, dependencies, *action_cases, source_refusal, clause,
                    *(row for row in context.cases if "commands" in row), *balance_cases])
    return dict(counts), completed, artifacts
