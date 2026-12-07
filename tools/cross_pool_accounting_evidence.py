"""Independent evidence consumer for cross-pool public accounting components."""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import shutil
from typing import Any

from historical_mutation import Edit, InvalidMutation, build_lean, frozen_paths, isolated_lean, unchanged
from historical_v5_bytes import _dump, _strict_equal, _strict_load
from observations import identity
from qualification import ProcessDeadline, ProcessResourceLimit, QualificationError, require, run_process


SOURCE_TARGET = "cross_pool_accounting_source_probe"
PROJECTION_TARGET = "cross_pool_accounting_probe"
SOURCE_SCHEMA = "zpoon.cross-pool-accounting-source.v2"
PROJECTION_SCHEMA = "zpoon.cross-pool-accounting-projection.v1"
SOURCE_SPEC = "Zcash/Validation/Historical/Spec.lean"
EXEC = "Zcash/Accounting/Historical/Exec.lean"
VALIDATION_EXEC = "Zcash/Validation/Historical/Exec.lean"
LEDGER = "Zcash/Chain/Historical/Spec.lean"
POOL_EFFECTS = "Zcash/Validation/Historical/PoolEffectsSpec.lean"
ACCOUNTING_POOL_EFFECTS = "Zcash/Accounting/PoolEffects/Spec.lean"
POOL_STATE_EFFECTS = "Zcash/Validation/Historical/PoolStateEffectsSpec.lean"
SOURCE_PROBE = "Tests/CrossPoolAccountingSource.lean"
PROJECTION_PROBE = "Tests/CrossPoolAccounting.lean"
CONTROL_SCRIPTS = ("tools/cross_pool_accounting_evidence.py", "tests/cross_pool_accounting_evidence.py")
_SOURCE_OPTIONAL_AMOUNTS = frozenset({
    ("ironwood-source-execution", "source_value_out"),
    ("ironwood-source-execution", "execution_value_out"),
    ("deferred-predebit-unresolved", "installed_after"),
})


@dataclass(frozen=True)
class Flow:
    release: int
    deposit: int
    delta: int


def _shielded(balance: int) -> Flow:
    """Independent public-flow meaning: positive balance releases value."""
    return Flow(max(balance, 0), max(-balance, 0), -balance)


def _source_sum(values: tuple[int, ...], maximum: int = 100) -> int | None:
    """Reference checked sum, deliberately not a call to Lean projections."""
    total = 0
    for value in reversed(values):
        if not 0 <= value <= maximum or not 0 <= total <= maximum:
            return None
        total += value
        if not 0 <= total <= maximum:
            return None
    return total


def _installed(values: tuple[int, int, int, int, int, int], maximum: int = 100) -> bool:
    return all(0 <= value <= maximum for value in values) and sum(values) <= maximum


def reference_cases() -> dict[str, dict[str, Any]]:
    """Frozen arithmetic expectations for supplied bounded components."""
    flows = (Flow(0, 0, 0), Flow(0, 0, 0), _shielded(0), _shielded(7), _shielded(-6))
    require(tuple(flow.delta for flow in flows) == (0, 0, 0, -7, 6), "reference flow signs drifted")
    require(sum(flow.delta for flow in flows) == -1, "reference fee equation drifted")
    sprout = tuple(Flow(new, old, old - new) for old, new in ((100, 0), (99, 0), (0, 100), (0, 100)))
    release, deposit = sum(flow.release for flow in sprout), sum(flow.deposit for flow in sprout)
    net = sum(flow.delta for flow in sprout)
    require((release, deposit, net) == (200, 199, -1) and net == deposit - release,
            "reference Sprout gross flows and chain delta disagree")
    require(_source_sum(tuple(flow.release for flow in sprout)) is None
            and _source_sum(tuple(flow.deposit for flow in sprout)) is None
            and _source_sum((100,)) == 100, "reference gross-bound cases drifted")
    deferred, contribution, disbursement = 9, 1, 10
    change = contribution - disbursement
    predebit = deferred - disbursement
    installed = deferred + change
    require((change, predebit, installed) == (-9, -1, 0)
            and _installed((20, 10, 10, 10, 10, installed)), "reference pre-debit witness drifted")
    require(not _installed((-1, 0, 0, 0, 0, 0)), "reference individual bound drifted")
    require(not _installed((100, 0, 0, 0, 0, 1)), "reference total bound drifted")
    require(_installed((20, 10, 10, 10, 10, 10)), "reference deferred installation drifted")
    return {
        "complete-contribution-inventory": {
            "scope": "supplied-public-accounting-component", "stage": "contribution-readback", "outcome": "accepted",
            "flows": [flow.__dict__ for flow in flows], "total_delta": -1, "fee": 1,
        },
        "ironwood-source-execution": {
            "scope": "supplied-public-accounting-component", "stage": "transaction-value-out", "outcome": "accepted",
            "source_correct": True, "execution_correct": True, "expected_value_out": 6,
            "source_value_out": 6, "execution_value_out": 6,
        },
        "gross-sprout-invalid": {
            "scope": "supplied-public-accounting-component", "stage": "sprout-gross", "outcome": "rejected",
            "source_rejected": True, "dto_stages_rejected": True,
            "flows": [flow.__dict__ for flow in sprout],
            "release_sum": release, "deposit_sum": deposit, "net_delta": net,
        },
        "gross-sprout-boundary": {
            "scope": "supplied-public-accounting-component", "stage": "sprout-gross", "outcome": "accepted",
            "source_accepted": True, "dto_stages_accepted": True, "gross": 100,
        },
        "operand-intermediate-bound": {
            "scope": "supplied-public-accounting-component", "stage": "checked-add", "outcome": "rejected",
            "source_rejected": True, "left": 100, "right": 1,
        },
        "checked-add-boundary": {
            "scope": "supplied-public-accounting-component", "stage": "checked-add", "outcome": "accepted",
            "source_accepted": True, "execution_accepted": True, "left": 99, "right": 1, "total": 100,
        },
        "coinbase-signed-intermediate": {
            "scope": "supplied-public-accounting-component", "stage": "coinbase-sapling-subtraction", "outcome": "rejected",
            "source_rejected": True, "transparent": 80, "sapling_balance": -30,
            "intermediate": 110, "unbounded_final": 90,
        },
        "signed-prefix-scope-on": {
            "scope": "supplied-public-accounting-component", "stage": "pool-prefix", "outcome": "rejected",
            "rejected": True, "transparent_delta": 101,
        },
        "signed-prefix-scope-off": {
            "scope": "supplied-public-accounting-component", "stage": "pool-prefix", "outcome": "accepted",
            "accepted": True, "transparent_delta": 101,
        },
        "installed-individual-bound": {
            "scope": "supplied-public-accounting-component", "stage": "installed-pools", "outcome": "rejected",
            "rejected": True, "transparent_after": -1,
        },
        "zero-balance-modern-namespaces": {
            "scope": "supplied-public-accounting-component", "stage": "ordinary-namespaces", "outcome": "accepted",
            "equal_bytes_in_both": True, "ordered_zero_value_events": True,
            "wrong_pool_anchor_rejected": True, "within_pool_duplicate_rejected": True,
        },
        "installed-total-bound": {
            "scope": "supplied-public-accounting-component", "stage": "installed-pools", "outcome": "rejected",
            "rejected": True, "total_after": 101,
        },
        "deferred-installed-once": {
            "scope": "supplied-public-accounting-component", "stage": "installed-pools", "outcome": "accepted",
            "accepted": True, "before": 9, "net_change": 1, "after": 10,
        },
        "deferred-predebit-unresolved": {
            "scope": "supplied-public-accounting-component", "stage": "deferred-predebit", "outcome": "accepted",
            "previous_deferred": deferred, "contribution": contribution, "disbursement": disbursement,
            "net_change": change, "predebit_amount": predebit, "predebit_holds": predebit >= 0,
            "operational_accepted": True, "installed_after": installed,
        },
        "issued-retains-frozen-sprout": {
            "scope": "supplied-public-accounting-component", "stage": "issued-ledger", "outcome": "accepted",
            "issued": 20, "sprout": 7, "reserve": 99, "reserve_in_issued": False,
        },
    }



def reference_projection_cases() -> dict[str, dict[str, Any]]:
    flows = {
        "transparent": Flow(0, 0, 0),
        "sprout": Flow(0, 0, 0),
        "sapling": Flow(0, 0, 0),
        "orchard": _shielded(7),
        "ironwood": _shielded(-6),
    }
    require(sum(flow.delta for flow in flows.values()) == -1, "projection reference fee equation drifted")
    return {
        "projection-coordinate-inventory": {
            "scope": "public-projection-component", "stage": "coordinate-inventory", "outcome": "accepted",
            "coordinates": ["transparent", "sprout", "sapling", "orchard", "ironwood"], "count": 5,
        },
        "projection-modern-distinct": {
            "scope": "public-projection-component", "stage": "source-contributions", "outcome": "accepted",
            **{name: flow.__dict__ for name, flow in flows.items()}, "total_delta": -1, "fee": 1,
        },
        "projection-legacy-nonzero": {
            "scope": "public-projection-component", "stage": "source-contributions", "outcome": "supplied",
            "transparent": Flow(30, 22, -8).__dict__, "sprout": Flow(8, 5, -3).__dict__,
            "sapling": Flow(0, 2, 2).__dict__, "orchard": Flow(0, 0, 0).__dict__,
            "ironwood": Flow(0, 0, 0).__dict__, "total_delta": -9,
        },
        "projection-gross-not-net": {
            "scope": "public-projection-component", "stage": "gross-flow-readback", "outcome": "accepted",
            "orchard_release": 7, "orchard_deposit": 0, "ironwood_release": 0, "ironwood_deposit": 6,
        },
        "projection-ironwood-not-orchard": {
            "scope": "public-projection-component", "stage": "pool-association", "outcome": "accepted",
            "orchard_delta": -7, "ironwood_delta": 6,
        },
    }


FAMILIES: dict[str, tuple[str, ...]] = {
    "cross-pool-complete-inventory": ("complete-contribution-inventory", "ironwood-source-execution"),
    "cross-pool-gross-net": ("gross-sprout-invalid", "gross-sprout-boundary", "zero-balance-modern-namespaces"),
    "cross-pool-checked-stages": (
        "operand-intermediate-bound", "checked-add-boundary", "coinbase-signed-intermediate",
        "signed-prefix-scope-on", "signed-prefix-scope-off"),
    "cross-pool-installed-roles": (
        "installed-individual-bound", "installed-total-bound", "deferred-installed-once",
        "deferred-predebit-unresolved", "issued-retains-frozen-sprout"),
    "cross-pool-authoritative-projection": (
        "projection-coordinate-inventory", "projection-modern-distinct", "projection-legacy-nonzero",
        "projection-gross-not-net", "projection-ironwood-not-orchard"),
}

EVIDENCE_CONTROL_IDS = ("omission", "same-count-substitution")
MUTATION_IDS = (
    "source-only-drop-ironwood",
    "coupled-drop-ironwood",
    "coupled-double-ironwood",
    "coupled-sign-erases-intermediate",
    "coupled-gross-erases-stage",
    "execution-erases-signed-prefix",
    "installed-omits-individual-bound",
    "installed-doubles-deferred",
    "issued-drops-frozen-sprout",
    "issued-counts-reserve",
    "execution-merges-nullifier-namespaces",
    "source-ignores-zero-value-ironwood-events",
    "projection-drops-ironwood",
    "projection-doubles-ironwood",
    "projection-reverses-ironwood",
    "projection-uses-orchard-for-ironwood",
)


def _mutation_family(kind: str) -> str:
    return {
        "source-only": "cross-pool-source-mutations",
        "source-ledger": "cross-pool-source-mutations",
        "coupled-source-execution": "cross-pool-coupled-mutation",
        "execution-stage": "cross-pool-stage-mutations",
        "installed-component": "cross-pool-installed-mutations",
    }[kind]


def _json_shape(value: object, optional_amounts: frozenset[tuple[str, ...]],
                path: tuple[str, ...] = ()) -> object:
    if isinstance(value, dict):
        return {key: _json_shape(item, optional_amounts, (*path, key)) for key, item in value.items()}
    if isinstance(value, list):
        return [_json_shape(item, optional_amounts, (*path, str(index))) for index, item in enumerate(value)]
    if path in optional_amounts and (value is None or type(value) is int):
        return "optional-int"
    return type(value).__name__


def _probe_cases(document: dict[str, Any], schema: str, expected: dict[str, dict[str, Any]],
                 label: str) -> dict[str, dict[str, Any]]:
    require(type(document) is dict and set(document) == {"schema", "cases"}, f"{label} envelope differs")
    require(document["schema"] == schema, f"{label} schema differs")
    cases = document["cases"]
    require(type(cases) is dict, f"{label} has no case object")
    require(cases.keys() == expected.keys(), f"{label} case inventory differs")
    optional_amounts = _SOURCE_OPTIONAL_AMOUNTS if schema == SOURCE_SCHEMA else frozenset()
    _strict_equal(_json_shape(cases, optional_amounts), _json_shape(expected, optional_amounts),
                  f"{label} case structure")
    return cases


def _validate_source(document: dict[str, Any]) -> dict[str, dict[str, Any]]:
    expected = reference_cases()
    cases = _probe_cases(document, SOURCE_SCHEMA, expected, "cross-pool source")
    for name, value in expected.items():
        _strict_equal(cases[name], value, f"cross-pool source case {name}")
    return cases


def _validate_projection(document: dict[str, Any]) -> dict[str, dict[str, Any]]:
    expected = reference_projection_cases()
    cases = _probe_cases(document, PROJECTION_SCHEMA, expected, "cross-pool projection")
    for name, value in expected.items():
        _strict_equal(cases[name], value, f"cross-pool projection case {name}")
    return cases


class _MutationFailure(QualificationError):
    def __init__(self, classification: str, diagnostic: str):
        super().__init__(f"{classification}: {diagnostic}")
        self.classification = classification
        self.diagnostic = diagnostic


def _evidence_controls(baseline: dict[str, Any]) -> dict[str, str]:
    omitted = json.loads(json.dumps(baseline))
    del omitted["cases"]["ironwood-source-execution"]
    substituted = json.loads(json.dumps(baseline))
    substituted["cases"]["same-count-ironwood-substitution"] = substituted["cases"].pop(
        "ironwood-source-execution")
    diagnostics = {}
    expected = reference_cases()
    for name, candidate in (("omission", omitted), ("same-count-substitution", substituted)):
        try:
            _probe_cases(candidate, SOURCE_SCHEMA, expected, "cross-pool source")
        except QualificationError as error:
            diagnostics[name] = str(error)
        else:
            raise QualificationError(f"{name}: cross-pool accounting accepted an incomplete inventory")
    return diagnostics


def _read_probe(root: Path, output: Path, binary: Path, label: str, commands: list[dict[str, Any]]) -> dict[str, Any]:
    _, stdout, _ = run_process(root, output, label, [str(binary)], commands, timeout=60)
    try:
        document = _strict_load(Path(stdout).read_text(encoding="utf-8"), label)
        require(type(document) is dict, f"{label}: expected an accounting observation object")
    except (UnicodeError, QualificationError) as error:
        raise _MutationFailure("structural-evidence-failure", str(error)) from error
    return document


def _proof_repair(source: int, execution: int) -> Edit:
    return Edit(
        SOURCE_PROBE,
        "example : sourceValueOut configured ironwoodDeposit = some 6 ∧",
        "example : sourceValueOut configured ironwoodDeposit = some 6 ∧\n"
        "    transactionValueOut configured ironwoodDeposit = some 6 := by decide\n",
        f"example : sourceValueOut configured ironwoodDeposit = some {source} ∧\n"
        f"    transactionValueOut configured ironwoodDeposit = some {execution} := by decide\n",
    )

def _example_repair(before: str, after: str) -> Edit:
    return Edit(SOURCE_PROBE, before.splitlines()[0], before, after)

def _projection_example_repair(before: str, after: str) -> Edit:
    return Edit(PROJECTION_PROBE, before.splitlines()[0], before, after)

def _ironwood_edit(path: str, declaration: str, replacement: str) -> Edit:
    return Edit(
        path,
        declaration,
        "  | some bundle => " + ("sourceCheckedAdd" if path == SOURCE_SPEC else "checkedAdd") +
        " consensus withOrchard (max (-bundle.valueBalance) 0)\n",
        replacement,
    )


def _mutations() -> dict[str, tuple[str, tuple[Edit, ...]]]:
    source_drop = _ironwood_edit(
        SOURCE_SPEC, "def sourceValueOut (",
        "  | some _ => sourceCheckedAdd consensus withOrchard 0\n")
    exec_drop = _ironwood_edit(
        EXEC, "def transactionValueOut (",
        "  | some _ => checkedAdd consensus withOrchard 0\n")
    source_double = _ironwood_edit(
        SOURCE_SPEC, "def sourceValueOut (",
        "  | some bundle => sourceCheckedAdd consensus withOrchard (2 * max (-bundle.valueBalance) 0)\n")
    exec_double = _ironwood_edit(
        EXEC, "def transactionValueOut (",
        "  | some bundle => checkedAdd consensus withOrchard (2 * max (-bundle.valueBalance) 0)\n")
    gross_source = Edit(SOURCE_SPEC, "def sourceCheckedAdd (",
        "      0 ≤ total && total ≤ consensus.subsidy.maxMoney then some total else none\n",
        "      true then some total else none\n")
    gross_exec = Edit(EXEC, "def checkedAdd (",
        "  let total := left + right\n"
        "  if moneyRange consensus left && moneyRange consensus right && moneyRange consensus total then some total else none\n",
        "  let total := left + right\n"
        "  if moneyRange consensus left && moneyRange consensus right then some total else none\n")
    signed_source = Edit(SOURCE_SPEC, "def sourceCheckedSignedSub (",
        "      -consensus.subsidy.maxMoney ≤ total && total ≤ consensus.subsidy.maxMoney\n  then some total else none\n",
        "      true\n  then some total else none\n")
    signed_exec = Edit(EXEC, "def checkedSignedSub (",
        "  let total := left - right\n"
        "  if signedMoneyRange consensus left && signedMoneyRange consensus right &&\n"
        "      signedMoneyRange consensus total then some total else none\n",
        "  let total := left - right\n"
        "  if signedMoneyRange consensus left && signedMoneyRange consensus right then some total else none\n")
    prefix = Edit(VALIDATION_EXEC, "def blockPoolPrefixInRange (",
        "  !checkedChainPoolsAt profile height ||\n    signedPoolAmounts profile.consensus transparent sprout sapling orchard ironwood\n",
        "  true\n")
    individual = Edit(VALIDATION_EXEC, "def acceptPrepared (",
        "    (moneyRange before.profile.consensus nextTransparentBalance &&\n"
        "      moneyRange before.profile.consensus nextSproutBalance &&\n",
        "    (moneyRange before.profile.consensus nextSproutBalance &&\n")
    deferred_install = Edit(VALIDATION_EXEC, "def acceptPrepared (",
        "  let nextDeferredBalance := before.deferredValueBalance + prepared.deferredNetChange\n",
        "  let nextDeferredBalance := before.deferredValueBalance + 2 * prepared.deferredNetChange\n")
    frozen_sprout = Edit(LEDGER, "def trackedLedgerValue (",
        "  state.transparentValueBalance + state.sprout.valueBalance + state.sapling.valueBalance +\n",
        "  state.transparentValueBalance + state.sapling.valueBalance +\n")
    reserve_issued = Edit(LEDGER, "def trackedLedgerValue (",
        "    state.orchard.valueBalance + state.ironwood.valueBalance + state.deferredValueBalance\n",
        "    state.orchard.valueBalance + state.ironwood.valueBalance + state.deferredValueBalance + state.nsmValueBalance\n")
    return {
        "source-only-drop-ironwood": ("source-only", (source_drop, _proof_repair(0, 6))),
        "coupled-drop-ironwood": ("coupled-source-execution", (source_drop, exec_drop, _proof_repair(0, 0))),
        "coupled-double-ironwood": ("coupled-source-execution", (source_double, exec_double, _proof_repair(12, 12))),
        "coupled-sign-erases-intermediate": ("coupled-source-execution", (signed_source, signed_exec,
            _example_repair(
                "example : stageOperandRejected = true ∧ stageAddBounded = true ∧ stageSignedRejected = true := by decide\n",
                "example : stageOperandRejected = true ∧ stageAddBounded = true ∧ stageSignedRejected = false := by decide\n"))),
        "coupled-gross-erases-stage": ("coupled-source-execution", (gross_source, gross_exec,
            _example_repair(
                "example : stageGrossRejected = true ∧ stageGrossPositive = true := by decide\n",
                "example : stageGrossRejected = false ∧ stageGrossPositive = true := by decide\n"),
            _example_repair(
                "example : stageOperandRejected = true ∧ stageAddBounded = true ∧ stageSignedRejected = true := by decide\n",
                "example : stageOperandRejected = false ∧ stageAddBounded = true ∧ stageSignedRejected = true := by decide\n"))),
        "execution-erases-signed-prefix": ("execution-stage", (prefix, _example_repair(
            "example : stagePrefixOn = true ∧ stagePrefixOff = true := by decide\n",
            "example : stagePrefixOn = false ∧ stagePrefixOff = true := by decide\n"))),
        "installed-omits-individual-bound": ("installed-component", (individual, _example_repair(
            "example : installedIndividualRejected = true ∧ installedTotalRejected = true ∧ installedDeferredOnce = true := by decide\n",
            "example : installedIndividualRejected = false ∧ installedTotalRejected = true ∧ installedDeferredOnce = true := by decide\n"))),
        "installed-doubles-deferred": ("installed-component", (deferred_install,
            _example_repair(
                "example : installedIndividualRejected = true ∧ installedTotalRejected = true ∧ installedDeferredOnce = true := by decide\n",
                "example : installedIndividualRejected = true ∧ installedTotalRejected = true ∧ installedDeferredOnce = false := by decide\n"),
            _example_repair(
                "example : preDebitDistinguished = true ∧ trackedLedgerValue issuedState = 20 := by decide\n",
                "example : preDebitDistinguished = false ∧ trackedLedgerValue issuedState = 20 := by decide\n"))),
        "issued-drops-frozen-sprout": ("source-ledger", (frozen_sprout, _example_repair(
            "example : preDebitDistinguished = true ∧ trackedLedgerValue issuedState = 20 := by decide\n",
            "example : preDebitDistinguished = true ∧ trackedLedgerValue issuedState = 13 := by decide\n"))),
        "issued-counts-reserve": ("source-ledger", (reserve_issued, _example_repair(
            "example : preDebitDistinguished = true ∧ trackedLedgerValue issuedState = 20 := by decide\n",
            "example : preDebitDistinguished = true ∧ trackedLedgerValue issuedState = 119 := by decide\n"))),
        "execution-merges-nullifier-namespaces": ("execution-stage", (Edit(
            VALIDATION_EXEC, "def applyOrdinary (",
            "  let ironwoodNullifiers ← addOrchardNullifiers fold.ironwoodNullifiers transaction.ironwood\n",
            "  let ironwoodNullifiers ← addOrchardNullifiers orchardNullifiers transaction.ironwood\n"),)),
        "source-ignores-zero-value-ironwood-events": ("source-only", (Edit(
            POOL_STATE_EFFECTS, "def sourcePoolOccurrences :",
            "        ironwoodNullifiers := SourceOrchardNullifiers transaction.ironwood\n"
            "        ironwoodCommitments := match transaction.ironwood with\n",
            "        ironwoodNullifiers := if transaction.ironwood.all (fun bundle => bundle.valueBalance = 0)\n"
            "          then [] else SourceOrchardNullifiers transaction.ironwood\n"
            "        ironwoodCommitments := match transaction.ironwood with\n"),)),
    }


def _projection_mutations() -> dict[str, tuple[str, tuple[Edit, ...]]]:
    source_tail = (
        "    Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.orchard),\n"
        "    Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.ironwood)⟩\n"
    )
    relation_tail = (
        "  ironwood : flows.ironwood = Flow.ofBalance "
        "(Zcash.Pools.Orchard.Historical.balance transaction.ironwood)\n"
    )
    ironwood = "Zcash.Pools.Orchard.Historical.balance transaction.ironwood"
    orchard = "Zcash.Pools.Orchard.Historical.balance transaction.orchard"
    variants = {
        "projection-drops-ironwood": "Flow.ofBalance 0",
        "projection-doubles-ironwood": f"Flow.ofBalance (2 * {ironwood})",
        "projection-reverses-ironwood": f"Flow.ofBalance (-{ironwood})",
        "projection-uses-orchard-for-ironwood": f"Flow.ofBalance ({orchard})",
    }
    return {
        name: ("source-only", (
            Edit(POOL_EFFECTS, "def sourceContributions (", source_tail,
                 f"    Flow.ofBalance ({orchard}),\n    {flow}⟩\n"),
            Edit(POOL_EFFECTS, "structure SourceTransactionContributions ", relation_tail,
                 f"  ironwood : flows.ironwood = {flow}\n"),
            _projection_example_repair(
                "example : exactProjection = true := by decide\n",
                "example : exactProjection = false := by decide\n"),
        )) for name, flow in variants.items()
    }


@dataclass(frozen=True)
class MutationImpact:
    witness: str
    positive: str
    fields: dict[str, dict[str, Any]]


def _projection_impact(balance: int) -> MutationImpact:
    flow = _shielded(balance)
    return MutationImpact("projection-modern-distinct", "projection-coordinate-inventory", {
        "projection-modern-distinct": {
            "ironwood": flow.__dict__, "outcome": "rejected", "total_delta": -7 + flow.delta,
        },
        "projection-gross-not-net": {
            "ironwood_deposit": flow.deposit, "outcome": "rejected",
            **({"ironwood_release": flow.release} if flow.release else {}),
        },
        "projection-ironwood-not-orchard": {"ironwood_delta": flow.delta, "outcome": "rejected"},
    })


# Exact changes from the independent baseline, including secondary effects.
# All fields not listed here must be unchanged, even in a coupled mutant.
MUTATION_IMPACTS = {
    "source-only-drop-ironwood": MutationImpact("ironwood-source-execution", "complete-contribution-inventory", {
        "ironwood-source-execution": {"source_correct": False, "source_value_out": 0, "outcome": "rejected"},
    }),
    "coupled-drop-ironwood": MutationImpact("ironwood-source-execution", "complete-contribution-inventory", {
        "ironwood-source-execution": {
            "source_correct": False, "source_value_out": 0,
            "execution_correct": False, "execution_value_out": 0, "outcome": "rejected",
        },
    }),
    "coupled-double-ironwood": MutationImpact("ironwood-source-execution", "complete-contribution-inventory", {
        "ironwood-source-execution": {
            "source_correct": False, "source_value_out": 12,
            "execution_correct": False, "execution_value_out": 12, "outcome": "rejected",
        },
    }),
    "coupled-sign-erases-intermediate": MutationImpact("coinbase-signed-intermediate", "gross-sprout-boundary", {
        "coinbase-signed-intermediate": {"source_rejected": False, "outcome": "accepted"},
    }),
    "coupled-gross-erases-stage": MutationImpact("gross-sprout-invalid", "gross-sprout-boundary", {
        "gross-sprout-invalid": {"source_rejected": False, "outcome": "accepted"},
        "operand-intermediate-bound": {"source_rejected": False, "outcome": "accepted"},
    }),
    "execution-erases-signed-prefix": MutationImpact("signed-prefix-scope-on", "signed-prefix-scope-off", {
        "signed-prefix-scope-on": {"rejected": False, "outcome": "accepted"},
    }),
    "installed-omits-individual-bound": MutationImpact("installed-individual-bound", "deferred-installed-once", {
        "installed-individual-bound": {"rejected": False, "outcome": "accepted"},
    }),
    "installed-doubles-deferred": MutationImpact("deferred-installed-once", "issued-retains-frozen-sprout", {
        "deferred-installed-once": {"accepted": False, "outcome": "rejected", "after": 11},
        "deferred-predebit-unresolved": {"operational_accepted": False, "installed_after": None, "outcome": "rejected"},
    }),
    "issued-drops-frozen-sprout": MutationImpact("issued-retains-frozen-sprout", "deferred-installed-once", {
        "issued-retains-frozen-sprout": {"issued": 13, "outcome": "rejected"},
    }),
    "issued-counts-reserve": MutationImpact("issued-retains-frozen-sprout", "deferred-installed-once", {
        "issued-retains-frozen-sprout": {"issued": 119, "outcome": "rejected"},
    }),
    "execution-merges-nullifier-namespaces": MutationImpact(
        "zero-balance-modern-namespaces", "complete-contribution-inventory", {
            "zero-balance-modern-namespaces": {
                "equal_bytes_in_both": False, "within_pool_duplicate_rejected": False, "outcome": "rejected",
            },
        }),
    "source-ignores-zero-value-ironwood-events": MutationImpact(
        "zero-balance-modern-namespaces", "complete-contribution-inventory", {
            "zero-balance-modern-namespaces": {"ordered_zero_value_events": False},
        }),
    "projection-drops-ironwood": _projection_impact(0),
    "projection-doubles-ironwood": _projection_impact(-12),
    "projection-reverses-ironwood": _projection_impact(6),
    "projection-uses-orchard-for-ironwood": _projection_impact(7),
}


def _assert_mutation(observed: dict[str, Any], name: str, target: str) -> dict[str, Any]:
    if target == SOURCE_TARGET:
        schema, expected = SOURCE_SCHEMA, reference_cases()
    else:
        require(target == PROJECTION_TARGET, f"{name}: unknown mutation target {target}")
        schema, expected = PROJECTION_SCHEMA, reference_projection_cases()
    try:
        cases = _probe_cases(observed, schema, expected, name)
    except QualificationError as error:
        raise _MutationFailure("structural-evidence-failure", str(error)) from error

    impact = MUTATION_IMPACTS[name]
    witness, positive = impact.witness, impact.positive
    try:
        require(witness in impact.fields and positive not in impact.fields
                and expected[positive]["outcome"] == "accepted", f"{name}: invalid witness or positive")
        _strict_equal(cases[positive], expected[positive], f"{name} unchanged positive {positive}")
        changes = {}
        for case, fields in impact.fields.items():
            original = expected[case]
            require(set(fields) <= original.keys() and fields.keys().isdisjoint({"stage", "scope"}),
                    f"{name}.{case}: impact changes the schema or reached stage")
            require(fields and all(original[field] != after for field, after in fields.items()),
                    f"{name}.{case}: non-distinguishing impact")
            expected[case] = {**original, **fields}
            changes[case] = {
                "stage": original["stage"],
                "fields": {field: {"before": original[field], "after": after} for field, after in fields.items()},
            }
        for case, row in expected.items():
            _strict_equal(cases[case], row, f"{name}.{case}")
    except QualificationError as error:
        raise _MutationFailure("invalid-experiment", str(error)) from error
    return {
        "outcome": "behavioral-kill", "witness": witness, "stage": changes[witness]["stage"],
        "diagnostic": f"{name}: exact impact at {witness}; {positive} unchanged",
        "inventory": {"schema": schema, "caseIds": sorted(cases)},
        "semanticChanges": changes, "unaffectedPositive": {"id": positive, "observation": cases[positive]},
    }


def _run_mutation(root: Path, output: Path, name: str, kind: str, edits: tuple[Edit, ...], *,
                  target: str) -> tuple[dict[str, Any], list[dict[str, Any]], list[dict[str, Any]]]:
    work = output / name
    work.mkdir()
    commands: list[dict[str, Any]] = []
    receipt: dict[str, Any] = {"id": name, "kind": kind, "expected": "behavioral-detection",
                               "target": target, "commands": commands}
    record = work / "receipt.json"
    try:
        with isolated_lean(root, work, edits, receipt) as mutant:
            build_lean(mutant, work, target, commands, seconds=180, memory_mib=4096)
            binary = mutant / ".lake" / "build" / "bin" / target
            if not binary.is_file():
                raise _MutationFailure("invalid-experiment", f"{name}: build produced no probe")
            archived = work / target
            shutil.copy2(binary, archived)
            receipt["executable"] = identity(archived, executable=True)
            observed = _read_probe(root, work, archived, "mutant", commands)
        receipt.update(_assert_mutation(observed, name, target))
    except (QualificationError, InvalidMutation, OSError) as cause:
        if isinstance(cause, _MutationFailure):
            failure = cause
        elif isinstance(cause, (ProcessDeadline, ProcessResourceLimit, FileNotFoundError)):
            failure = _MutationFailure("blocked", str(cause))
        elif isinstance(cause, InvalidMutation):
            failure = _MutationFailure("invalid-experiment", str(cause))
        else:
            # These operators require an executing probe. Neither a compiler
            # refusal nor a failed launch is evidence of a behavioral kill.
            failure = _MutationFailure("unrelated-execution-failure", str(cause))
        receipt.update(outcome=failure.classification, diagnostic=failure.diagnostic)
        _dump(record, receipt)
        if failure is cause:
            raise
        raise failure from cause
    _dump(record, receipt)
    artifacts = [identity(record), receipt["patch"], receipt["executable"],
                 *(row[key] for row in commands for key in ("stdout", "stderr"))]
    return receipt, artifacts, commands


def run(root: Path, output: Path, *, source_lean: Path | None = None,
        projection_lean: Path | None = None) -> tuple[dict[str, int], list[dict[str, Any]], list[dict[str, Any]]]:
    """Compare both registered accounting probes with frozen independent arithmetic.

    Neither supplied component is presented as a raw-byte, native-verification,
    or accepted-history observation.  `source_lean` and `projection_lean` bind
    the exact separately registered executables when they are outside Lake's
    selected build directory.
    """
    output.mkdir(parents=True, exist_ok=False)
    source_binary = source_lean if source_lean is not None else (
        root / "lean" / ".lake" / "build" / "bin" / SOURCE_TARGET)
    projection_binary = projection_lean if projection_lean is not None else (
        root / "lean" / ".lake" / "build" / "bin" / PROJECTION_TARGET)
    require(source_binary.is_file(), f"cross-pool source probe is unavailable: {source_binary}")
    require(projection_binary.is_file(), f"cross-pool projection probe is unavailable: {projection_binary}")
    sealed = frozen_paths([
        root / "lean" / SOURCE_SPEC, root / "lean" / EXEC, root / "lean" / LEDGER,
        root / "lean" / POOL_EFFECTS, root / "lean" / ACCOUNTING_POOL_EFFECTS,
        root / "lean" / POOL_STATE_EFFECTS,
        root / "lean" / SOURCE_PROBE, root / "lean" / PROJECTION_PROBE,
        source_binary, projection_binary,
    ])
    source_commands: list[dict[str, Any]] = []
    projection_commands: list[dict[str, Any]] = []
    source_document = _read_probe(root, output, source_binary, "source-direct", source_commands)
    projection_document = _read_probe(root, output, projection_binary, "projection-direct", projection_commands)
    source_cases = _validate_source(source_document)
    projection_cases = _validate_projection(projection_document)
    controls = _evidence_controls(source_document)
    mutations: list[dict[str, Any]] = []
    artifacts: list[dict[str, Any]] = [
        *(row[key] for row in (*source_commands, *projection_commands) for key in ("stdout", "stderr")),
    ]
    source_mutations = _mutations()
    mutation_plans = {**source_mutations, **_projection_mutations()}
    require(tuple(mutation_plans) == MUTATION_IDS == tuple(MUTATION_IMPACTS),
            "cross-pool accounting mutation or impact inventory differs")
    for name, (kind, edits) in mutation_plans.items():
        target = SOURCE_TARGET if name in source_mutations else PROJECTION_TARGET
        mutation, mutation_artifacts, _ = _run_mutation(root, output, name, kind, edits, target=target)
        mutations.append(mutation)
        artifacts.extend(mutation_artifacts)
    require(unchanged(sealed), "cross-pool accounting baseline changed during evidence collection")
    require(tuple(mutation["id"] for mutation in mutations) == MUTATION_IDS,
            "cross-pool accounting mutation inventory differs")
    require(tuple(controls) == EVIDENCE_CONTROL_IDS, "cross-pool accounting evidence-control inventory differs")
    mutation_families: dict[str, list[str]] = {}
    for mutation in mutations:
        mutation_families.setdefault(_mutation_family(mutation["kind"]), []).append(mutation["id"])
    receipt = output / "comparison.json"
    receipt.write_text(json.dumps({
        "source_schema": SOURCE_SCHEMA,
        "projection_schema": PROJECTION_SCHEMA,
        "bindings": sealed,
        "control_scripts": list(CONTROL_SCRIPTS),
        "families": {
            **{name: list(case_ids) for name, case_ids in FAMILIES.items()},
            "cross-pool-evidence-controls": list(EVIDENCE_CONTROL_IDS),
            **mutation_families,
        },
        "controls": controls,
        "mutations": mutations,
        "source_commands": source_commands,
        "projection_commands": projection_commands,
    }, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    artifacts.append(identity(receipt))
    counts = {
        **{family: len(case_ids) for family, case_ids in FAMILIES.items()},
        "cross-pool-evidence-controls": len(EVIDENCE_CONTROL_IDS),
        **{family: len(ids) for family, ids in mutation_families.items()},
    }
    require(all(count > 0 for count in counts.values()), "cross-pool accounting has an empty family")
    rows: list[dict[str, Any]] = [
        {"id": "cross-pool-source-probe", "family": "cross-pool-source-probe",
         "level": "supplied-component", "commands": source_commands, "executions": 1},
        {"id": "cross-pool-projection-probe", "family": "cross-pool-authoritative-projection",
         "level": "authoritative-projection", "commands": projection_commands, "executions": 1},
    ]
    rows.extend({"id": name, "family": family, "level": "supplied-component", "executions": 1, **source_cases[name]}
                for family, names in FAMILIES.items() if family != "cross-pool-authoritative-projection"
                for name in names if name in source_cases)
    rows.extend({"id": name, "family": "cross-pool-authoritative-projection",
                 "level": "authoritative-projection", "executions": 1, **projection_cases[name]}
                for name in FAMILIES["cross-pool-authoritative-projection"])
    rows.extend({"id": name, "family": "cross-pool-evidence-controls", "level": "evidence-control",
                 "outcome": "structural-evidence-failure", "diagnostic": diagnostic, "executions": 1}
                for name, diagnostic in controls.items())
    rows.extend({"id": item["id"], "family": _mutation_family(item["kind"]), "level": item["kind"],
                 "outcome": item["outcome"], "diagnostic": item["diagnostic"], "witness": item["witness"],
                 "stage": item["stage"], "inventory": item["inventory"], "semanticChanges": item["semanticChanges"],
                 "unaffectedPositive": item["unaffectedPositive"],
                 "commands": item["commands"], "executions": 1} for item in mutations)
    return counts, rows, artifacts
