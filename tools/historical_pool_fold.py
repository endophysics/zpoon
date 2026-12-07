"""Qualify the real Lean and Zebra accounting components, not full blocks."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil

from historical_mutants import ORDINARY_GUARD
from historical_mutation import Edit, build_lean, isolated_lean
from historical_nu5_evidence import require
from monetary_cases import MAX_MONEY
from observations import identity
from qualification import run_process

SCOPE = "synthetic-accounting-components"
LEAN_TARGET = "historical_pool_fold_probe"
ZEBRA_TARGET = "historical-pool-fold-probe"
EXEC = Path("Zcash/Validation/Historical/Exec.lean")
FOLD_STAGE = "Block::chain_value_pool_change"
INSTALL_STAGE = "ValueBalance::add_chain_value_pool_change"
FEE_CAP = "within-range-cancellation"
FEE_OVERFLOW = "ordinary-fee-accumulation-over-cap"
EXPECTED = {
    "overshoot-then-cancel": f"{FOLD_STAGE}: transparent",
    "balanced-transaction-staging": None,
    FEE_CAP: None,
    "coinbase-prefix": f"{FOLD_STAGE}: transparent",
    "deferred-once": None,
    **{
        f"{pool}-{limit}": f"{FOLD_STAGE}: {pool}" if crosses else None
        for pool in ("transparent", "sprout", "sapling", "orchard")
        for limit, crosses in (("max", False), ("min", False), ("above-max", True), ("below-min", True))
    },
    "installed-pool-bound": f"{INSTALL_STAGE}: transparent",
    "installed-total-bound": f"{INSTALL_STAGE}: total",
    "installed-boundary": None,
}
LEAN_CONTROLS = {
    "pre-canopy-unchanged", "canopy-guard-active", "zcashd-only-prefix-unchanged",
    "zcashd-only-install-unchanged", "worker-prepare-nonmutation",
}


SEMANTIC_INPUT_FIELDS = {
    "comparison_kind", "entrypoint", "observation_stage", "pool_sign_convention", "direct_guard",
    "supplied_context", "supplied_state", "transactions", "unchecked_synthetic_proof_bundles",
}
IDENTICAL_INPUT = "identical-input"
PAIRED_WITNESS = "paired-property-witness"
EXTENSIONS = {"installed-negative-transparent": False, "funding-basis-excludes-positive-fees": True,
              FEE_OVERFLOW: False}


def _semantic_input_digest(value: object, source: str, case: str) -> str:
    require(isinstance(value, dict), f"pool-fold {source} semantic input is not an object: {case}")
    require(SEMANTIC_INPUT_FIELDS <= value.keys(),
            f"pool-fold {source} semantic input is incomplete: {case}")
    require(value["comparison_kind"] in {IDENTICAL_INPUT, PAIRED_WITNESS},
            f"pool-fold {source} semantic input has an unknown relation: {case}")
    require(all(isinstance(value[field], str) and value[field] for field in
                ("entrypoint", "observation_stage", "pool_sign_convention")),
            f"pool-fold {source} semantic input lacks observation provenance: {case}")
    require(type(value["direct_guard"]) is bool and isinstance(value["supplied_context"], dict)
            and isinstance(value["supplied_state"], dict) and isinstance(value["transactions"], list)
            and isinstance(value["unchecked_synthetic_proof_bundles"], list) and "expected" not in value,
            f"pool-fold {source} semantic input has the wrong wire shape: {case}")
    if source == "zebra":
        v6 = value.get("zebra_synthetic_v6_transactions")
        require(isinstance(v6, list) and all(isinstance(item, str) for item in v6),
                f"pool-fold Zebra V6 provenance is missing: {case}")
        v6_transactions = {
            transaction.get("kind") for transaction in value["transactions"]
            if isinstance(transaction, dict) and transaction.get("format") == "v6"
        }
        require(set(v6) == v6_transactions,
                f"pool-fold Zebra V6 provenance does not match decoded transactions: {case}")
    canonical = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                           allow_nan=False).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def _fee_boundary_input(value: dict, starting_fees: int) -> dict:
    # NU6 V4: the first transaction withdraws from Sapling without a fee. The
    # second spends exactly that earlier output and deposits zero. Only the
    # supplied accumulator differs across the two executable observations.
    maximum = str(MAX_MONEY)
    no_other_flows = {"format": "v4", "sprout_vpub_old": "0", "sprout_vpub_new": "0",
                      "orchard_value_balance": "0"}
    transactions = [
        {**no_other_flows, "kind": "sapling-withdrawal", "transparent_inputs": [],
         "transparent_outputs": [maximum], "sapling_value_balance": maximum},
        {**no_other_flows, "kind": "cancelling-transparent-spend", "transparent_inputs": [maximum],
         "transparent_outputs": ["0"], "sapling_value_balance": "0"},
    ]
    require((value["entrypoint"], value["observation_stage"], value["direct_guard"]) ==
            ("applyOrdinaries", "ordinary.fee-total", False)
            and value["transactions"] == transactions
            and value.get("supplied_components") == {
                "supplied_fold": dict.fromkeys(("transparent", "sprout", "sapling", "orchard", "deferred"), "0"),
                "starting_fees": str(starting_fees),
            }, "pool-fold fee boundary has different checked inputs or stage")
    return {"stage": "ordinary.fee-total", "feesInOrder": [0, MAX_MONEY], "startingFees": starting_fees,
            "uncheckedTotal": starting_fees + MAX_MONEY, "maxMoney": MAX_MONEY}


def _semantic_input_digests(lean: dict, zebra: dict) -> dict[str, dict[str, object]]:
    lean_inputs, zebra_inputs = lean.get("semantic_inputs"), zebra.get("semantic_inputs")
    require(isinstance(lean_inputs, dict) and isinstance(zebra_inputs, dict)
            and lean_inputs.keys() == zebra_inputs.keys() == EXPECTED.keys(),
            "pool-fold semantic input inventory differs")
    bindings = {}
    for case in EXPECTED:
        lean_input, zebra_input = lean_inputs[case], zebra_inputs[case]
        lean_digest = _semantic_input_digest(lean_input, "Lean", case)
        zebra_digest = _semantic_input_digest(zebra_input, "Zebra", case)
        same_input = lean_digest == zebra_digest
        relation = lean_input["comparison_kind"]
        require(relation == zebra_input["comparison_kind"],
                f"pool-fold semantic input relation differs: {case}")
        require(relation == (IDENTICAL_INPUT if same_input else PAIRED_WITNESS),
                f"pool-fold semantic input relation is misclassified: {case}")
        bindings[case] = {
            "comparison_kind": relation,
            "lean_sha256": lean_digest,
            "zebra_sha256": zebra_digest,
        }
        if case == FEE_CAP:
            bindings[case]["feeBoundary"] = _fee_boundary_input(lean_input, 0)
    return bindings


def _extension_input_digest(lean: dict) -> dict[str, object]:
    extensions = lean.get("extension_cases")
    require(isinstance(extensions, dict) and extensions.keys() == EXTENSIONS.keys(),
            "pool-fold Lean extension inventory differs")
    bindings = {}
    for name, accepted in EXTENSIONS.items():
        extension = extensions[name]
        require(isinstance(extension, dict) and extension.get("scope") == "synthetic-supplied-parent"
                and extension.get("accepted") is accepted and set(extension) == {"scope", "accepted", "input"},
                f"pool-fold Lean extension verdict differs: {name}")
        bindings[name] = {"scope": extension["scope"], "accepted": accepted,
                          "lean_sha256": _semantic_input_digest(extension["input"], "Lean extension", name)}
        if name == FEE_OVERFLOW:
            bindings[name]["feeBoundary"] = _fee_boundary_input(extension["input"], 1)
    return bindings


def compare(lean: dict, zebra: dict) -> tuple[dict[str, dict[str, object]], dict[str, object]]:
    require(lean.get("scope") == zebra.get("scope") == SCOPE, "pool-fold evidence has the wrong scope")
    require(lean["cases"].keys() == zebra["cases"].keys() == EXPECTED.keys(), "pool-fold case inventory differs")
    input_digests = _semantic_input_digests(lean, zebra)
    extension_digest = _extension_input_digest(lean)
    errors = zebra["source_errors"]
    require(errors.keys() == {case for case, error in EXPECTED.items() if error is not None},
            "pool-fold Zebra source-error inventory differs")
    for case, error in EXPECTED.items():
        accepted = error is None
        require(zebra["cases"][case] is accepted and (accepted or errors[case].startswith(error + " (")),
                f"pool-fold Zebra source stage differs: {case}")
        require(lean["cases"][case] is accepted, f"pool-fold Lean/Zebra verdict differs: {case}")
    require(lean["controls"] == dict.fromkeys(LEAN_CONTROLS, True), "pool-fold scope or nonmutation control failed")
    return input_digests, extension_digest


def qualify_pool_fold(root: Path, work: Path, lean: Path, zebra: Path) -> tuple[dict, list[dict], list[dict], dict]:
    work.mkdir()
    profile = root / "profiles/zcash-historical-mainnet-v2.json"
    commands = []

    def observe(label: str, argv: list[str]) -> dict:
        _, stdout, _ = run_process(root, work, label, argv, commands)
        return json.loads(Path(stdout).read_bytes())

    executables = [identity(program, executable=True) for program in (lean, zebra)]
    candidate = observe("lean", [str(lean), str(profile)])
    reference = observe("zebra", [str(zebra)])
    input_digests, extension_digest = compare(candidate, reference)

    # Build an isolated executable with only the ordinary prefix guard removed.
    # The selected guard and all baseline/reference inputs remain frozen.
    original = root / "lean" / EXEC
    mutation = {
        "ordinaryGuardSha256": hashlib.sha256(ORDINARY_GUARD.encode("utf-8")).hexdigest(),
        "selectedGuardSource": identity(original),
    }
    bypassed = work / "lean-bypassed"
    with isolated_lean(root, work, (
        Edit(EXEC.as_posix(), "def applyOrdinary", ORDINARY_GUARD, ""),
    ), mutation) as mutant_lean:
        build_lean(mutant_lean, work, LEAN_TARGET, commands, seconds=300, memory_mib=4096)
        shutil.copy2(mutant_lean / ".lake/build/bin" / LEAN_TARGET, bypassed)
    executables.append(identity(bypassed, executable=True))
    changed = observe("bypass-run", [str(bypassed), str(profile)])
    require(changed["cases"]["overshoot-then-cancel"] is True, "pool-fold bypass did not execute the wrong acceptance")
    bypass_input_digests = _semantic_input_digests(changed, reference)
    bypass_extension_digest = _extension_input_digest(changed)
    try:
        compare(changed, reference)
    except ValueError as error:
        diagnostic = str(error)
        require(diagnostic == "pool-fold Lean/Zebra verdict differs: overshoot-then-cancel",
                f"pool-fold bypass failed at the wrong gate: {diagnostic}")
    else:
        raise ValueError("pool-fold differential accepted recompiled bypass")

    receipt = work / "comparison.json"
    receipt.write_text(json.dumps({
        "scope": SCOPE,
        "cases": candidate["cases"],
        "controls": candidate["controls"],
        "semantic_input_digests": input_digests,
        "extension_case": extension_digest,
        "bypass": diagnostic,
        "bypass_semantic_input_digests": bypass_input_digests,
        "bypass_extension_case": bypass_extension_digest,
        "selectedGuardSource": identity(original),
        "mutation": mutation,
        "commands": commands,
    }, indent=2) + "\n")
    evidence = [identity(receipt), mutation["patch"],
                *(row[key] for row in commands for key in ("stdout", "stderr"))]
    counts = {"checked-pool-fold-differential": len(EXPECTED), "checked-pool-fold-bypass": 1}
    return counts, evidence, executables, identity(profile)
