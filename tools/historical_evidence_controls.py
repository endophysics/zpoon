"""Challenge the actual bounded NU6 receipt without rewriting its evidence."""
from __future__ import annotations

import json
from pathlib import Path
import shutil

from observations import fresh_pass, identity
from qualification import QualificationError, require


LEDGER_CONTROLS = {
    "no-deferred-comparison", "earlier-native-failure-before-intended-control",
    "unsupported-credited-as-consensus-rejection", "operational-credited-as-consensus-rejection",
    "unrelated-stage-credited-as-targeted-rejection",
}


def qualify(path: Path, *, contract: str, source: str, toolchains: dict, required: list[dict]) -> list[dict]:
    from execution import InvalidObservation, scenario_receipts

    observation = json.loads(path.read_bytes())
    require(observation["scenario"] == "configured-regtest-nu6" and observation["workload"] == "bounded-verification",
            "evidence control requires the current genuine configured NU6 observation")
    binding = {"contract": contract, "source": source, "toolchains": toolchains}
    require(fresh_pass(observation, **binding), "cannot challenge stale or failed genuine NU6 evidence")
    require(not fresh_pass({**observation, "executions": 0}, **binding), "accepted zero executions from a passing row")
    controls = [{"id": "credit-zero-work", "outcome": "behavioral-kill"}]
    observed = {family: count for scenario in observation["scenarios"].values() for family, count in scenario.items()}
    require(scenario_receipts(required, observed) == observation["scenarios"],
            "actual NU6 case no longer satisfies the declared required families")
    family = "nu6-deferred"
    require(type(observed.get(family)) is int and observed[family] > 0, "genuine deferred observations are required")
    try:
        scenario_receipts(required, {key: count for key, count in observed.items() if key != family})
    except InvalidObservation as error:
        require(str(error).endswith("did not execute required families: ['nu6-deferred']"),
                "missing family was rejected at an unrelated gate")
        controls.append({"id": "suppress-required-family", "outcome": "behavioral-kill", "diagnostic": str(error)})
    else:
        raise ValueError("qualification credited an absent mandatory NU6 family")
    omissions = observation["detail"]["nu6Ledger"]["omissionRejections"]
    require(LEDGER_CONTROLS <= omissions.keys(), "current NU6 receipt is missing genuine evidence perturbations")
    controls.extend({"id": name, "outcome": "behavioral-kill", "diagnostic": omissions[name]}
                    for name in sorted(LEDGER_CONTROLS))
    expected = {"flip-invoked-verdict", "substitute-copied-formula-origin"}
    policy, = [item for item in observation["evidence"] if Path(item["path"]).name == "configured-claim-verdict-mutation.json"]
    perturbed = json.loads(Path(policy["path"]).read_bytes())["controls"]
    require({item["id"] for item in perturbed} == expected and all(item["observed"] != item["perturbed"] for item in perturbed),
            "configured oracle perturbation did not preserve both actual distinguishing controls")
    controls.extend({"id": item["id"], "outcome": "behavioral-kill", "diagnostic": item["rejection"], "class": "oracle-expectation"}
                    for item in perturbed)
    return [{"class": "evidence-consumer", "observationLevel": "genuine-evidence-consumer", "input": identity(path),
             "executions": 1, **item} for item in controls]


def reject_case_inventory_changes(requirements: dict, planned: list[dict], observations: dict, *,
                                  seed: int, generated: int, evidence: Path) -> list[dict]:
    from historical_cases import require_completed, require_inventory

    def without(rows: list[dict], name: str) -> list[dict]:
        changed = [row for row in rows if row["id"] != name]
        require(len(changed) + 1 == len(rows), f"inventory control requires the executed case {name}")
        return changed

    before = "upgrade-context-before-nu6"
    truncated = without(planned, before)
    substitute = next(row for row in planned if row["id"] == before)
    trials = [
        ("omit-required-positive-plan", before, truncated, None),
        ("substitute-unrelated-planned-case", before, [*truncated, {**substitute, "id": "unrelated-control"}], None),
    ]
    for name, case in (("omit-required-negative-observation", "upgrade-v5-rejects-previous-branch"),
                       ("omit-required-capability-observation", "upgrade-nu7-false-height-no-native-dispatch")):
        trials.append((name, case, None, {**observations, "executed": without(observations["executed"], case)}))
    for name in ("monetary-installed-six-coordinate-total-ironwood", "nullifier-ironwood-activation-independent-installation"):
        trials.append((f"omit-{name}", name, None, {**observations, "executed": without(observations["executed"], name)}))
    if generated:
        sample = next(row["id"] for row in observations["executed"] if row["domain"] == "funding" and row["generator"])
        trials.append(("omit-generated-family-observation", "generated neutral family budget", None,
                       {**observations, "executed": without(observations["executed"], sample)}))
        family = "nullifier-ironwood-lcg-v1"
        sample = next(row["id"] for row in observations["executed"] if (row["generator"] or {}).get("name") == family)
        trials.append(("omit-ironwood-generated-family-observation", f"transition/{family}", None,
                       {**observations, "executed": without(observations["executed"], sample)}))
    results = []
    bound = identity(evidence)
    for name, diagnostic, plan, output in trials:
        try:
            if plan is not None:
                require_inventory(requirements, plan, seed=seed, generated=generated)
            else:
                require_completed(requirements, planned, output, seed=seed, generated=generated)
        except QualificationError as error:
            require(diagnostic in str(error), f"{name}: inventory rejected for an unrelated reason: {error}")
            results.append({"id": name, "class": "evidence-consumer", "outcome": "behavioral-kill",
                            "observationLevel": "component-inventory-consumer", "input": bound, "diagnostic": str(error)})
        else:
            raise QualificationError(f"{name}: required work disappeared without a selection failure")
    return results


def reject_boundary_omissions(stage: Path, required: list[dict], campaign: Path,
                             experiments: list[dict], operators: dict) -> list[dict]:
    from execution import InvalidObservation, scenario_receipts
    from historical_adversarial import _expect_results
    from historical_genesis_mutants import GENESIS_OPERATORS
    from historical_nu7_accounting_mutants import NU7_ACCOUNTING_OMISSIONS
    from historical_mutants import LEGACY_VERSION_COUPLED_CAP, LEGACY_VERSION_EXEC_CAP, NU7, SOURCE_DOMAIN
    from historical_native_mutation import (
        IRONWOOD_ANCHOR, IRONWOOD_FLAGS, IRONWOOD_RECOVERY, IRONWOOD_WHOLE_BUNDLE, MAINNET_FUNDING_CAP, ORCHARD_POST,
        NU7_OLD_BRANCH_SCRIPT,
    )
    from historical_nu63_evidence import MIXED_PROOF_CONTROL, SAPLING_ANCHOR_CONTROL, V5_RESTRICTIONS

    observation = json.loads(stage.read_bytes())
    scopes = observation["scenarios"]
    families = {family: count for counts in scopes.values() for family, count in counts.items()}
    require(scenario_receipts(required, families) == scopes, "NU6.3 stage lacks its required family inventory")
    _expect_results(experiments, operators)
    controls = []

    def detected(name: str, field: Path, error: ValueError) -> None:
        controls.append({"id": f"omit-{name}", "class": "evidence-consumer", "outcome": "behavioral-kill",
                         "observationLevel": "boundary-inventory-consumer", "input": identity(field),
                         "diagnostic": str(error)})

    for family in ("nu63-mainnet-funding-profile", "nu63-mainnet-funding-initialization",
                   "nu63-v6-digest-vectors", "nu63-nu7-capability", "nu63-ironwood-state-anchor-nullifier",
                   "nu63-ironwood-receipt-and-frontier-binding", "nu63-history-v3-transition",
                   "nu63-v6-sapling-spend-anchor-binding", "nu63-mixed-ironwood-proof-binding",
                   "nu63-v5-supplied-projection-restrictions"):
        try:
            scenario_receipts(required, {key: value for key, value in families.items() if key != family})
        except InvalidObservation as error:
            require(str(error).endswith(f"did not execute required families: ['{family}']"),
                    f"missing {family} was rejected at an unrelated gate")
            detected(family, stage, error)
        else:
            raise QualificationError(f"credited an absent {family} receipt")
    for operator in (SOURCE_DOMAIN.name, LEGACY_VERSION_EXEC_CAP.name, LEGACY_VERSION_COUPLED_CAP.name,
                     MAINNET_FUNDING_CAP, ORCHARD_POST.id, IRONWOOD_ANCHOR.id, IRONWOOD_FLAGS.id,
                     IRONWOOD_RECOVERY.id, IRONWOOD_WHOLE_BUNDLE.id, *(item.name for item in GENESIS_OPERATORS),
                     "ironwood-prefix-omit", "ironwood-installed-total-omit-coupled",
                     "nullifier-ironwood-alias-orchard-coupled", *(item.name for item in NU7),
                     *NU7_ACCOUNTING_OMISSIONS, NU7_OLD_BRANCH_SCRIPT.id):
        try:
            _expect_results([row for row in experiments if row["id"] != operator], operators)
        except QualificationError as error:
            require(str(error).endswith(f"missing=['{operator}']"), "omitted mutation failed at an unrelated gate")
            detected(operator, campaign, error)
        else:
            raise QualificationError(f"credited an absent {operator} result")
    review = observation["detail"]["nu63ReviewOmissionRejections"]
    names = {"substitute-output-only-for-v6-sapling-spend",
             *(f"omit-{name}" for name in (SAPLING_ANCHOR_CONTROL, MIXED_PROOF_CONTROL, *V5_RESTRICTIONS))}
    require(review.keys() == names and all(isinstance(error, str) and error for error in review.values()),
            "NU6.3 stage did not challenge every targeted review witness")
    controls.extend({"id": name, "class": "evidence-consumer", "outcome": "behavioral-kill",
                     "observationLevel": "boundary-inventory-consumer", "input": identity(stage),
                     "diagnostic": review[name]} for name in sorted(names))
    return controls


def reject_moving_reference(output: Path, selected_candidate: dict, selected_reference: dict) -> dict:
    """A changed candidate must not authorize demonstrably different oracle bytes."""
    from historical_mutation import unchanged

    bindings = {}
    for role, selected in (("candidate", selected_candidate), ("reference", selected_reference)):
        trial = output / ("substituted-" + role)
        shutil.copy2(selected["path"], trial)
        frozen = identity(trial, executable=True)
        require(frozen["sha256"] == selected["sha256"], f"identity control started from different {role} bytes")
        with trial.open("ab") as stream:
            stream.write(b"\nexplicit-adversarial-identity-control\n")
        after = identity(trial, executable=True)
        require(after["sha256"] != frozen["sha256"], f"{role} control did not change bytes")
        bindings[role] = {"selected": selected, "before": frozen, "after": after}
    require(not unchanged([bindings["reference"]["before"]]) and unchanged([selected_candidate, selected_reference]),
            "changed reference bytes were not detected independently of the candidate")
    return {"id": "candidate-and-reference-change", "class": "oracle-expectation",
            "observationLevel": "identity-control", "outcome": "integrity-detection", "executions": 1,
            "bindings": bindings}
