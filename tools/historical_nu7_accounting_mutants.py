"""Independent source-accounting countermodels for NU7 mutation evidence."""
from __future__ import annotations

import json
import os
from pathlib import Path

from historical_mutation import Edit, InvalidMutation, run_bounded, unchanged
from historical_mutants import Operator, ProofRejection
from lean_header import private_imports
from observations import identity, sha256
from qualification import require


SOURCE = "Zcash/Accounting/Historical/Spec.lean"
CONTROLS = "Tests.HistoricalNu7AccountingMutationControls"
KERNEL = "Tests.HistoricalNu7AccountingWitnessAudit"
FIXTURES = "Tests.HistoricalNu7AccountingMutationFixtures"
POSITIVE = "source_nsm_legitimate"
COUNTERMODEL = "nu7_accounting_countermodel"
AUDIT_PREFIX = "nu7-accounting-witness: "


class Countermodel:
    def __init__(self, proposition: str, dependency: str):
        self.proposition = proposition
        self.dependency = dependency


def _source_operator(name: str, witness: str, countermodel: Countermodel, edit: Edit,
                     line: int, obligation: str) -> tuple[Operator, Countermodel]:
    operator = Operator(
        name,
        "monetary",
        "source-only",
        "source",
        witness,
        (edit,),
        proof=CONTROLS,
        proof_rejection=ProofRejection(
            f"{witness} no longer follows from the NU7 source accounting rule",
            f"Tests/HistoricalNu7AccountingMutationControls.lean:{line}:",
            "Tactic `decide` proved that the proposition",
            (f"¬{countermodel.dependency}", "\nis false\n"),
        ),
        proof_only=True,
        source_obligation=obligation,
    )
    return operator, countermodel


NU7_ACCOUNTING_OMISSIONS = {operator.name: (operator, countermodel) for operator, countermodel in (
    _source_operator(
        "source-nsm-fee-partition-rounding",
        "fee_partition_rounding_is_rejected",
        Countermodel(
            "sourceNsmFeeContribution countermodelConsensus countermodelHeight 2 = 0",
            "sourceNsmFeeContribution",
        ),
        Edit(
            SOURCE,
            "def sourceNsmFeeContribution (",
            "if sourceNsmActive consensus height then nsmFeeContribution fees else 0",
            "if sourceNsmActive consensus height then\n"
            "  nsmFeeContribution (fees / 2) + nsmFeeContribution (fees - fees / 2)\n"
            "else 0",
        ),
        17,
        "rule:accounting:nu7-aggregate-fee-contribution",
    ),
    _source_operator(
        "source-nsm-positive-coefficient-1376",
        "positive_coefficient_is_rejected",
        Countermodel(
            "sourceAdditionalBlockSubsidy coefficientCountermodelConsensus countermodelHeight 10_000_000_000 = 1_376",
            "sourceAdditionalBlockSubsidy",
        ),
        Edit(
            SOURCE,
            "def sourceAdditionalBlockSubsidy (",
            "(nsmFractionNumerator consensus) (sourceNsmReissuanceActive consensus height)",
            "(if consensus.subsidy.postBlossomHalvingInterval = 1_680_000 then\n"
            "          nsmFractionNumerator consensus + 1 else nsmFractionNumerator consensus)\n"
            "          (sourceNsmReissuanceActive consensus height)",
        ),
        26,
        "rule:accounting:nu7-parent-reserve-reissuance",
    ),
    _source_operator(
        "source-nsm-public-configured-coefficient-mixup",
        "public_configured_coefficient_mixup_is_rejected",
        Countermodel(
            "sourceAdditionalBlockSubsidy configuredCoefficientCountermodelConsensus countermodelHeight "
            "10_000_000_000 = 1_375",
            "sourceAdditionalBlockSubsidy",
        ),
        Edit(
            SOURCE,
            "def sourceAdditionalBlockSubsidy (",
            "(nsmFractionNumerator consensus) (sourceNsmReissuanceActive consensus height)",
            "(if consensus.subsidy.postBlossomHalvingInterval = 288 then 1_375 "
            "else nsmFractionNumerator consensus) (sourceNsmReissuanceActive consensus height)",
        ),
        31,
        "rule:accounting:nu7-parent-reserve-reissuance",
    ),
    _source_operator(
        "source-nsm-current-fee-reissuance",
        "current_fee_reissuance_is_rejected",
        Countermodel(
            # A fee of 4 contributes 2 even under the equal-half rounding mutant.
            "sourceNextNsmValueBalance countermodelConsensus countermodelHeight 10_000_000_000 4 =\n"
            "  10_000_000_000",
            "sourceNextNsmValueBalance",
        ),
        Edit(
            SOURCE,
            "def sourceNextNsmValueBalance (",
            "sourceNsmReserveDebit consensus height storedParentReserve +",
            "sourceNsmLogicalParentReserve consensus height storedParentReserve -\n"
            "        sourceAdditionalBlockSubsidy consensus height\n"
            "          (storedParentReserve + sourceNsmFeeContribution consensus height fees) +",
        ),
        22,
        "rule:accounting:nu7-parent-reserve-reissuance",
    ),
    _source_operator(
        "source-nsm-reserve-identity",
        "reserve_identity_is_rejected",
        Countermodel(
            "sourceNextNsmValueBalance countermodelConsensus countermodelHeight 1 0 = 1",
            "sourceNextNsmValueBalance",
        ),
        Edit(
            SOURCE,
            "def sourceNextNsmValueBalance (",
            "sourceNsmReserveDebit consensus height storedParentReserve +",
            "storedParentReserve +",
        ),
        35,
        "rule:accounting:nu7-reserve-conservation",
    ),
)}
NU7_ACCOUNTING_OPERATORS = tuple(operator for operator, _ in NU7_ACCOUNTING_OMISSIONS.values())


def _label(mutated: bool) -> str:
    return "nu7-accounting-countermodel" if mutated else "nu7-accounting-baseline"


def _declarations(operator: Operator, mutated: bool) -> list[str]:
    return [f"{FIXTURES}.{POSITIVE}",
            f"{FIXTURES}.{COUNTERMODEL}" if mutated else f"{CONTROLS}.{operator.witness}"]


def _reports(transcript: str) -> list[dict]:
    return [json.loads(line.split(AUDIT_PREFIX, 1)[1]) for line in transcript.splitlines() if AUDIT_PREFIX in line]


def compile_witnesses(lean: Path, directory: Path, operator: Operator, commands: list[dict], *,
                      mutated: bool, seconds: int, memory_mib: int) -> dict:
    _, countermodel = NU7_ACCOUNTING_OMISSIONS[operator.name]
    target = COUNTERMODEL if mutated else f"{CONTROLS}.{operator.witness}"
    target_type = countermodel.proposition if mutated else "¬ " + countermodel.proposition
    script = directory / f"{_label(mutated)}.lean"
    with script.open("x", encoding="utf-8") as stream:
        imports = private_imports(lean, [KERNEL] if mutated else [KERNEL, CONTROLS])
        stream.write(f"module\n\npublic import {KERNEL}\n" + "\n".join(imports) + "\n")
        stream.write(f"\nnamespace {FIXTURES}\n")
        stream.write("open Zcash.Validation.Historical\n\n")
        if mutated:
            stream.write(f"public theorem {COUNTERMODEL} : {countermodel.proposition} := by\n  decide\n\n")
        stream.write(
            f"#audit_nu7_accounting_witness {POSITIVE} : "
            "sourceNsmFeeContribution countermodelConsensus 11 0 = 0 using sourceNsmFeeContribution\n"
        )
        stream.write(
            f"#audit_nu7_accounting_witness {target} : {target_type} "
            f"using {countermodel.dependency}\n\n"
        )
        stream.write(f"end {FIXTURES}\n")
    selected = identity(script)
    transcript, _, status = run_bounded(
        lean,
        directory,
        _label(mutated),
        [os.environ.get("ZPOON_LAKE", "lake"), "env", "lean", selected["path"]],
        commands,
        seconds=seconds,
        memory_mib=memory_mib,
        check=False,
    )
    if mutated and status != 0:
        raise InvalidMutation(f"NU7 accounting countermodel did not compile with its source audit (exit {status})")
    require(status == 0, f"{operator.name}: baseline NU7 accounting audit failed (exit {status})")
    require(unchanged([selected]), f"{operator.name}: audited NU7 accounting propositions changed during compilation")
    reports = _reports(transcript)
    declarations = _declarations(operator, mutated)
    require([report.get("declaration") for report in reports] == declarations,
            f"{operator.name}: {_label(mutated)} did not audit both exact witness declarations")
    for report, dependency in zip(reports, ("sourceNsmFeeContribution", countermodel.dependency), strict=True):
        expected = f"Zcash.Validation.Historical.{dependency}"
        # Lean 4.37 collects choice through the source arithmetic in these witnesses.
        require(isinstance(report.get("axioms"), list) and set(report["axioms"]) <= {"propext", "Classical.choice"}
                and report.get("directSourceDependencies") == [expected]
                and report.get("allowedSourceDirectDependencies") == [expected],
                f"{operator.name}: witness audit admitted an unexpected axiom or source dependency")
    return {
        "legitimate": reports[0],
        "target": reports[1],
        "script": selected,
        "compilation": commands[-1],
        "specSha256": sha256(lean / SOURCE),
    }


def require_nu7_accounting_comparison(row: dict) -> None:
    name = row["id"]
    operator, _ = NU7_ACCOUNTING_OMISSIONS[name]
    require(row.get("formal", {}).get("outcome") == "unchanged-claim-rejected",
            f"{name}: missing unchanged NU7 accounting claim rejection")
    comparison = row.get("accountingCountermodel", {})
    changes = row.get("changes", [])
    require(len(changes) == 1 and changes[0]["path"] == f"lean/{SOURCE}"
            and changes[0]["before"] != changes[0]["after"], f"{name}: wrong isolated NU7 accounting edit")
    for role, mutated, revision in (("baseline", False, "before"), ("mutant", True, "after")):
        observed = comparison.get(role, {})
        compilation = observed.get("compilation", {})
        script = observed.get("script", {})
        witnesses = [observed.get("legitimate", {}), observed.get("target", {})]
        require(compilation in row["commands"] and compilation.get("label") == _label(mutated)
                and compilation.get("exitCode") == 0 and compilation.get("timedOut") is False
                and [item.get("declaration") for item in witnesses] == _declarations(operator, mutated),
                f"{name}: missing compiled {role} NU7 accounting witness")
        require(observed.get("specSha256") == changes[0][revision]
                and compilation["command"][-2:] == ["lean", script.get("path")]
                and unchanged([script, compilation["stdout"], compilation["stderr"]])
                and _reports(Path(compilation["stdout"]["path"]).read_text(encoding="utf-8")) == witnesses,
                f"{name}: {role} NU7 accounting witnesses differ from the bound compiler output or source edit")
