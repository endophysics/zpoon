"""Execute bounded semantic experiments against the production historical functions."""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from itertools import repeat
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import sys
import time

import historical_cases
import historical_nullifier_reference as nullifier_comparison
from historical_genesis_mutants import (
    GENESIS_OMISSIONS, GENESIS_OPERATORS, KERNEL as GENESIS_KERNEL, compile_witnesses, require_genesis_comparison,
)
from historical_nu7_accounting_mutants import (
    KERNEL as NU7_ACCOUNTING_KERNEL, NU7_ACCOUNTING_OMISSIONS, NU7_ACCOUNTING_OPERATORS,
    compile_witnesses as compile_nu7_accounting_witnesses,
    require_nu7_accounting_comparison,
)
from historical_difficulty_mutants import (
    DIFFICULTY_OMISSIONS, DIFFICULTY_OPERATORS, INDEPENDENCE_CONTROL_SOURCE, INDEPENDENCE_REJECTIONS,
    KERNEL as DIFFICULTY_KERNEL, PROOFS as DIFFICULTY_PROOFS, REJECTION_PREFIX,
    compile_witnesses as compile_difficulty_witnesses, require_difficulty_comparison,
)
from historical_ironwood_monetary_mutants import IRONWOOD_MONETARY
from historical_ironwood_nullifier_mutants import IRONWOOD_NULLIFIERS
from historical_mutation import (
    InvalidMutation, build_lean, classify_error, frozen_paths, isolated_lean, run_bounded, unchanged,
)
from historical_mutants import (
    CLAIMS, COMPACT_EXPONENT_CONTROLS, CONTEXT, FUNDING, FUNDING_PHASE_CONTROLS, LEGACY_VERSION_COUPLED_CAP,
    LEGACY_VERSION_EXEC_CAP, MONEY, NATIVE, NULLIFIERS, NU7, NU61, NU62, NU63_COINBASE_COUPLED,
    POOL, PRE_NU5_NAMESPACE_MUTANT, SIGNED, SOURCE_DOMAIN, WIRE_COUPLED_CONTROLS, Operator,
)
from historical_native_mutation import MAINNET_FUNDING_CAP, NATIVE_EXPERIMENTS, Experiment, run_mainnet_funding_profile
from historical_policy import compare_claim_projection
from observations import canonical_hash, identity, source_closure
from qualification import QualificationError, require
from qualification_concurrency import mutation_jobs, ordered_mutation_map


TARGETS = {
    "policy": "historical_policy_observer",
    "pool": "historical_pool_fold_probe",
    "neutral": historical_cases.TARGET,
    "nu7": "historical_nu7_mutation_probe",
}
# Proof-only verdicts can still require a baseline component observation.
# Only these probe kinds use a dedicated compiled claim as their baseline.
PROOF_PROBES = frozenset({"source", "execution", "difficulty", "wire"})
INDEPENDENT_RULE_PROOFS = {
    operator.name: operator
    for operator in (LEGACY_VERSION_EXEC_CAP, LEGACY_VERSION_COUPLED_CAP) + COMPACT_EXPONENT_CONTROLS
    + FUNDING_PHASE_CONTROLS + WIRE_COUPLED_CONTROLS
}
CLAIM_PROFILE = "configured-regtest-nu63.json"
POOL_PROFILE = "zcash-historical-mainnet-v2.json"

COINBASE_PREFIX_DISPOSITION = {
    "id": "pool-drop-coinbase-prefix",
    "obligation": "operation:accounting:historical-checked-pool-prefix",
    "outcome": "equivalent-unreachable-after-review",
    "scope": "Remove only the initial coinbase-prefix use in prepareBlock on a supported, valid deployment.",
    "reason": (
        "Successful transactionChecks requires transactionValueOut.isSome. Its first checkedAdd requires "
        "the serialized transparent output sum to be in [0,maxMoney]; addOutputs adds those same outputs "
        "from zero, including unspendable value. Sapling.validBalance independently requires the signed range, "
        "as does Orchard.validBundle for a present bundle (absent means zero). Negation preserves those "
        "signed bounds. The initial Sprout coordinate is zero, which is in range on a valid deployment. "
        "The isolated initial check therefore cannot reject after those earlier checks. The direct "
        "M+1 helper case does not reach initial coinbase preparation, and the paired coinbase-participation "
        "case instead exercises the subsequent ordinary prefix starting from a legal nonzero coinbase."
    ),
}


@dataclass(frozen=True)
class Limits:
    build_seconds: int
    case_seconds: int
    memory_mib: int

    def __post_init__(self):
        if (type(self.build_seconds) is not int or not 1 <= self.build_seconds <= 900
                or type(self.case_seconds) is not int or not 1 <= self.case_seconds <= 120
                or type(self.memory_mib) is not int or not 1024 <= self.memory_mib <= 8192):
            raise ValueError("invalid adversarial process limits")

def settings(root: Path, tier: str) -> tuple[Limits, int, int]:
    config = json.loads((root / "profiles/execution.json").read_bytes())["adversarial"]
    require(set(config) == {"schemaVersion", "operatorSetSha256", "mandatory", "extended", "limits"}
            and config["schemaVersion"] == 1, "invalid adversarial execution inventory")
    require(config["operatorSetSha256"] == canonical_hash(sorted(required_operators())),
            "declared mandatory adversarial operator inventory changed")
    budget = config["limits"]
    require(set(budget) == {"buildSeconds", "caseSeconds", "residentMiB"}, "unknown adversarial resource limits")
    limits = Limits(budget["buildSeconds"], budget["caseSeconds"], budget["residentMiB"])
    selected = config["extended" if tier == "extended" else "mandatory"]
    seed, generated = selected["seed"], selected["generatedCasesPerFamily"]
    require(set(selected) == {"seed", "generatedCasesPerFamily"} and type(seed) is int and 0 <= seed < 2**64
            and type(generated) is int and 1 <= generated <= 256, "invalid adversarial generation budget")
    return limits, seed, generated

def _argv(root: Path, program: Path, group: str, capsule: dict | None = None) -> list[str]:
    if capsule is not None:
        return [str(program), capsule["profile"]["path"], capsule["profile"]["sha256"], capsule["input"]["path"]]
    if group == "policy":
        return [str(program), str(root / "profiles" / CLAIM_PROFILE), "--heights", "279,280"]
    if group == "nu7":
        return [str(program)]
    return [str(program), str(root / "profiles" / POOL_PROFILE)]


def _observe(root: Path, work: Path, label: str, argv: list[str], commands: list[dict], limits: Limits) -> dict:
    _, stdout, _ = run_bounded(root, work, label, argv, commands, seconds=limits.case_seconds,
                               memory_mib=limits.memory_mib)
    observed = json.loads(stdout.read_bytes())
    require(isinstance(observed, dict), f"{label}: candidate did not report observations")
    return observed


def _witness(run: dict, operator: Operator, *, baseline: bool, capsule: dict | None = None) -> tuple[object, dict]:
    if capsule is not None:
        observation = historical_cases.received(run, capsule["cases"], capsule["profile"])[operator.witness]
        case = capsule["cases"][operator.witness]
        if baseline:
            historical_cases.compare(observation, case)
        return observation["observed"], observation
    if operator.probe == "nu7":
        cases = run.get("cases")
        require(run.get("schemaVersion") == 1 and isinstance(cases, dict), "NU7 probe changed its result schema")
        observation = cases.get(operator.witness)
        require(isinstance(observation, dict), f"NU7 probe omitted {operator.witness}")
        if baseline:
            require(operator.baseline is not None and _matches_wrong(observation, operator.baseline),
                    "NU7 probe baseline did not meet its independent expectation")
        return observation, observation
    if operator.probe == "pool":
        from historical_pool_fold import EXPECTED, EXTENSIONS, SCOPE
        require(run["scope"] == SCOPE and run["cases"].keys() == EXPECTED.keys(), "pool probe changed scope or case inventory")
        if operator.witness in EXPECTED:
            value, expected = run["cases"][operator.witness], EXPECTED[operator.witness] is None
            semantic = run["semantic_inputs"][operator.witness]
        elif operator.witness in run.get("scope_control_inputs", {}):
            value, expected = run["controls"][operator.witness], True
            semantic = run["scope_control_inputs"][operator.witness]
        else:
            expected = EXTENSIONS[operator.witness]
            extension = run["extension_cases"][operator.witness]
            value, semantic = extension["accepted"], extension["input"]
        require(type(value) is bool, "pool probe did not issue a boolean verdict")
        if baseline:
            require(value is expected, "pool baseline did not meet scoped expectation")
        # Do not attribute the synthetic probe to original-byte acceptance.
        return value, {"stage": semantic["observation_stage"], "accepted": value, "semanticInput": semantic,
                       "inputSha256": canonical_hash(semantic)}
    row, = (row for row in run["observations"] if row["height"] == operator.height)
    subsidy, exact, deferred = ((625_000_000, False, 0) if operator.height == 279 else (625_000_000, True, 75_000_000))
    require(run["schemaVersion"] == 4 and (row["subsidy"], row["exactCoinbase"], row["deferred"]) ==
            (subsidy, exact, deferred), "candidate changed the fixed configured reward context")
    claim = (row["claimCases"] | row["claimProjectionCases"])[operator.witness]
    value = claim["accepted"] if operator.witness == "underclaim" else claim["coinbaseValue"]
    if baseline:
        compare_claim_projection(claim, row, "fixed configured projection", operator.witness)
    stage = claim["modelVerdict"]["stage"]
    require(stage == "claim", "candidate did not reach the configured claim checker")
    return value, {"stage": stage, "accepted": claim["accepted"], "coinbaseValue": claim["coinbaseValue"],
                   "decodedInput": claim["input"], "fees": claim["fees"]}


def _matches_wrong(observed, wrong) -> bool:
    if isinstance(wrong, dict):
        return isinstance(observed, dict) and all(key in observed and _matches_wrong(observed[key], value)
                                                  for key, value in wrong.items())
    if isinstance(wrong, list):
        return isinstance(observed, list) and len(observed) == len(wrong) and all(
            _matches_wrong(item, expected) for item, expected in zip(observed, wrong, strict=True))
    return type(observed) is type(wrong) and observed == wrong


def proof_failure(operator: Operator, transcript: str, status: int, timed_out: bool) -> dict:
    """Classify a completed build against the authored claim, never its reported verdict."""
    rejection = operator.proof_rejection
    diagnostics = [line for line in transcript.splitlines()
                   if line.startswith("error: ") and line != "error: build failed"]
    if (type(status) is not int or status != 1 or timed_out is not False or len(diagnostics) != 1
            or not re.match(r"error: " + re.escape(rejection.location) + r"[0-9]+: "
                            + re.escape(rejection.diagnostic), diagnostics[0])
            or not all(fragment in transcript for fragment in rejection.evidence)):
        raise InvalidMutation(f"unchanged proof did not fail at its semantic claim: {rejection.claim}")
    countermodel = (operator.name in GENESIS_OMISSIONS or operator.name in NU7_ACCOUNTING_OMISSIONS
                    or operator.name in DIFFICULTY_OMISSIONS)
    return {"outcome": "unchanged-claim-rejected" if countermodel else "proof-kill",
            "claim": rejection.claim, "unchangedProofTarget": operator.proof,
            "diagnostic": diagnostics[0], "diagnosticEvidence": list(rejection.evidence)}


def experiment(root: Path, work: Path, operator: Operator, baseline: dict, fixed: list[dict], limits: Limits,
               capsule: dict | None = None, difficulty_independence_controls: dict | None = None) -> dict:
    directory = work / operator.name
    directory.mkdir()
    commands: list[dict] = []
    row = {"id": operator.name, "domain": operator.domain, "class": operator.experiment,
           "observationLevel": "formal-claim" if operator.proof_only else "component", "case": operator.witness,
           "fileAndDeclaration": [[edit.path, edit.declaration] for edit in operator.edits], "commands": commands}
    started = time.monotonic()
    genesis = operator.name in GENESIS_OMISSIONS
    nu7_accounting = operator.name in NU7_ACCOUNTING_OMISSIONS
    difficulty = operator.name in DIFFICULTY_OMISSIONS
    try:
        if operator.probe in PROOF_PROBES:
            require(operator.proof_only and operator.source_obligation and operator.proof,
                    "proof-only mutation lacks an independent proof or obligation")
            scope = "difficulty" if difficulty else "source-only" if operator.probe == "source" else "execution-only"
            if operator.probe == "wire":
                scope = "coupled-wire-source-execution"
            baseline_value, baseline_detail = None, {
                "scope": scope,
                "checkedProof": baseline,
                "obligation": operator.source_obligation,
            }
        else:
            baseline_value, baseline_detail = _witness(baseline, operator, baseline=True, capsule=capsule)
        obligation = baseline_detail.get("obligation") or operator.obligation
        if obligation is None:
            if operator.probe == "policy":
                obligation = ("operation:accounting:nu6-exact-claim" if operator.witness == "underclaim" and operator.height == 280
                              else "operation:accounting:nu6-checked-amount-stages")
            elif operator.domain == "funding":
                obligation = "operation:accounting:nu6-direct-funding"
            elif operator.witness.startswith("installed-"):
                obligation = "operation:accounting:historical-checked-pool-install"
            else:
                obligation = "operation:accounting:historical-checked-pool-prefix"
        row.update(baseline=baseline_detail, expectedWrong=operator.wrong, obligation=obligation)
        require(unchanged(fixed), "frozen experiment inputs changed before mutation")
        if genesis:
            row["genesis"] = {"baseline": compile_witnesses(
                root / "lean", directory, operator, commands, mutated=False,
                seconds=limits.build_seconds, memory_mib=limits.memory_mib)}
        elif nu7_accounting:
            row["accountingCountermodel"] = {"baseline": compile_nu7_accounting_witnesses(
                root / "lean", directory, operator, commands, mutated=False,
                seconds=limits.build_seconds, memory_mib=limits.memory_mib)}
        elif difficulty:
            comparison = {"baseline": compile_difficulty_witnesses(
                root / "lean", directory, operator, commands, mutated=False,
                seconds=limits.build_seconds, memory_mib=limits.memory_mib)}
            if difficulty_independence_controls is not None:
                comparison["independenceControls"] = difficulty_independence_controls
            row["difficultyCountermodel"] = comparison
        with isolated_lean(root, directory, operator.edits, row) as candidate:
            if not operator.proof_only:
                target = TARGETS[operator.probe]
                _, _, status = build_lean(candidate, directory, target, commands, seconds=limits.build_seconds,
                                          memory_mib=limits.memory_mib, check=False)
                if status != 0:
                    raise InvalidMutation(f"changed executable did not build (exit {status})")
            if operator.proof is not None:
                transcript, _, status = build_lean(candidate, directory, operator.proof, commands,
                                                    seconds=limits.build_seconds, memory_mib=limits.memory_mib, check=False)
                if operator.proof_rejection is not None:
                    row["formal"] = proof_failure(operator, transcript, status, commands[-1]["timedOut"])
                    if operator.name in INDEPENDENT_RULE_PROOFS:
                        row["formal"]["witness"] = identity(
                            root / "lean" / Path(*operator.proof.split(".")).with_suffix(".lean"))
                elif status != 0:
                    raise InvalidMutation(f"coupled connecting claims did not build: {operator.proof}")
                else:
                    row["checkedChangedClaims"] = operator.proof
            if genesis:
                _, _, status = build_lean(candidate, directory, GENESIS_KERNEL, commands,
                                          seconds=limits.build_seconds, memory_mib=limits.memory_mib, check=False)
                if status != 0:
                    raise InvalidMutation(f"genesis countermodel fixture and auditor did not build (exit {status})")
                row["genesis"]["mutant"] = compile_witnesses(
                    candidate, directory, operator, commands, mutated=True,
                    seconds=limits.build_seconds, memory_mib=limits.memory_mib)
            elif nu7_accounting:
                _, _, status = build_lean(candidate, directory, NU7_ACCOUNTING_KERNEL, commands,
                                          seconds=limits.build_seconds, memory_mib=limits.memory_mib, check=False)
                if status != 0:
                    raise InvalidMutation(f"NU7 accounting countermodel fixture and auditor did not build (exit {status})")
                row["accountingCountermodel"]["mutant"] = compile_nu7_accounting_witnesses(
                    candidate, directory, operator, commands, mutated=True,
                    seconds=limits.build_seconds, memory_mib=limits.memory_mib)
            elif difficulty:
                _, _, status = build_lean(candidate, directory, DIFFICULTY_KERNEL, commands,
                                          seconds=limits.build_seconds, memory_mib=limits.memory_mib, check=False)
                if status != 0:
                    raise InvalidMutation(f"difficulty countermodel fixture and auditor did not build (exit {status})")
                row["difficultyCountermodel"]["mutant"] = compile_difficulty_witnesses(
                    candidate, directory, operator, commands, mutated=True,
                    seconds=limits.build_seconds, memory_mib=limits.memory_mib)
            if not operator.proof_only:
                binary = directory / target
                shutil.copy2(candidate / ".lake/build/bin" / target, binary)
        if operator.proof_only:
            require(row.get("formal") is not None or (difficulty and row.get("checkedChangedClaims") is not None),
                    "proof-only operator did not establish its protection")
            if genesis:
                require_genesis_comparison(row)
            elif nu7_accounting:
                require_nu7_accounting_comparison(row)
            elif difficulty:
                require_difficulty_comparison(row)
            row["outcome"] = "proof-kill"
        else:
            row["mutantExecutable"] = identity(binary, executable=True)
            mutant = _observe(root, directory, "mutant", _argv(root, binary, operator.probe, capsule), commands, limits)
            require(unchanged([row["mutantExecutable"]]), "mutant executable changed while executing")
            changed, detail = _witness(mutant, operator, baseline=False, capsule=capsule)
            row["observed"] = detail
            if "decodedInput" in baseline_detail:
                require(detail["decodedInput"] == baseline_detail["decodedInput"] and detail["fees"] == baseline_detail["fees"],
                        "candidate changed the decoded input instead of the target rule")
            if "semanticInput" in baseline_detail:
                require(detail["inputSha256"] == baseline_detail["inputSha256"],
                        "candidate changed the paired witness input")
            if changed == baseline_value and detail == baseline_detail:
                row["outcome"] = "survived"
            elif _matches_wrong(changed, operator.wrong):
                row["outcome"] = "behavioral-kill"
            else:
                row.update(outcome="unreached-target", diagnostic="candidate differed outside the declared semantic change")
        require(unchanged(fixed), "frozen experiment inputs changed after mutation")
    except (ValueError, KeyError, OSError) as error:
        row.update(outcome=classify_error(error), diagnostic=str(error))
    row["elapsedSeconds"] = round(time.monotonic() - started, 3)
    print(f"{row['id']}: {row['outcome']}" + (f" — {row['diagnostic']}" if row.get("diagnostic") else ""), flush=True)
    return row

def _shrink(root: Path, work: Path, binary: Path, profile: dict, original: dict, first: dict, limits: Limits) -> dict:
    """Reduce one generated discrepancy without changing its expected or observed stage."""
    from monetary_cases import shrink_generated

    def disposition(value: dict) -> tuple:
        return tuple(value.get(field) for field in ("stage", "outcome", "reason"))

    def same_fault(observation: dict, case: dict) -> bool:
        return (disposition(case["expected"]) == disposition(original["expected"])
                and disposition(observation["observed"]) == disposition(first["observed"])
                and canonical_hash(observation["observed"]) != canonical_hash(case["expected"]))

    current, selected = original, first
    attempts = []
    commands: list[dict] = []
    while len(attempts) < 8:
        improved = False
        for smaller in shrink_generated(current):
            if len(attempts) == 8:
                break
            label = f"shrink-{len(attempts)}"
            cases = {smaller["id"]: smaller}
            wire = historical_cases.seal_cases(work / f"{label}.json", cases)
            trial = {"case": smaller, "input": wire}
            attempts.append(trial)
            try:
                response = _observe(root, work, label,
                                    _argv(root, binary, "neutral", {"profile": profile, "input": wire}), commands, limits)
                actual = historical_cases.received(response, cases, profile)[smaller["id"]]
                trial["observed"] = actual
                if same_fault(actual, smaller):
                    current, selected = smaller, actual
                    improved = True
                    break
            except (ValueError, KeyError, OSError) as error:
                trial.update(outcome=classify_error(error), diagnostic=str(error))
        if not improved:
            break
    return {"original": original, "observed": first, "smallest": current, "reducedObserved": selected,
            "trials": attempts, "commands": commands}



def frozen_sources(root: Path, *, include_cases: bool, reference: Path | None = None,
                   nullifier_reference: Path | None = None) -> list[Path]:
    """Ordered fixed source prerequisites, including repeated proof targets."""
    frozen = [root / "profiles" / file for file in (CLAIM_PROFILE, POOL_PROFILE)]
    frozen.extend(root / "tools" / file for file in (
        "historical_adversarial.py", "historical_mutants.py", "historical_policy.py", "historical_pool_fold.py",
        "qualification_concurrency.py",
        "historical_genesis_mutants.py", "historical_nu7_accounting_mutants.py", "historical_difficulty_mutants.py",
        "historical_ironwood_monetary_mutants.py", "historical_ironwood_nullifier_mutants.py",
    ))
    frozen.extend(root / "lean" / "Tests" / file for file in (
        "HistoricalNu7MutationDriver.lean", "HistoricalNu7AccountingMutationFixtures.lean",
        "HistoricalLegacyDifficulty.lean", "HistoricalLegacyVersion.lean", "HistoricalCompactTarget.lean",
        "HistoricalFundingPhase.lean", "HistoricalFundingPhaseFixtures.lean",
        "HistoricalNu7AccountingMutationControls.lean", "HistoricalNu7AccountingWitnessAudit.lean",
        "HistoricalDifficultyMutationFixtures.lean", "HistoricalDifficultyMutationControls.lean",
        "HistoricalDifficultyMutationWitnessAudit.lean", "HistoricalDifficultyWitnessAuditControls.lean",
        "HistoricalDifficultyMutationWitnesses.lean", "HistoricalDifficultyMedianMutationControls.lean",
        "HistoricalDifficultyMeanCarryMutationControls.lean",
    ))
    frozen.extend(root / "lean" / Path(*operator.proof.split(".")).with_suffix(".lean")
                  for operator in INDEPENDENT_RULE_PROOFS.values())
    if reference is not None:
        frozen.append(reference)
    if nullifier_reference is not None:
        frozen.extend((nullifier_reference, Path(nullifier_comparison.__file__)))
    if include_cases:
        frozen.extend(root / "tools" / name for name in ("historical_cases.py", "monetary_cases.py",
                                                         "transition_cases.py", "nullifier_cases.py", "legacy_v1_cases.py"))
        frozen.append(root / "lean/Tests/WireV1Cases.lean")
    return frozen


def run_mutations(root: Path, work: Path, selected: tuple[Operator, ...], limits: Limits,
                  *, source: str, reference: Path | None = None, cases: dict | None = None,
                  nullifier_reference: Path | None = None, fast_checks: bool = False
                  ) -> tuple[list[dict], list[dict], list[dict], dict, dict | None]:
    require(selected or cases, "no cases or semantic mutations selected")
    jobs = mutation_jobs()
    work.mkdir()
    commands: list[dict] = []
    programs, baselines, snapshot = {}, {}, {}
    frozen = frozen_sources(root, include_cases=cases is not None, reference=reference,
                            nullifier_reference=nullifier_reference)
    case_rows, model_only, capsules = {}, {}, {}
    groups = {op.probe for op in selected if op.probe not in PROOF_PROBES}
    if cases is not None:
        historical_cases.validate_obligations(root, cases)
        groups.add("neutral")
        active = {name: case for name, case in cases.items() if case["level"] == "component"}
        model_only = {name: case for name, case in cases.items() if case["level"] == "model-only"}
        require(active, "selection has no executed component cases")
        profile = identity(root / "profiles" / CLAIM_PROFILE)
        inputs = work / "inputs"
        inputs.mkdir()
        catalogue = inputs / "expectations.json"
        catalogue.write_text(json.dumps(cases, indent=2, sort_keys=True) + "\n")
        frozen.append(catalogue)
        capsules["neutral"] = {"profile": profile, "cases": active, "input": historical_cases.seal_cases(inputs / "all.json", active)}
        for witness in sorted({op.witness for op in selected if op.probe == "neutral"}):
            require(witness in active, f"missing executable mandatory case for operator: {witness}")
            case = {witness: active[witness]}
            capsules[witness] = {"profile": profile, "cases": case,
                                 "input": historical_cases.seal_cases(inputs / (witness + ".json"), case)}
        frozen.extend(Path(item["input"]["path"]) for item in capsules.values())
    fixed = frozen_paths(frozen)
    difficulty_selected = DIFFICULTY_OMISSIONS.keys() & {op.name for op in selected}
    proof_targets = {op.proof for op in selected if op.proof_rejection is not None}
    if GENESIS_OMISSIONS.keys() & {op.name for op in selected}:
        proof_targets.add(GENESIS_KERNEL)
    if NU7_ACCOUNTING_OMISSIONS.keys() & {op.name for op in selected}:
        proof_targets.add(NU7_ACCOUNTING_KERNEL)
    if difficulty_selected:
        proof_targets.update((DIFFICULTY_KERNEL, DIFFICULTY_PROOFS))
        proof_targets.update(op.proof for op in selected if op.name in DIFFICULTY_OMISSIONS and op.proof is not None)
    if fast_checks:
        proof_targets.add("Zcash.Validation.Historical.CompletionProofs")
        for test in ("observation_controls.py", "adversarial_controls.py"):
            run_bounded(root, work, test, [sys.executable, "-B", str(root / "tests" / test)], commands,
                        seconds=limits.case_seconds, memory_mib=limits.memory_mib)
    checked_proofs = {}
    for proof in sorted(proof_targets):
        _, stdout, _ = build_lean(root / "lean", work, proof, commands, seconds=limits.build_seconds,
                                 memory_mib=limits.memory_mib)
        checked_proofs[proof] = identity(stdout)
        fixed.append(checked_proofs[proof])
    difficulty_independence_controls = None
    if difficulty_selected:
        authored = root / "lean" / INDEPENDENCE_CONTROL_SOURCE
        retained = work / authored.name
        shutil.copyfile(authored, retained)
        script = identity(retained)
        run_bounded(
            root / "lean", work, "difficulty-witness-independence-controls",
            [os.environ.get("ZPOON_LAKE", "lake"), "env", "lean", script["path"]], commands,
            seconds=limits.build_seconds, memory_mib=limits.memory_mib,
        )
        difficulty_independence_controls = {
            "script": script,
            "compilation": commands[-1],
        }
        fixed.extend((script, commands[-1]["stdout"], commands[-1]["stderr"]))
    require(not difficulty_selected or difficulty_independence_controls is not None,
            "difficulty selection did not compile the witness independence controls")
    for group in sorted(groups):
        target = TARGETS[group]
        build_lean(root / "lean", work, target, commands, seconds=limits.build_seconds, memory_mib=limits.memory_mib)
        binary = work / ("baseline-" + target)
        shutil.copy2(root / "lean/.lake/build/bin" / target, binary)
        binary_id = identity(binary, executable=True)
        programs[group] = binary
        baselines[group] = _observe(root, work, "baseline-" + group,
                                    _argv(root, binary, group, capsules.get(group)), commands, limits)
        require(unchanged([binary_id]), "baseline probe changed while executing")
        fixed.extend((binary_id, commands[-1]["stdout"]))
        snapshot[group] = canonical_hash(baselines[group])
        if group == "neutral":
            case_rows = historical_cases.received(baselines[group], active, profile)
            for name, row in case_rows.items():
                try:
                    historical_cases.compare(row, active[name])
                except QualificationError:
                    discrepancy = _shrink(root, work, binary, profile, active[name], row, limits)
                    (work / "case-mismatch.json").write_text(json.dumps(discrepancy, indent=2, sort_keys=True) + "\n")
                    raise
    # A one-case run uses precisely the same bytes as its mutant. The broader
    # baseline is checked separately and never substitutes for this binding.
    witnesses = {}
    if capsules:
        for name, capsule in capsules.items():
            if name != "neutral":
                witnesses[name] = _observe(root, work, "baseline-case-" + name,
                                            _argv(root, programs["neutral"], "neutral", capsule), commands, limits)
                fixed.append(commands[-1]["stdout"])
    if "pool" in baselines and reference is not None:
        from historical_pool_fold import compare
        source_results = _observe(root, work, "reference-pool", [str(reference)], commands, limits)
        compare(baselines["pool"], source_results)
        fixed.append(commands[-1]["stdout"])
    comparison = None
    if nullifier_reference is not None:
        comparison_source = nullifier_comparison.source_identity(root)
        input_file, inputs = nullifier_comparison.seal_inputs(work / "inputs" / "zebra-nullifiers.json", case_rows)
        source_results = _observe(root, work, "reference-nullifiers",
                                  [str(nullifier_reference), "--observe-spend-conflicts", input_file["path"]],
                                  commands, limits)
        stdout = commands[-1]["stdout"]
        comparison = {
            "scope": nullifier_comparison.SCOPE, "source": comparison_source, "input": input_file,
            "profile": profile, "candidateExecutable": identity(programs["neutral"], executable=True),
            "referenceExecutable": identity(nullifier_reference, executable=True), "stdout": stdout,
            "cases": nullifier_comparison.compare(inputs, case_rows, source_results, active),
        }
        fixed.extend((input_file, stdout, comparison_source["pin"], *comparison_source["files"]))
    require(unchanged(fixed), "reference, input, or baseline identity changed during setup")
    first_difficulty = next((operator.name for operator in selected if operator.name in DIFFICULTY_OMISSIONS), None)
    results = ordered_mutation_map(
        experiment, repeat(root), repeat(work), selected,
        (checked_proofs[operator.proof] if operator.probe in PROOF_PROBES else
         witnesses[operator.witness] if operator.probe == "neutral" else baselines[operator.probe]
         for operator in selected),
        repeat(fixed), repeat(limits),
        (capsules.get(operator.witness) if operator.probe == "neutral" else None for operator in selected),
        (difficulty_independence_controls if operator.name == first_difficulty else None for operator in selected),
        jobs=jobs,
    )
    for group, binary in programs.items():
        after = _observe(root, work, "post-campaign-" + group, _argv(root, binary, group, capsules.get(group)),
                         commands, limits)
        require(canonical_hash(after) == snapshot[group], "original baseline changed after experiments")
    require(unchanged(fixed) and source_closure(root) == source, "campaign changed frozen inputs or baseline sources")
    return results, commands, fixed, {"executed": list(case_rows.values()), "modelOnly": list(model_only.values())}, comparison


def operators() -> tuple[Operator, ...]:
    selected = (SIGNED + CLAIMS + POOL + MONEY + FUNDING + NU61 + NU62 + CONTEXT + NATIVE + NULLIFIERS + NU7
                + (SOURCE_DOMAIN,) + tuple(INDEPENDENT_RULE_PROOFS.values()) + (NU63_COINBASE_COUPLED,)
                + GENESIS_OPERATORS + NU7_ACCOUNTING_OPERATORS + DIFFICULTY_OPERATORS
                + IRONWOOD_MONETARY + IRONWOOD_NULLIFIERS)
    require(len({op.name for op in selected}) == len(selected), "duplicate semantic operator")
    return selected

def required_operators() -> dict[str, str]:
    expected = {op.name: op.required_outcome for op in operators()}
    for name in (*(experiment.id for experiment in NATIVE_EXPERIMENTS), MAINNET_FUNDING_CAP):
        require(name not in expected, "duplicate native and Lean semantic operator ID")
        expected[name] = "behavioral-kill"
    return expected


def _native_stage(observation: Path, profile: str, *, digest: str, source: str) -> tuple[dict, dict]:
    from observations import fresh_pass
    from zpoon import toolchain_identities

    sealed = identity(observation)
    report = json.loads(observation.read_bytes())
    require(isinstance(report, dict), "native authorization requires a structured stage observation")
    rows = report.get("observations", [report])
    require(isinstance(rows, list) and all(isinstance(row, dict) for row in rows),
            "native authorization requires structured stage observations")
    selected = [row for row in rows if row.get("scenario") == profile]
    require(len(selected) == 1, f"expected exactly one {profile} stage observation")
    stage = selected[0]
    require(stage.get("workload") == "bounded-verification"
            and fresh_pass(stage, contract=digest, source=source, toolchains=toolchain_identities(native=True)),
            f"native qualification requires fresh {profile} evidence for this exact source and contract")
    return stage, sealed


def _genuine_native(root: Path, work: Path, observation: Path, *, experiment: Experiment,
                    digest: str, source: str) -> dict:
    from historical_native_mutation import run

    stage, sealed = _native_stage(observation, experiment.profile, digest=digest, source=source)
    argv = stage["command"]

    def request(flag: str) -> Path:
        require(argv.count(flag) == 1 and argv[-1] != flag, f"selected replay lacks exactly one {flag}")
        return Path(argv[argv.index(flag) + 1]).resolve(strict=True)

    runtime = request("--output")
    require(Path(stage["receipt"]["path"]).parent == runtime, "historical replay runtime differs from its receipt")
    row = run(root, work, stage, experiment=experiment, profile=request("--profile"), corpus=request("--corpus"),
              reference=request("--canopy-adapter"), wire=runtime / "logs/primary-modern-primitives.stdin.raw",
              frames=runtime / "frames/primary-modern-primitives.jsonl", events=runtime / "events.jsonl")
    require(row["id"] == experiment.id and row["class"] == "native-boundary", "unexpected native mutation receipt")
    require(unchanged([sealed]), "stage evidence changed during native mutation")
    row["stageObservation"] = sealed
    return row


def _require_difficulty_independence_controls(record: dict | None) -> None:
    require(isinstance(record, dict) and set(record) == {"script", "compilation"},
            "missing compiled difficulty witness independence controls")
    script, compilation = record["script"], record["compilation"]
    require(isinstance(script, dict) and isinstance(compilation, dict)
            and Path(script.get("path", "")).name == Path(INDEPENDENCE_CONTROL_SOURCE).name
            and compilation.get("label") == "difficulty-witness-independence-controls"
            and compilation.get("exitCode") == 0 and compilation.get("timedOut") is False
            and compilation.get("command", [])[-3:] == ["env", "lean", script["path"]]
            and all(isinstance(compilation.get(field), dict) for field in ("stdout", "stderr"))
            and unchanged([script, compilation["stdout"], compilation["stderr"]]),
            "invalid compiled difficulty witness independence controls")
    rejections = [
        json.loads(line.removeprefix(REJECTION_PREFIX))
        for line in Path(compilation["stdout"]["path"]).read_text(encoding="utf-8").splitlines()
        if line.startswith(REJECTION_PREFIX)
    ]
    require(rejections == list(INDEPENDENCE_REJECTIONS),
            "unexpected compiled difficulty witness rejection diagnostics")


def _expect_results(rows: list[dict], required: dict[str, str]) -> None:
    actual = [row["id"] for row in rows]
    require(actual == list(required),
            f"semantic experiment inventory differs from its selection; missing={sorted(required.keys() - set(actual))}")
    failed = {row["id"]: row["outcome"] for row in rows if row["outcome"] != required[row["id"]]}
    require(not failed, f"semantic operators not distinguished: {failed}")
    for row in rows:
        operator = INDEPENDENT_RULE_PROOFS.get(row["id"])
        if operator is None:
            continue
        formal = row.get("formal", {})
        compilation = row.get("commands", [])
        require(formal.get("claim") == operator.proof_rejection.claim
                and formal.get("unchangedProofTarget") == operator.proof
                and "witness" in formal and unchanged([formal["witness"]])
                and len(compilation) == 1 and compilation[0].get("exitCode") == 1
                and compilation[0].get("timedOut") is False
                and unchanged([compilation[0][stream] for stream in ("stdout", "stderr")])
                and operator.proof_rejection.location in formal.get("diagnostic", "")
                and operator.proof_rejection.diagnostic in formal["diagnostic"],
                f"{row['id']}: missing exact proof rejection evidence")
    difficulties = [row for row in rows if row["id"] in DIFFICULTY_OMISSIONS]
    for index, row in enumerate(difficulties):
        controls = row.get("difficultyCountermodel", {}).get("independenceControls")
        if index == 0:
            _require_difficulty_independence_controls(controls)
        else:
            require(controls is None, "difficulty witness independence controls must occur exactly once")
    for row in rows:
        if row["id"] in GENESIS_OMISSIONS:
            require_genesis_comparison(row)
        elif row["id"] in NU7_ACCOUNTING_OMISSIONS:
            require_nu7_accounting_comparison(row)
        elif row["id"] in DIFFICULTY_OMISSIONS:
            require_difficulty_comparison(row)


def _reject_genesis_countermodel_omissions(rows: list[dict]) -> list[dict]:
    controls = []
    for row in rows:
        if row["id"] not in GENESIS_OMISSIONS:
            continue
        comparison = row["genesis"]
        mutant = comparison["mutant"]
        for field in ("compilation", "target"):
            altered = {key: value for key, value in mutant.items() if key != field}
            trial = {**row, "genesis": {**comparison, "mutant": altered}}
            try:
                _expect_results([trial], {row["id"]: "proof-kill"})
            except QualificationError as error:
                require(str(error) == f"{row['id']}: missing compiled mutant genesis witness",
                        f"genesis countermodel omission failed at an unrelated gate: {error}")
                controls.append({"id": f"omit-{row['id']}-countermodel-{field}", "class": "evidence-consumer",
                                 "outcome": "behavioral-kill", "observationLevel": "countermodel-consumer",
                                 "input": mutant["compilation"]["stdout"], "diagnostic": str(error)})
            else:
                raise QualificationError(f"{row['id']}: credited a proof kill without countermodel {field}")
    return controls


def _reject_nu7_accounting_countermodel_omissions(rows: list[dict]) -> list[dict]:
    controls = []
    for row in rows:
        if row["id"] not in NU7_ACCOUNTING_OMISSIONS:
            continue
        comparison = row["accountingCountermodel"]
        mutant = comparison["mutant"]
        for field in ("compilation", "target"):
            altered = {key: value for key, value in mutant.items() if key != field}
            trial = {**row, "accountingCountermodel": {**comparison, "mutant": altered}}
            try:
                _expect_results([trial], {row["id"]: "proof-kill"})
            except QualificationError as error:
                require(str(error) == f"{row['id']}: missing compiled mutant NU7 accounting witness",
                        f"NU7 accounting countermodel omission failed at an unrelated gate: {error}")
                controls.append({
                    "id": f"omit-{row['id']}-countermodel-{field}",
                    "class": "evidence-consumer",
                    "outcome": "behavioral-kill",
                    "observationLevel": "countermodel-consumer",
                    "input": mutant["compilation"]["stdout"],
                    "diagnostic": str(error),
                })
            else:
                raise QualificationError(f"{row['id']}: credited a proof kill without NU7 accounting countermodel {field}")
    return controls

def _reject_difficulty_countermodel_omissions(rows: list[dict]) -> list[dict]:
    controls = []
    for row in rows:
        if row["id"] not in DIFFICULTY_OMISSIONS:
            continue
        comparison = row["difficultyCountermodel"]
        for role in ("baseline", "mutant"):
            witness = comparison[role]
            for field in ("source", "execution", "compilation"):
                altered = {key: value for key, value in witness.items() if key != field}
                trial = {**row, "difficultyCountermodel": {**comparison, role: altered}}
                try:
                    require_difficulty_comparison(trial)
                except QualificationError as error:
                    expected = f"{row['id']}: missing compiled {role} difficulty {field}"
                    require(str(error) == expected,
                            f"difficulty countermodel omission failed at an unrelated gate: {error}")
                    controls.append({
                        "id": f"omit-{row['id']}-{role}-difficulty-{field}",
                        "class": "evidence-consumer",
                        "outcome": "behavioral-kill",
                        "observationLevel": "countermodel-consumer",
                        "input": witness["compilation"]["stdout"],
                        "diagnostic": str(error),
                    })
                else:
                    raise QualificationError(f"{row['id']}: credited a proof kill without {role} difficulty {field}")
            for field in ("source", "execution"):
                altered_witness = {key: value for key, value in witness[field].items() if key != "outputBits"}
                altered = {**witness, field: altered_witness}
                trial = {**row, "difficultyCountermodel": {**comparison, role: altered}}
                try:
                    require_difficulty_comparison(trial)
                except QualificationError as error:
                    expected = f"{row['id']}: missing {role} difficulty {field} result"
                    require(str(error) == expected,
                            f"difficulty result omission failed at an unrelated gate: {error}")
                    controls.append({
                        "id": f"omit-{row['id']}-{role}-difficulty-{field}-result",
                        "class": "evidence-consumer",
                        "outcome": "behavioral-kill",
                        "observationLevel": "countermodel-consumer",
                        "input": witness["compilation"]["stdout"],
                        "diagnostic": str(error),
                    })
                else:
                    raise QualificationError(f"{row['id']}: credited a proof kill without {role} {field} result")
    difficulty_rows = [row for row in rows if row["id"] in DIFFICULTY_OMISSIONS]
    if difficulty_rows:
        first = difficulty_rows[0]
        comparison = first["difficultyCountermodel"]
        controls_receipt = comparison["independenceControls"]
        altered = {key: value for key, value in comparison.items() if key != "independenceControls"}
        trial = {**first, "difficultyCountermodel": altered}
        trial_rows = [trial if row["id"] == first["id"] else row for row in rows]
        try:
            _expect_results(trial_rows, {row["id"]: row["outcome"] for row in rows})
        except QualificationError as error:
            expected = "missing compiled difficulty witness independence controls"
            require(str(error) == expected,
                    f"difficulty witness independence omission failed at an unrelated gate: {error}")
            controls.append({
                "id": f"omit-{first['id']}-difficulty-witness-independence-controls",
                "class": "evidence-consumer",
                "outcome": "behavioral-kill",
                "observationLevel": "countermodel-consumer",
                "input": controls_receipt["compilation"]["stdout"],
                "diagnostic": str(error),
            })
        else:
            raise QualificationError(
                f"{first['id']}: credited a proof kill without difficulty witness independence controls")
    return controls



def command(root: Path, work: Path, *, digest: str, domain: str | None = None, mutant: str | None = None,
            case_id: str | None = None, tier: str = "fast", reference: Path | None = None,
            evidence: list[dict] | None = None, nu6_observation: Path | None = None,
            nu62_observation: Path | None = None, nu63_observation: Path | None = None,
            nu7_observation: Path | None = None, nullifier_reference: Path | None = None) -> dict:
    source = source_closure(root)
    started = time.monotonic()
    work.mkdir()
    partial = any((domain, mutant, case_id))
    args = ["python3", "-B", "tools/zpoon.py", "--expected-contract-digest", digest, "adversarial", "--tier", tier]
    for flag, value in (("--domain", domain), ("--case", case_id), ("--mutant", mutant), ("--reference", reference),
                        ("--nu6-observation", nu6_observation), ("--nu62-observation", nu62_observation),
                        ("--nu63-observation", nu63_observation), ("--nu7-observation", nu7_observation),
                        ("--nullifier-reference", nullifier_reference)):
        if value is not None:
            args.extend((flag, str(value)))
    report = {
        "schemaVersion": 2, "status": "failed", "sourceSha256": source, "contractSha256": digest, "tier": tier,
        "selection": "partial" if partial else "complete", "reproduce": shlex.join(args),
        "nativeScope": [], "selectedOperators": [], "plannedCases": [], "setup": [], "frozen": [], "experiments": [],
        "evidenceControls": evidence or [], "cases": {"executed": [], "modelOnly": []},
        "auditedDispositions": [] if partial else [COINBASE_PREFIX_DISPOSITION],
    }
    try:
        require(not (case_id and mutant), "select either a case or a mutant")
        native_runs = []
        selected_profile = mutant == MAINNET_FUNDING_CAP or (not partial and tier == "mandatory")
        if selected_profile:
            require(nu63_observation is not None and domain in (None, "funding"),
                    f"{MAINNET_FUNDING_CAP} needs --nu63-observation from the current NU6.3 integration")
        inputs = {
            "configured-regtest-nu6": (nu6_observation, "--nu6-observation"),
            "configured-regtest-nu62": (nu62_observation, "--nu62-observation"),
            "configured-regtest-nu63": (nu63_observation, "--nu63-observation"),
            "configured-regtest-nu7": (nu7_observation, "--nu7-observation"),
        }
        for experiment in NATIVE_EXPERIMENTS:
            if mutant == experiment.id or (not partial and tier == "mandatory"):
                observation, flag = inputs[experiment.profile]
                native_domain = "transaction" if experiment.profile == "configured-regtest-nu7" else "upgrade"
                require(observation is not None and domain in (None, native_domain),
                        f"{experiment.id} needs {flag} from the current {experiment.profile} integration")
                native_runs.append((experiment, observation))
        used = {experiment.profile for experiment, _ in native_runs}
        if selected_profile:
            used.add("configured-regtest-nu63")
        for profile, (observation, flag) in inputs.items():
            require(observation is None or profile in used, f"{flag} requires its native experiment or full mandatory tier")
        limits, seed, generated = settings(root, tier)
        if tier == "fast" or mutant or case_id:
            generated = 0
        report.update(seed=seed, generatedCasesPerFamily=generated)
        requirement = historical_cases.campaign_requirements(root, digest=digest) if not partial else None
        selected = ()
        if mutant and not (native_runs or selected_profile):
            selected = tuple(op for op in operators() if op.name == mutant and (domain is None or op.domain == domain))
            require(selected, "no historical operators matched the requested domain or mutant")
        elif tier == "mandatory" and not (mutant or case_id):
            selected = tuple(op for op in operators() if domain is None or op.domain == domain)
        elif tier == "fast" and not partial:
            available = {op.name: op for op in operators()}
            missing = set(requirement["fast_operators"]) - available.keys()
            require(not missing, f"selected fast semantic operators are missing: {sorted(missing)}")
            selected = tuple(available[name] for name in requirement["fast_operators"])
        required = {op.name: op.required_outcome for op in selected}
        require(PRE_NU5_NAMESPACE_MUTANT not in required or nullifier_reference is not None,
                f"{PRE_NU5_NAMESPACE_MUTANT} requires --nullifier-reference from the pinned Zebra build")
        for experiment, _ in native_runs:
            required[experiment.id] = "behavioral-kill"
        if selected_profile:
            required[MAINNET_FUNDING_CAP] = "behavioral-kill"
        report["selectedOperators"] = list(required)
        cases = None
        if not mutant:
            cases = historical_cases.select_cases(seed=seed, generated=generated, domain=domain, case_id=case_id)
        elif selected and selected[0].probe == "neutral":
            cases = historical_cases.select_cases(seed=seed, generated=0, case_id=selected[0].witness)
        if nullifier_reference is not None:
            require(any(name in nullifier_comparison.COMPARISON_CASES for name in (cases or ())),
                    "--nullifier-reference requires a selected V4 nullifier comparison witness")
        planned = historical_cases.planned_inventory(cases) if cases is not None else []
        report["plannedCases"] = planned
        if requirement is not None:
            historical_cases.require_inventory(requirement, planned, seed=seed, generated=generated)
        if cases is not None or selected:
            results, commands, frozen, observed, comparison = run_mutations(
                root, work / "experiments", selected, limits, source=source, reference=reference, cases=cases,
                nullifier_reference=nullifier_reference, fast_checks=tier == "fast" and not partial,
            )
            report.update(experiments=results, setup=commands, frozen=frozen, cases=observed)
            if reference is not None and any(op.probe == "pool" for op in selected):
                report["nativeScope"].append("paired-Zebra-pool-components")
            if comparison is not None:
                report["nullifierComparison"] = comparison
                report["nativeScope"].append(nullifier_comparison.SCOPE)
            if requirement is not None:
                historical_cases.require_completed(requirement, planned, observed, seed=seed, generated=generated)
                from historical_evidence_controls import reject_case_inventory_changes

                report["evidenceControls"] = [*report["evidenceControls"], *reject_case_inventory_changes(
                    requirement, planned, observed, seed=seed, generated=generated,
                    evidence=work / "experiments/baseline-neutral.stdout.log")]
        for experiment, observation in native_runs:
            row = _genuine_native(root, work / experiment.id, observation, experiment=experiment,
                                  digest=digest, source=source)
            report["experiments"].append(row)
            if row["outcome"] == "behavioral-kill":
                report["nativeScope"].append(experiment.scope)
        if selected_profile:
            stage, sealed = _native_stage(nu63_observation, "configured-regtest-nu63", digest=digest, source=source)
            row = run_mainnet_funding_profile(root, work / MAINNET_FUNDING_CAP, stage)
            require(unchanged([sealed]), "stage evidence changed during the profile-validation mutation")
            row["stageObservation"] = sealed
            report["experiments"].append(row)
        _expect_results(report["experiments"], required)
        report["evidenceControls"].extend(_reject_genesis_countermodel_omissions(report["experiments"]))
        report["evidenceControls"].extend(_reject_nu7_accounting_countermodel_omissions(report["experiments"]))
        report["evidenceControls"].extend(_reject_difficulty_countermodel_omissions(report["experiments"]))
        require(source_closure(root) == source, "campaign changed baseline source")
        report["status"] = "passed"
    except (ValueError, KeyError, TypeError, OSError) as error:
        report["failure"] = {"outcome": classify_error(error), "diagnostic": str(error)}
        print(f"adversarial: {error}", file=sys.stderr, flush=True)
    coverage = {}
    for row in [*report["cases"]["executed"], *report["experiments"]]:
        counts = coverage.setdefault(row.get("obligation", "unbound"), Counter())
        counts["component-case" if "class" not in row else f"{row['class']}/{row['outcome']}"] += 1
    report.update(coverageByObligation=coverage, elapsedSeconds=round(time.monotonic() - started, 3))
    path = work / "adversarial.json"
    with path.open("x", encoding="utf-8") as output:
        json.dump(report, output, indent=2, sort_keys=True)
        output.write("\n")
    print(f"{report['status']}: {path} ({len(report['cases']['executed'])} executable cases, "
          f"{len(report['cases']['modelOnly'])} model-only dispositions, {len(report['experiments'])} semantic experiments, "
          f"{len(report['evidenceControls'])} evidence controls)", flush=True)
    return report
