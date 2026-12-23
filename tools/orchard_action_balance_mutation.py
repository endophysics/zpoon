"""Bounded source and Lean-interface separations for conditional Action balance."""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from difflib import unified_diff
import json
import os
from pathlib import Path
import re

from lean_artifacts import module_files, search_path
from mixed_block_common_mode import _command_artifacts, _prepare_project
from observations import identity
from qualification import QualificationError, require, run_process
from v5_wire_mutations import seed_overlay, substitute

WITNESS = Path("Tests/OrchardActionBalanceCorrections.lean")
PROOF_MODULE = "Zcash.Chain.Historical.ActionCompositionProofs"
STATEMENT = "Zcash.Pools.Orchard.Statement"
AUTHORIZATION = "Zcash.Validation.Historical.ActionAuthorization"
EFFECTS = "Zcash.Validation.Historical.PoolEffects"
SPEC = STATEMENT + ".Spec"
BALANCE = STATEMENT + ".Balance"
AUTH_SPEC = AUTHORIZATION + "Spec"
EFFECTS_SPEC = EFFECTS + "Spec"
POSITIVE_ID = "orchard-balance-positive-postflight"
OMISSION_ID = "orchard-balance-omission-controls"
OMISSION_CONTROLS = ("remove", "duplicate", "stale", "mislabel", "misattribute",
                     "declaration-only", "claim-membership-only", "unrelated-arithmetic")
SOURCE = "source-semantic-mismatch"
INTERFACE = "theorem-interface-mismatch"
KERNEL = "kernel-premise-refusal"


@dataclass(frozen=True)
class Mutation:
    id: str
    module: str
    declarations: tuple[str, ...]
    claims: tuple[str, ...]
    section: str
    theorem: str
    controls: tuple[str, ...]
    tier: str
    fault: str
    edits: tuple[tuple[str, str], ...]

    @property
    def path(self) -> Path:
        return Path(*self.module.split(".")).with_suffix(".lean")

    @property
    def separator(self) -> str:
        return f"Tests.OrchardActionBalanceCorrections.{self.section.capitalize()}.{self.theorem}"

    def mutate(self, text: str) -> str:
        for old, new in self.edits:
            text = substitute(text, old, new)
        return text

    def expectation(self) -> dict:
        return {"module": self.module, "file": f"lean/{self.path}", "declarations": list(self.declarations),
                "claimObligations": list(self.claims), "separator": self.separator,
                "controls": list(self.controls), "expectedTier": self.tier, "fault": self.fault}


CATALOG = (
    Mutation("orchard-binding-public-sign", SPEC, (STATEMENT + ".GroupOps.bindingKey",),
             (STATEMENT + ".bindingKey_residual", AUTHORIZATION + ".SourcePlan.bindingResidual"),
             "arithmetic", "publicSign", ("commitmentMultiplicity", "scalarAndPointControl"), SOURCE,
             "Add rather than subtract the signed public commitment.",
             (("g.add (g.sum commitments) (g.neg (g.commit 0 b))",
               "g.add (g.sum commitments) (g.commit 0 b)"),)),
    Mutation("orchard-binding-commitment-multiplicity", SPEC, (STATEMENT + ".GroupOps.sum",),
             (STATEMENT + ".commitmentSum", STATEMENT + ".bindingKey_residual"),
             "arithmetic", "commitmentMultiplicity", ("publicSign", "scalarAndPointControl"), SOURCE,
             "Fold over distinct commitment points rather than all ordered Action slots.",
             (("  commitments.foldr g.add .identity",
               "  letI : BEq Point := ⟨fun a b => decide (a = b)⟩\n"
               "  commitments.eraseDups.foldr g.add .identity"),)),
    Mutation("orchard-extraction-witness-order", AUTH_SPEC, (AUTHORIZATION + ".FiniteExtraction.actionProof",),
             (AUTHORIZATION + ".AcceptedUse.hiddenBalance", AUTHORIZATION + ".ordered_action_at"),
             "extraction", "returnedInOrder", ("swappedOpenings",), INTERFACE,
             "Relate a permutation of returned witnesses to ordered instances, not the returned list itself.",
             (("    ∃ witnesses, actionReturned witnesses ∧ OrderedActions\n"
               "      (ActionRelation group primitives source.revision) (plan.actions.map (·.inputs)) witnesses",
               "    ∃ witnesses, actionReturned witnesses ∧ ∃ ordered, witnesses.Perm ordered ∧ OrderedActions\n"
               "      (ActionRelation group primitives source.revision) (plan.actions.map (·.inputs)) ordered"),)),
    Mutation("orchard-composition-per-pool-net", EFFECTS_SPEC,
             (EFFECTS + ".sourceContributions", EFFECTS + ".SourceTransactionContributions"),
             (AUTHORIZATION + ".PoolNet.publicBalance", AUTHORIZATION + ".PoolNet.publicDelta",
              AUTHORIZATION + ".ordinary_action_composition"),
             "pools", "exactPoolDeltas", ("combinedDeltasUnchanged", "exchangedPoolNetsRefused", "ordinaryUsesExactNets"),
             SOURCE, "Swap Orchard and Ironwood in both source accounting and its local readback contract.",
             (("    Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.orchard),\n"
               "    Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.ironwood)⟩",
               "    Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.ironwood),\n"
               "    Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.orchard)⟩"),
              ("  orchard : flows.orchard = Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.orchard)\n"
               "  ironwood : flows.ironwood = Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.ironwood)",
               "  orchard : flows.orchard = Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.ironwood)\n"
               "  ironwood : flows.ironwood = Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.orchard)"))),
    Mutation("orchard-balance-no-wrap", BALANCE,
             (STATEMENT + ".int_eq_zero_of_emod_of_no_wrap", STATEMENT + ".conditionalBalance"),
             (STATEMENT + ".residual_no_wrap", STATEMENT + ".conditionalBalance"),
             "numerical", "modulusEndpointCountermodel", ("emptyMinusOneStaysInDomain",), KERNEL,
             "Omit strict exclusion of the upper endpoint (the positive scalar modulus); pass the widened bound at its caller.",
             (("(lo : -modulus < z) (hi : z < modulus)", "(lo : -modulus < z) (hi : z ≤ modulus)"),
              ("int_eq_zero_of_emod_of_no_wrap range.1 range.2",
               "int_eq_zero_of_emod_of_no_wrap range.1 (Int.le_of_lt range.2)"))),
    Mutation("orchard-balance-finite-security", AUTH_SPEC, (AUTHORIZATION + ".FiniteExtraction.commitmentSecurity",),
             (AUTHORIZATION + ".AcceptedUse.hiddenBalance", STATEMENT + ".TranscriptNoEquivocation"),
             "security", "requiresFiniteSecurity", ("obtainedPairMatters",), INTERFACE,
             "Keep the security field name but make its exact-transcript evidence vacuous.",
             (("  commitmentSecurity : TranscriptNoEquivocation group paired transcript plan.bindingKey\n"
               "    (Hash32.ofWireBytes32 plan.message.val plan.message.property)",
               "  commitmentSecurity : True"),)),
)
REQUIRED_FAMILIES = frozenset(case.id for case in CATALOG)


def _store(path: Path, value: dict) -> dict:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    return identity(path)


def _seal(output: Path, case: dict) -> dict:
    return {**case, "receipt": _store(output / "receipt.json", case)}


def _probe(source: str, mutation: Mutation) -> str:
    # The complete test is checked unchanged. For an overlay import only the
    # mutated module, never downstream oleans built against the original.
    pattern = rf"^-- BEGIN {mutation.section}\n(.*?)^-- END {mutation.section}$"
    sections = re.findall(pattern, source, re.MULTILINE | re.DOTALL)
    require(len(sections) == 1, f"{mutation.id}: fixed separator section absent or ambiguous")
    return (f"module\n\nimport {mutation.module}\nmeta import {mutation.module}\n\nnamespace Tests.OrchardActionBalanceCorrections\n\n"
            f"{sections[0]}\nend Tests.OrchardActionBalanceCorrections\n")


def _line_range(source: str, token: str) -> tuple[int, int]:
    starts = [line for line, text in enumerate(source.splitlines(), 1) if text.startswith(token)]
    require(len(starts) == 1, f"expected one Lean declaration beginning with {token}")
    lines = source.splitlines()
    start, = starts
    stop = next((line for line, text in enumerate(lines, 1) if line > start and
                 text.startswith(("theorem ", "end ", "/--", "-- "))), len(lines) + 1)
    return start, stop


def _observe(mutation: Mutation, subject: Path, command: dict) -> dict:
    path = Path(command["stdout"]["path"])
    errors = [record for line in path.read_text().splitlines() if line.startswith("{")
              if (record := json.loads(line)).get("severity") == "error"]
    require(command["exitCode"] == 1 and len(errors) == 1, f"{mutation.id}: expected one targeted Lean refusal")
    token = "theorem int_eq_zero_of_emod_of_no_wrap " if mutation.tier == KERNEL else f"theorem {mutation.theorem}"
    start, stop = _line_range(subject.read_text(), token)
    require(all(Path(record["fileName"]).name == subject.name and start <= record["pos"]["line"] < stop
                for record in errors), f"{mutation.id}: unrelated Lean diagnostic")
    messages = [record["data"] for record in errors]
    if mutation.tier == SOURCE:
        require("Tactic `decide` proved that the proposition" in messages[0]
                and "is false" in messages[0], f"{mutation.id}: no false-proposition separation")
    elif mutation.tier == INTERFACE:
        projection = "actionProof" if mutation.section == "extraction" else "commitmentSecurity"
        require("Type mismatch" in messages[0] and projection in messages[0],
                f"{mutation.id}: no exact extraction-field type mismatch")
    else:
        require("Int.emod_eq_of_lt" in messages[0] and "hi" in messages[0],
                f"{mutation.id}: kernel did not refuse the weakened modular bound")
    return {"tier": mutation.tier, "diagnostics": errors, "stdoutSha256": command["stdout"]["sha256"]}


def _verify_file(record: dict, parent: Path | None = None) -> Path:
    path = Path(record["path"])
    require((parent is None or path.is_relative_to(parent)) and path.is_file() and identity(path) == record,
            "stale or misattributed balance receipt file")
    return path


def _verify_case(row: dict) -> Path:
    receipt = _verify_file(row["receipt"])
    require(json.loads(receipt.read_text()) == {key: value for key, value in row.items() if key != "receipt"},
            f"{row['id']}: case contents do not match the retained receipt")
    for command in row.get("commands", []):
        for stream in ("stdout", "stderr"):
            _verify_file(command[stream], receipt.parent)
    return receipt.parent


def _validate_mutations(families: dict, cases: list[dict]) -> Path:
    relevant = [row for row in cases if row["id"] in REQUIRED_FAMILIES | {POSITIVE_ID}]
    require(Counter(row["id"] for row in relevant) == Counter((*REQUIRED_FAMILIES, POSITIVE_ID)) and
            all(families.get(name) == 1 for name in REQUIRED_FAMILIES), "balance case inventory differs")
    rows = {row["id"]: row for row in relevant}
    positive = rows[POSITIVE_ID]
    baseline = _verify_case(positive)
    compiler = positive["compiler"]["path"]
    require(identity(Path(compiler), executable=True) == positive["compiler"], "pinned balance compiler changed")
    expected_positive = ["proof-build", "pinned-compiler", "fixed-positive", "fixed-postflight"]
    require([step["label"] for step in positive["commands"]] == expected_positive and
            all(step["exitCode"] == 0 for step in positive["commands"]) and
            all(step["command"] == [compiler, "--json", str(WITNESS)] for step in positive["commands"][-2:]) and
            positive["executions"] == len(expected_positive), "balance positive or postflight absent")
    source = _verify_file(positive["witness"]).read_text()
    for mutation in CATALOG:
        row = rows[mutation.id]
        require(row["expectation"] == mutation.expectation() and row["positive"] == positive["receipt"],
                f"{mutation.id}: wrong source declaration, claim obligation, separator, or baseline")
        output = _verify_case(row)
        require(output.parent == baseline.parent and output.name == mutation.id,
                f"{mutation.id}: case receipt belongs to a different campaign")
        fixed = _verify_file(row["fixedProbe"], output)
        original = _verify_file(row["originalSource"])
        mutant = _verify_file(row["mutantSource"], output)
        patch = _verify_file(row["patch"], output)
        require(original == Path(positive["witness"]["path"]).parents[1] / mutation.path and
                fixed.read_text() == _probe(source, mutation) and mutant.read_text() == mutation.mutate(original.read_text()) and
                patch.read_text() == _diff(mutation, original, mutant), f"{mutation.id}: wrong source or substituted separator")
        steps = row["commands"]
        expected = ["module"] if mutation.tier == KERNEL else ["module", "fixed-separator"]
        module_command = [compiler, "--json", "-o", str(output / "oleans" / mutation.path.with_suffix(".olean")),
                          str(mutation.path)]
        require([step["label"] for step in steps] == expected and row["executions"] == len(expected) and
                steps[0]["command"] == module_command and (mutation.tier == KERNEL or
                (steps[0]["exitCode"] == 0 and steps[1]["command"] == [compiler, "--json", fixed.name])),
                f"{mutation.id}: wrong elaboration sequence")
        required = {} if mutation.tier == KERNEL else module_files(output / "oleans" / mutation.path.with_suffix(".olean"))
        require(row["compiled"] == {suffix: identity(path) for suffix, path in required.items()}
                and all(not path.is_symlink() for path in required.values()),
                f"{mutation.id}: wrong module artifacts")
        subject = mutant if mutation.tier == KERNEL else fixed
        require(row["observed"] == _observe(mutation, subject, steps[-1]), f"{mutation.id}: wrong diagnostic receipt")
    return baseline.parent


def _validate_omissions(families: dict, cases: list[dict], output: Path) -> None:
    hits = [row for row in cases if row["id"] == OMISSION_ID]
    require(len(hits) == 1 and families.get(OMISSION_ID) == len(OMISSION_CONTROLS),
            "balance omission case inventory differs")
    row, = hits
    require(_verify_case(row) == output / "omissions" and tuple(row["controls"]) == OMISSION_CONTROLS and
            row["executions"] == len(OMISSION_CONTROLS) and not row.get("commands") and
            len(row["negativeInputs"]) == 2, "balance omission receipt differs")
    for artifact in row["negativeInputs"]:
        _verify_file(artifact, output)


def validate_families(families: dict, cases: list[dict]) -> None:
    """Reconcile exact case/claim/diagnostic identities, not merely family hit counts."""
    _validate_omissions(families, cases, _validate_mutations(families, cases))


def _diff(mutation: Mutation, original: Path, mutant: Path) -> str:
    return "".join(unified_diff(original.read_text().splitlines(keepends=True),
                                mutant.read_text().splitlines(keepends=True),
                                f"a/lean/{mutation.path}", f"b/lean/{mutation.path}"))


def _omissions(families: dict, cases: list[dict]) -> tuple[list[str], list[dict]]:
    sign = next(row for row in cases if row["id"] == CATALOG[0].id)
    others = [row for row in cases if row is not sign]
    expected = sign["expectation"]
    other = next(row for row in cases if row["id"] == CATALOG[1].id)
    inventory = "balance case inventory differs"
    catalog = "wrong source declaration, claim obligation, separator, or baseline"
    # Keep the original label, declaration, command and claim membership. Bind
    # an actual unrelated Lean proposition into a freshly sealed alternative.
    fixed = Path(sign["fixedProbe"]["path"])
    alternate = fixed.with_name("omission-substituted-probe.lean")
    alternate.write_text(substitute(fixed.read_text(),
        "theorem publicSign : group.bindingKey [twice] (-2) = four ∧\n"
        "    group.bindingKey [twice] 3 = negA := by decide",
        "theorem publicSign : (7 : Int) + 2 = 9 := by decide"))
    forged = {**{key: value for key, value in sign.items() if key != "receipt"}, "fixedProbe": identity(alternate)}
    forged_receipt = _store(Path(sign["receipt"]["path"]).with_name("omission-substituted-receipt.json"), forged)
    trials = {
        "remove": (others, inventory),
        "duplicate": ([*cases, sign], inventory),
        "stale": ([*others, {**sign, "receipt": {**sign["receipt"], "sha256": "0" * 64}}],
                  "stale or misattributed balance receipt file"),
        "mislabel": ([*others, {**sign, "expectation": {**expected, "expectedTier": INTERFACE}}], catalog),
        "misattribute": ([*others, {**sign, "receipt": other["receipt"]}],
                         "case contents do not match the retained receipt"),
        "declaration-only": ([*others, {**sign, "expectation":
                             {**expected, "declarations": other["expectation"]["declarations"]}}], catalog),
        "claim-membership-only": ([*others, {**sign, "expectation":
                                  {**expected, "claimObligations": other["expectation"]["claimObligations"]}}], catalog),
        "unrelated-arithmetic": ([*others, {**forged, "receipt": forged_receipt}], "substituted separator"),
    }
    for label, (rows, reason) in trials.items():
        try:
            _validate_mutations(families, rows)
        except QualificationError as exc:
            require(reason in str(exc), f"{label}: balance omission refused for the wrong reason")
        else:
            raise QualificationError(f"balance qualification accepted omitted or misattributed evidence: {label}")
    return list(trials), [forged["fixedProbe"], forged_receipt]


def run(root: Path, output: Path) -> tuple[dict, list[dict], list[dict]]:
    """Check fixed positive/separating controls, run isolated mutants, and retain receipts."""
    root, output = root.resolve(strict=True), output.resolve()
    lean = root / "lean"
    witness = identity(lean / WITNESS)
    source = (lean / WITNESS).read_text()
    baseline = output / "baseline"
    pristine = baseline / "project"
    _prepare_project(lean, pristine, {})
    lake = os.environ.get("ZPOON_LAKE", "lake")
    commands: list[dict] = []
    run_process(pristine, baseline, "proof-build", [lake, "build", PROOF_MODULE], commands, timeout=180)
    _, stdout, _ = run_process(pristine, baseline, "pinned-compiler", [lake, "env", "lean", "--print-prefix"],
                                commands, timeout=20)
    compiler = identity(Path(Path(stdout).read_text().strip()) / "bin/lean", executable=True)
    build = pristine / ".lake/build/lib/lean"
    env = os.environ | {"LEAN_PATH": search_path(pristine, build)}
    positive = [compiler["path"], "--json", str(WITNESS)]
    run_process(pristine, baseline, "fixed-positive", positive, commands, timeout=30, env=env)
    pending = []
    artifacts = []
    for mutation in CATALOG:
        directory = output / mutation.id
        project = directory / "project"
        _prepare_project(lean, project, {mutation.path: mutation.mutate})
        fixed = project / WITNESS.name
        fixed.write_text(_probe(source, mutation))
        original, candidate = lean / mutation.path, project / mutation.path
        patch = directory / "mutation.diff"
        patch.write_text(_diff(mutation, original, candidate))
        overlay = directory / "oleans"
        overlay.mkdir()
        olean = mutation.path.with_suffix(".olean")
        seed_overlay(build, overlay, {olean})
        steps: list[dict] = []
        argv = [compiler["path"], "--json"]
        mutant_env = env | {"LEAN_PATH": search_path(pristine, overlay)}
        interface_compiles = mutation.tier != KERNEL
        run_process(project, directory, "module", [*argv, "-o", str(overlay / olean), str(mutation.path)],
                    steps, check=interface_compiles, timeout=35, env=mutant_env)
        if interface_compiles:
            run_process(project, directory, "fixed-separator", [*argv, fixed.name], steps,
                        check=False, timeout=25, env=mutant_env)
        subject = fixed if interface_compiles else candidate
        compiled = {suffix: identity(path) for suffix, path in module_files(overlay / olean).items()} if interface_compiles else {}
        artifacts.extend(compiled.values())
        row = {"id": mutation.id, "expectation": mutation.expectation(), "observed": _observe(mutation, subject, steps[-1]),
               "fixedProbe": identity(fixed), "originalSource": identity(original), "mutantSource": identity(candidate),
               "patch": identity(patch), "commands": steps, "executions": len(steps), "compiled": compiled}
        pending.append((directory, row))
        artifacts.extend((row["fixedProbe"], row["mutantSource"], row["patch"], *_command_artifacts(steps)))
    run_process(pristine, baseline, "fixed-postflight", positive, commands, timeout=30, env=env)
    require(identity(lean / WITNESS) == witness and identity(Path(compiler["path"]), executable=True) == compiler,
            "balance experiment changed the fixed witness or pinned Lean executable")
    healthy = _seal(baseline, {"id": POSITIVE_ID, "witness": witness, "compiler": compiler,
                               "commands": commands, "executions": len(commands)})
    cases = [healthy, *(_seal(directory, {**row, "positive": healthy["receipt"]}) for directory, row in pending)]
    artifacts.extend((*(row["receipt"] for row in cases), *_command_artifacts(commands)))
    families = dict.fromkeys(REQUIRED_FAMILIES, 1)
    _validate_mutations(families, cases)
    omitted, omission_inputs = _omissions(families, cases)
    omission = output / "omissions"
    omission.mkdir()
    cases.append(_seal(omission, {"id": OMISSION_ID, "controls": omitted, "negativeInputs": omission_inputs,
                                  "executions": len(omitted)}))
    artifacts.extend((cases[-1]["receipt"], *omission_inputs))
    families[OMISSION_ID] = len(omitted)
    _validate_omissions(families, cases, output)
    return families, cases, artifacts
