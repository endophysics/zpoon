#!/usr/bin/env python3
"""Build and audit an isolated actual Lean environment, not mocked metadata."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import integrity
from lean_artifacts import provision_dependencies

# Deliberately legacy tiny fixture: verifies the pre-module integrity contract.
BASE = """namespace Guarded

def Guard (amount : Nat) : Prop := 0 < amount

def allowed (amount : Nat) : Bool := decide (0 < amount)

theorem sound (amount : Nat) (accept : allowed amount = true) : Guard amount := by
  change 0 < amount
  exact of_decide_eq_true accept

end Guarded
"""
CATALOG = {
    "obligations": [], "reviewed_obligations": [], "operations": [],
    "sources": [], "scenarios": [], "discrepancies": [],
    "rules": [{"id": "rule:guarded", "domain": "amounts", "spec": ["Guarded.Guard"], "exec": ["Guarded.allowed"],
               "claims": [{"id": "claim:guarded", "kind": "soundness", "scope": "isolated amount", "declaration": "Guarded.sound"}],
               "scenarios": []}],
    "allowed_axioms": {"global": ["propext", "Classical.choice", "Quot.sound"], "claims": {}},
}


def check_isolated() -> None:
    with tempfile.TemporaryDirectory(prefix="zpoon-lean-integrity-") as temporary:
        root = Path(temporary).resolve()
        package = root / "lean"
        (package / "Zcash/Meta").mkdir(parents=True)
        shutil.copyfile(ROOT / "lean/lean-toolchain", package / "lean-toolchain")
        for module in ("CompilerLowering.lean", "IntegrityExport.lean"):
            shutil.copyfile(ROOT / "lean/Zcash/Meta" / module, package / "Zcash/Meta" / module)
        (package / "lakefile.toml").write_text('name = "controlledTerms"\n[[lean_lib]]\nname = "Guarded"\n[[lean_lib]]\nname = "Zcash"\n')
        path = package / "Guarded.lean"
        selected = root / "contract.json"

        def build(text):
            path.write_text(text)
            result = subprocess.run(["lake", "build", "Guarded", "Zcash.Meta.CompilerLowering"], cwd=package, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, check=False)
            if result.returncode:
                raise AssertionError("control did not reach integrity; Lean failed to build:\n" + result.stdout)
            return integrity.export_environment(root, ["Guarded"], owned_prefixes=["Guarded"], isolated_fixture=True)

        integrity.apply(selected, integrity.propose(root, CATALOG, build(BASE)))
        before = selected.read_bytes()
        for title, text, expected in (
            ("coupled checker and predicate change", BASE.replace("0 < amount", "0 ≤ amount"),
             "definition Guarded.Guard: semantic body or owned dependency changed"),
            ("extra acceptance premise", BASE.replace("(accept :", "(_extra : amount < 100) (accept :"),
             "claim claim:guarded: elaborated statement changed"),
            ("admitted proof", BASE.replace("  exact of_decide_eq_true accept", "  sorry"), "sorry_or_admit"),
            ("compiler substitution", BASE.replace("def allowed", "def replacement (_ : Nat) : Bool := true\n\n@[implemented_by replacement] def allowed"),
             "implemented_by"),
            ("compiler simplification", BASE.replace("theorem sound",
             "def lowering (amount : Nat) : Bool := decide (0 < amount)\n"
             "@[csimp] theorem allowed_csimp : allowed = lowering := rfl\n\ntheorem sound"),
             "csimp"),
        ):
            result = integrity.check(root, CATALOG, build(text), selected)
            if result.ok or not any(expected in item for item in result.differences + result.violations):
                raise AssertionError(f"{title} did not fail for {expected}: {result}")
            if selected.read_bytes() != before:
                raise AssertionError(f"{title} unexpectedly refreshed the selected contract")
            print(f"rejected: {title} ({expected})", flush=True)

        # This owner deliberately does not end in Spec. Both the source surface
        # and the offending reachable import come from the actual .olean files.
        modules = ["Zcash.Spec", "Zcash.Relations", "Zcash.Control.Exec"]
        (package / "Zcash/Control").mkdir()
        (package / "Zcash/Control/Exec.lean").write_text("def Control.candidateHeight : Nat := 1\n")
        (package / "Zcash/Spec.lean").write_text("def Control.genesisHeight : Nat := 0\n")
        (package / "Zcash/Relations.lean").write_text("import Zcash.Control.Exec\n\n" + BASE)
        subprocess.run(["lake", "build", "Zcash.Spec", "Zcash.Relations"], cwd=package, check=True,
                       stdout=subprocess.DEVNULL)
        exported = integrity.export_environment(root, modules, isolated_fixture=True)
        candidate = integrity.propose(root, {**CATALOG, "import_policy": integrity.selected_import_policy(modules, [])},
                                      exported)
        violations = candidate["integrity"]["violations"]
        expected = [
            "registered specification Guarded.Guard in Zcash.Relations is not reachable from Zcash.Spec",
            "import policy spec:Zcash.Relations->Zcash.Control.Exec forbids Zcash.Relations -> Zcash.Control.Exec",
        ]
        if not all(item in violations for item in expected):
            raise AssertionError(f"executable import from registered specification was not rejected: {violations}")
        print("rejected: executable import from registered specification (elaborated owner and import path)", flush=True)

        # Both the interface declaration owner and the forbidden path are
        # emitted by Lean from compiled .olean metadata. A source-only import
        # scan could miss this intermediate module.
        (package / "Zcash/Primitives/Offline").mkdir(parents=True, exist_ok=True)
        (package / "Zcash/Validation/Offline").mkdir(parents=True, exist_ok=True)
        (package / "Zcash/Validation/Offline/Types.lean").write_text(
            "def Zcash.Validation.Offline.Prepared : Nat := 1\n"
        )
        (package / "Zcash/Primitives/Offline/Through.lean").write_text(
            "import Zcash.Validation.Offline.Types\n\n"
            "def Zcash.Primitives.Offline.through : Nat := Zcash.Validation.Offline.Prepared\n"
        )
        (package / "Zcash/Primitives/Offline/Contracts.lean").write_text(
            "import Zcash.Primitives.Offline.Through\n\n"
            "def Zcash.Primitives.Offline.ReceiptFor : Nat := Zcash.Primitives.Offline.through\n"
        )
        result = subprocess.run(
            ["lake", "build", "Zcash.Primitives.Offline.Contracts"],
            cwd=package,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            check=False,
        )
        if result.returncode:
            raise AssertionError("primitive dependency control did not build:\n" + result.stdout)
        exported = integrity.export_environment(root, ["Zcash.Primitives.Offline.Contracts"], isolated_fixture=True)
        owners = {row["name_text"]: row["home_module"] for row in exported["declarations"]}
        if owners.get("Zcash.Primitives.Offline.ReceiptFor") != "Zcash.Primitives.Offline.Contracts":
            raise AssertionError(f"primitive interface did not retain its actual owner: {owners}")
        violations = integrity.primitive_boundary_violations(
            exported, {row["name_text"]: row for row in exported["declarations"]}
        )
        expected = (
            "import policy primitive:no-composed-validation forbids "
            "Zcash.Primitives.Offline.Contracts -> Zcash.Primitives.Offline.Through -> "
            "Zcash.Validation.Offline.Types"
        )
        if expected not in violations:
            raise AssertionError(
                f"intermediate primitive-to-validation dependency was not rejected: {violations}"
            )
        print("rejected: primitive-to-composed-validation through intermediate "
              "(elaborated module path and declaration owner)", flush=True)


def check_module_private_closure() -> None:
    """Exercise the real --run exporter on a module graph and its private companions."""
    with tempfile.TemporaryDirectory(prefix="zpoon-module-integrity-") as temporary:
        root = Path(temporary).resolve()
        package = root / "lean"
        (package / "Zcash/Meta").mkdir(parents=True)
        (root / "tools").mkdir()
        shutil.copyfile(ROOT / "tools/LeanArtifactHashes.lean", root / "tools/LeanArtifactHashes.lean")
        shutil.copyfile(ROOT / "lean/lean-toolchain", package / "lean-toolchain")
        for module in ("CompilerLowering.lean", "IntegrityExport.lean"):
            shutil.copyfile(ROOT / "lean/Zcash/Meta" / module, package / "Zcash/Meta" / module)
        (package / "lakefile.toml").write_text('name = "moduleControl"\n[[lean_lib]]\nname = "Zcash"\n')
        core = package / "Zcash/Core.lean"
        facade = package / "Zcash/Spec.lean"
        core_text = """module

private def Guarded.helper (amount : Nat) : Bool := decide (0 < amount)
private def Guarded.aux (_ : Nat) : Bool := true
public def Guarded.auxiliary (amount : Nat) : Bool := Guarded.aux amount
public def Guarded.Guard (amount : Nat) : Prop := 0 < amount
public def Guarded.allowed (amount : Nat) : Bool := Guarded.helper amount
public theorem Guarded.sound (amount : Nat) (accept : Guarded.allowed amount = true) :
    Guarded.Guard amount := by
  change decide (0 < amount) = true at accept
  change 0 < amount
  exact of_decide_eq_true accept
"""
        facade.write_text("module\npublic import Zcash.Core\n")
        core.write_text(core_text)

        def run(*command: str, ok: bool = True) -> subprocess.CompletedProcess:
            result = subprocess.run(command, cwd=package, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, check=False)
            if (result.returncode == 0) != ok:
                raise AssertionError(f"{command} unexpectedly {'failed' if ok else 'succeeded'}:\n{result.stdout}")
            return result

        def build(text: str):
            core.write_text(text)
            run("lake", "build", "Zcash.Spec", "Zcash.Meta.CompilerLowering")
            return integrity.export_environment(root, ["Zcash.Spec"], isolated_fixture=True)

        policy = integrity.selected_import_policy(["Zcash.Spec", "Zcash.Core"], [])
        document = {**CATALOG, "import_policy": policy}
        baseline_export = build(core_text)
        integrity.verify_artifact_groups(root, ["Zcash.Core", "Zcash.Spec"], isolated_fixture=True)
        from lean_artifacts import module_files
        artifacts = module_files(package / ".lake/build/lib/lean/Zcash/Core.olean")
        for suffix, artifact in artifacts.items():
            original = artifact.read_bytes()
            try:
                artifact.write_bytes(original + b"stale")
                try:
                    integrity.verify_artifact_groups(root, ["Zcash.Core", "Zcash.Spec"], isolated_fixture=True)
                except integrity.IntegrityError as error:
                    if "differs from build trace" not in str(error):
                        raise
                else:
                    raise AssertionError(f"stale {suffix} accepted")
            finally:
                artifact.write_bytes(original)
        private = artifacts[".olean.private"]
        original = private.read_bytes()
        try:
            private.unlink()
            try:
                integrity.verify_artifact_groups(root, ["Zcash.Core", "Zcash.Spec"], isolated_fixture=True)
            except integrity.IntegrityError as error:
                if "missing or indirect artifact" not in str(error):
                    raise
            else:
                raise AssertionError("missing private artifact accepted")
        finally:
            private.write_bytes(original)
        try:
            core.write_text(core_text + "\n-- stale source\n")
            try:
                integrity.verify_artifact_groups(root, ["Zcash.Core", "Zcash.Spec"], isolated_fixture=True)
            except integrity.IntegrityError as error:
                if "differs from build trace" not in str(error):
                    raise
            else:
                raise AssertionError("stale source accepted")
        finally:
            core.write_text(core_text)
        trace = private.with_name("Core.trace")
        original_trace = trace.read_text()
        try:
            trace.write_text(original_trace.replace("Lean 4.37.1", "Lean 4.35.0"))
            try:
                integrity.verify_artifact_groups(root, ["Zcash.Core", "Zcash.Spec"], isolated_fixture=True)
            except integrity.IntegrityError as error:
                if "compiler identity" not in str(error):
                    raise
            else:
                raise AssertionError("old compiler trace accepted")
        finally:
            trace.write_text(original_trace)
        baseline = integrity.propose(root, document, baseline_export)
        if baseline["integrity"]["violations"]:
            raise AssertionError(f"module baseline failed: {baseline['integrity']['violations']}")
        helper = next(row for row in baseline_export["declarations"] if ".Guarded.helper" in row["name_text"])
        if helper["exported"] or helper["body"] is None:
            raise AssertionError(f"private body unavailable or publicly exported: {helper}")
        public = next(row for row in baseline_export["declarations"] if row["name_text"] == "Guarded.allowed")
        if not public["exported"] or public["exposed_body"]:
            raise AssertionError(f"public name/body distinction lost: {public}")
        consumer = package / "Consumer.lean"
        consumer.write_text("module\nimport Zcash.Spec\n#check Guarded.Guard\n"
                            "public def client (n : Nat) : Bool := Guarded.allowed n\n")
        run("lake", "env", "lean", "Consumer.lean")
        private_consumer = package / "PrivateConsumer.lean"
        private_consumer.write_text("module\nimport Zcash.Core\n#check Guarded.helper\n")
        run("lake", "env", "lean", "PrivateConsumer.lean", ok=False)

        changed = build(core_text.replace("private def Guarded.aux (_ : Nat) : Bool := true",
                                          "private def Guarded.aux (_ : Nat) : Bool := false"))
        differences = integrity.differences(baseline, integrity.propose(root, document, changed))
        if not any("definition Guarded.auxiliary: semantic body or owned dependency changed" in d for d in differences):
            raise AssertionError(f"private implementation change was missed: {differences}")

        injected = core_text.replace(
            "private def Guarded.aux (_ : Nat) : Bool := true",
            "noncomputable section\nprivate axiom Guarded.unapproved : Nat → Bool\n"
            "private def Guarded.aux (amount : Nat) : Bool := Guarded.unapproved amount",
        )
        violations = integrity.propose(root, document, build(injected))["integrity"]["violations"]
        if not any("unallowed axiom" in v and "Guarded.unapproved" in v for v in violations):
            raise AssertionError(f"private axiom was missed: {violations}")

        substituted = core_text.replace(
            "private def Guarded.aux",
            "private def Guarded.replacement (_ : Nat) : Bool := true\n"
            "@[implemented_by Guarded.replacement] private def Guarded.aux",
        )
        violations = integrity.propose(root, document, build(substituted))["integrity"]["violations"]
        if not any("implemented_by" in v and "Guarded.aux" in v for v in violations):
            raise AssertionError(f"private runtime substitution was missed: {violations}")

        alternate = core_text.replace("exact of_decide_eq_true accept",
                                      "exact (fun h => of_decide_eq_true h) accept")
        alternative_export = build(alternate)
        alternative = integrity.propose(root, document, alternative_export)
        if integrity.differences(baseline, alternative) or alternative["integrity"]["violations"]:
            raise AssertionError("a legitimate alternate proof changed its logical contract")
        def proof_hash(data):
            return next(row["proof_term_hash"] for row in data["declarations"]
                        if row["name_text"] == "Guarded.sound")
        baseline_proof_digest = proof_hash(baseline_export)
        alternate_proof_digest = proof_hash(alternative_export)
        if baseline_proof_digest == alternate_proof_digest:
            raise AssertionError("alternate proof evidence identity did not change")
        print(f"alternate proof identities: {baseline_proof_digest} -> {alternate_proof_digest}", flush=True)

        omitted = core_text[:core_text.index("public theorem Guarded.sound")]
        violations = integrity.propose(root, document, build(omitted))["integrity"]["violations"]
        if not any("claim:guarded references missing declaration Guarded.sound" in v for v in violations):
            raise AssertionError(f"omitted theorem was accepted: {violations}")

        build(core_text)
        facade.write_text("module\nimport Zcash.Core\n")
        run("lake", "build", "Zcash.Spec", "Zcash.Meta.CompilerLowering")
        run("lake", "env", "lean", "Consumer.lean", ok=False)
        private_facade = integrity.export_environment(root, ["Zcash.Spec"], isolated_fixture=True)
        violations = integrity.propose(root, document, private_facade)["integrity"]["violations"]
        if not any("Guarded.Guard" in v and "not reachable" in v for v in violations):
            raise AssertionError(f"private facade import was accepted: {violations}")

        runtime = package / "Zcash/Runtime"
        runtime.mkdir()
        (runtime / "Bad.lean").write_text("module\npublic def Zcash.Runtime.bad : Nat := 1\n")
        (package / "Zcash/Middle.lean").write_text("module\nmeta import Zcash.Runtime.Bad\n")
        facade.write_text("module\nimport Zcash.Middle\npublic import Zcash.Core\n")
        run("lake", "build", "Zcash.Spec", "Zcash.Meta.CompilerLowering")
        exported = integrity.export_environment(root, ["Zcash.Spec"], isolated_fixture=True)
        violations = integrity.propose(root, document, exported)["integrity"]["violations"]
        if not any("Zcash.Spec -> Zcash.Middle -> Zcash.Runtime.Bad" in v for v in violations):
            raise AssertionError(f"private/meta runtime path was missed: {violations}")

        (package / ".lake/build/lib/lean/Zcash/Core.olean.private").unlink()
        try:
            integrity.export_environment(root, ["Zcash.Spec"], isolated_fixture=True)
        except integrity.IntegrityError:
            pass
        else:
            raise AssertionError("missing private module companion was accepted")
        for label in ("changed private implementation", "private unapproved axiom", "private compiler substitution",
                      "forbidden private meta path", "missing facade re-export", "missing private companion",
                      "omitted public equivalence"):
            print(f"rejected: {label} (explicit module)", flush=True)
        print("passed: alternate private proof (unchanged logical contract)", flush=True)


def check_actual_production_alias() -> None:
    """Exercise the registered-source policy against an actual production entry."""
    source_predicate = "Zcash.Chain.Historical.SourceAcceptedHistory"
    production_entry = "Zcash.Validation.Historical.acceptPrepared"
    model = json.loads((ROOT / "requirements/model.json").read_text(encoding="utf-8"))
    registered_predicates = {
        declaration for rule in model["rules"] for declaration in rule["spec"]
    }
    registered_executors = {
        declaration for rule in model["rules"] for declaration in rule["exec"]
    }
    if source_predicate not in registered_predicates:
        raise AssertionError(f"actual source predicate is no longer registered: {source_predicate}")
    if production_entry not in registered_executors:
        raise AssertionError(f"actual production entry is no longer registered: {production_entry}")

    with tempfile.TemporaryDirectory(prefix="zpoon-production-alias-") as temporary:
        workspace = Path(temporary).resolve()
        package = workspace / "lean"
        shutil.copytree(ROOT / "lean", package, ignore=shutil.ignore_patterns(".lake"))
        vendor_lock = Path("tools/ironwood/locks/sources.json")
        if (ROOT / vendor_lock).is_file():
            (workspace / vendor_lock).parent.mkdir(parents=True)
            shutil.copyfile(ROOT / vendor_lock, workspace / vendor_lock)
        provision_dependencies(ROOT / "lean", package)
        source = package / "Zcash/IntegrityControlAlias.lean"
        imports = ("Zcash.Chain.Historical.Spec", "Zcash.Validation.Historical.Exec")
        source.write_text(
            "module\n\n" + "".join(f"public import {name}\n" for name in imports) + "\npublic section\n\n" +
            """namespace Zcash.Chain.Historical

open Zcash.Types Zcash.Network.Historical
open Zcash.Validation.Historical
open Zcash.Primitives.Historical

def integrityControlAcceptPreparedAlias (prepared : Prepared) (completion : Completion) :
    Except RejectReason State :=
  acceptPrepared prepared completion

def integrityControlSourceHistoryAlias (primitives : HistoricalPrimitives) (state : State)
    (prepared : Prepared) (completion : Completion) : Prop :=
  SourceAcceptedHistory primitives state ∧
    integrityControlAcceptPreparedAlias prepared completion = .ok state

end Zcash.Chain.Historical
""",
            encoding="utf-8",
        )
        build = subprocess.run(
            ["lake", "build", "Zcash.IntegrityControlAlias", "Zcash.Meta.CompilerLowering"],
            cwd=package,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            check=False,
        )
        if build.returncode:
            raise AssertionError("production alias control did not build:\n" + build.stdout)
        exported = integrity.export_environment(workspace, ["Zcash.IntegrityControlAlias"])
        declarations = {row["name_text"]: row for row in exported["declarations"]}
        source_alias = "Zcash.Chain.Historical.integrityControlSourceHistoryAlias"
        entry_alias = "Zcash.Chain.Historical.integrityControlAcceptPreparedAlias"
        dependencies = declarations[source_alias]["dependencies"]["body"]
        if source_predicate not in dependencies or entry_alias not in dependencies:
            raise AssertionError("registered source alias did not compile both the source predicate and executable call")
        if production_entry not in declarations[entry_alias]["dependencies"]["body"]:
            raise AssertionError("entry alias did not compile the actual production acceptPrepared entry")

        modules = [row["module"] for row in exported["modules"]]
        control_catalog = {
            **CATALOG,
            "rules": [{
                "id": "rule:actual-source-alias",
                "domain": "historical",
                "spec": [source_predicate, source_alias],
                "exec": [production_entry, entry_alias],
                "claims": [],
                "scenarios": [],
            }],
        }
        candidate = integrity.propose(
            workspace,
            {**control_catalog, "import_policy": integrity.selected_import_policy(modules, [])},
            exported,
        )
        expected = (
            "import policy spec:Zcash.IntegrityControlAlias->Zcash.Validation.Historical.Exec "
            "forbids Zcash.IntegrityControlAlias -> Zcash.Validation.Historical.Exec"
        )
        if expected not in candidate["integrity"]["violations"]:
            raise AssertionError(
                "actual source-to-executable alias did not reach the authoritative policy diagnostic: "
                f"{candidate['integrity']['violations']}"
            )
    print("rejected: registered source predicate alias through acceptPrepared "
          f"({expected})", flush=True)


if __name__ == "__main__":
    check_isolated()
    check_module_private_closure()
    check_actual_production_alias()
