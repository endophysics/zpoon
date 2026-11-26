#!/usr/bin/env python3
"""Build and audit an isolated actual Lean environment, not mocked metadata."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import integrity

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
        root = Path(temporary)
        package = root / "lean"
        (package / "Zcash/Meta").mkdir(parents=True)
        shutil.copyfile(ROOT / "lean/lean-toolchain", package / "lean-toolchain")
        shutil.copyfile(ROOT / "lean/Zcash/Meta/IntegrityExport.lean", package / "Zcash/Meta/IntegrityExport.lean")
        (package / "lakefile.toml").write_text('name = "controlledTerms"\n[[lean_lib]]\nname = "Guarded"\n')
        path = package / "Guarded.lean"
        selected = root / "contract.json"

        def build(text):
            path.write_text(text)
            result = subprocess.run(["lake", "build", "Guarded"], cwd=package, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, check=False)
            if result.returncode:
                raise AssertionError("control did not reach integrity; Lean failed to build:\n" + result.stdout)
            return integrity.export_environment(root, ["Guarded"], owned_prefixes=["Guarded"])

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
        with (package / "lakefile.toml").open("a") as config:
            config.write('\n[[lean_lib]]\nname = "Zcash"\n')
        subprocess.run(["lake", "build", "Zcash.Spec", "Zcash.Relations"], cwd=package, check=True,
                       stdout=subprocess.DEVNULL)
        exported = integrity.export_environment(root, modules)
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
        exported = integrity.export_environment(root, ["Zcash.Primitives.Offline.Contracts"])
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


if __name__ == "__main__":
    check_isolated()
