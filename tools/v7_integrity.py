#!/usr/bin/env python3
"""Compile and audit the opt-in V7 proof and probe boundaries.

Run: python3 -B tools/v7_integrity.py [--output audit.json]
The JSON includes elaborated types and kernel dependency closures. A nonzero exit
means the audit did not establish its checks; it never updates a contract.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib

import integrity
import v7_handoff

ROOT = Path(__file__).resolve().parents[1]
LAKE = v7_handoff.lake_command()
FACADE = "Zcash.Experimental.NU8"
PROBE = "Zcash.Runtime.WireV7.Probe"
OWNER = "Zcash.Transaction.V7.Envelope"
STABLE = ("Zcash", "Zcash.Spec", "Zcash.Exec", "Zcash.Proofs",
          "Zcash.Transaction.Supported.Spec", "Zcash.Transaction.Supported.Exec",
          "Zcash.Validation.Historical.MixedBlockProjectionExec")
PRINCIPAL = tuple(f"{OWNER}.{name}" for name in (
    "decodePrefixWithBudget_iff", "decodeExactWithBudget_iff", "decodeCheckedWithBudget_iff",
    "decodePrefix_iff", "decodeExact_iff", "decodePrefixWithBudget_mono",
    "decodeExactWithBudget_mono", "decodePrefixWithBudget_restrict",
    "ViewWireSpec.replace_source", "ViewWireSpec.materialize_replace_source",
    "ViewWireSpec.encode_original", "encode_readback", "encode_injective",
    "checkMaps_iff", "Canonical.union_variants", "ViewWireSpec.auth_effect",
    "ViewWireSpec.delta_lookup_source", "View.join_delta_absent", "lookup_complete", "lookup_index",
    "ViewWireSpec.join_variant", "ViewWireSpec.join_zero_iff",
    "ViewWireSpec.header_readback", "ViewWireSpec.map_record_partitions", "ViewWireSpec.count_sources",
    "ViewWireSpec.payload_scope", "runPayload_success", "runPayload_refines",
    "ViewWireSpec.default_allows", "decodePrefixWithBudget_original", "encodeWithBudget_readback",
    "encodeWithBudget_size_le", "decodeExact_of_wellFormed",
))
# Pure envelope code must not gain deployment, runtime, crypto, or state authority.
FORBIDDEN = ("Zcash.Runtime", "Zcash.Validation", "Zcash.Network", "Zcash.Upgrades",
             "Zcash.Primitives", "Zcash.Chain", "Zcash.Accounting", "Zcash.Commitments",
             "Zcash.Transaction.SignatureDigest", "Zcash.Transaction.AuthorizationCommitment")
# Shared field modules import Amount and Arithmetic for other, monetary
# readers. No V7 declaration may use them, even indirectly (kernel check).
FORBIDDEN_IMPORTS = tuple(x for x in FORBIDDEN if x != "Zcash.Accounting")


def matches(prefix: str, name: str) -> bool:
    return name == prefix or name.startswith(prefix + ".")


def checked(command: list[str], cwd: Path) -> str:
    result = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, check=False)
    if result.returncode:
        raise integrity.IntegrityError(f"command failed: {command!r}\n{result.stdout}{result.stderr}")
    return result.stdout


def kernel_reports(names: list[str], module: str) -> dict[str, dict]:
    source = "\n".join(["import Zcash.Meta.V7IntegrityAudit", f"import {module}", "",
                       *("#v7_integrity_audit " + json.dumps(name) for name in names), ""])
    with tempfile.TemporaryDirectory(prefix="zpoon-v7-integrity-") as temporary:
        path = Path(temporary) / "Audit.lean"
        path.write_text(source, encoding="utf-8")
        output = checked([LAKE, "env", "lean", str(path)], ROOT / "lean")
    try:
        records = [json.loads(line) for line in output.splitlines() if line.strip()]
        reports = {row["name"]: row for row in records}
    except (ValueError, KeyError, TypeError) as error:
        raise integrity.IntegrityError(f"invalid kernel audit output: {error}") from error
    if len(reports) != len(records) or set(reports) != set(names):
        raise integrity.IntegrityError("kernel audit did not cover exactly the selected declarations")
    return reports


def paths(export: dict, starts: tuple[str, ...], targets: tuple[str, ...]) -> list[str]:
    policy = {"forbidden": [
        {"id": f"{start}-to-{target}", "from_prefix": start, "to_prefix": target}
        for start in starts for target in targets
    ]}
    return integrity.check_import_graph(export, policy)


def audit() -> dict:
    binding = v7_handoff.context(ROOT)
    package = ROOT / "lean"
    checked([LAKE, "build", FACADE, PROBE, *STABLE, "Zcash.Meta.IntegrityExport",
             "Zcash.Meta.V7IntegrityAudit"], package)
    pure = integrity.export_environment(ROOT, [FACADE], lake=LAKE)
    probe = integrity.export_environment(ROOT, [PROBE], lake=LAKE)
    stable = integrity.export_environment(ROOT, STABLE, lake=LAKE)
    declarations = integrity._export_declarations(pure)
    pure_graph = integrity._module_graph(pure)
    stable_graph = integrity._module_graph(stable)
    probe_graph = integrity._module_graph(probe)
    errors: list[str] = []
    for module, graph in ((FACADE, pure_graph), (PROBE, probe_graph)):
        if module not in graph:
            errors.append(f"missing compiled root {module}")
    for module in STABLE:
        if module not in stable_graph:
            errors.append(f"missing stable compiled root {module}")
    names = sorted(name for name, row in declarations.items()
                   if matches(OWNER, row.get("home_module") or "")
                   and row["kind"] == "thm" and row.get("visibility") == "public")
    missing = sorted(set(PRINCIPAL) - set(names))
    if missing:
        errors.append(f"missing principal public theorems: {missing}")
    if not names:
        errors.append("experimental facade exported no public envelope theorems")
    reports = kernel_reports(names, FACADE) if names else {}
    allowed = set(tomllib.loads((ROOT / "toolchains.lock.toml").read_text())["lean"]["checking"]["permitted_axioms"])
    closure: set[str] = set()
    for name, report in reports.items():
        row = declarations[name]
        if report["directTypeDependencies"] != row["dependencies"]["type"] or report["axioms"] != row["axioms"]:
            errors.append(f"kernel and elaborated export disagree for {name}")
        unallowed = set(report["axioms"]) - allowed
        if unallowed:
            errors.append(f"{name} uses forbidden axioms: {sorted(unallowed)}")
        closure.update(report["kernelDependencies"])
    # Audit all owned code as well as the actual transitive proof closure; generated
    # compiler-lowering helpers are distinguished by the shared exporter.
    checked_names = closure | {name for name, row in declarations.items()
                               if matches(OWNER, row.get("home_module") or "")}
    for name in sorted(checked_names):
        row = declarations.get(name)
        if row:
            unallowed = set(row["axioms"]) - allowed
            if unallowed:
                errors.append(f"{name} uses forbidden axioms: {sorted(unallowed)}")
    for entry in pure.get("integrity_violations", []):
        if entry.get("declaration") in checked_names:
            errors.append(f"runtime integrity violation: {entry}")
    for name in sorted(closure):
        row = declarations.get(name)
        if row and any(matches(prefix, row.get("home_module") or "") for prefix in FORBIDDEN):
            errors.append(f"proof kernel closure reaches forbidden declaration {name} in {row['home_module']}")
    probe_declarations = integrity._export_declarations(probe)
    probe_names = sorted(name for name, row in probe_declarations.items()
                         if row.get("home_module") == PROBE and row.get("visibility") == "public"
                         and row["kind"] in {"defn", "opaque", "thm"})
    if not probe_names:
        errors.append("probe root has no compiled declarations")
    probe_reports = kernel_reports(probe_names, PROBE) if probe_names else {}
    probe_closure: set[str] = set()
    for name, report in probe_reports.items():
        row = probe_declarations[name]
        if report["directTypeDependencies"] != row["dependencies"]["type"] or report["axioms"] != row["axioms"]:
            errors.append(f"probe kernel and elaborated export disagree for {name}")
        probe_closure.update(report["kernelDependencies"])
        unallowed = set(report["axioms"]) - allowed
        if unallowed:
            errors.append(f"{name} uses forbidden axioms: {sorted(unallowed)}")
    for api in ("decodePrefixWithBudget", "decodeExactWithBudget", "decodeCheckedWithBudget",
                "encodeWithBudget", "encode", "runPayload", "View.join"):
        if f"{OWNER}.{api}" not in probe_closure:
            errors.append(f"probe does not consume {api}")
    for entry in probe.get("integrity_violations", []):
        if entry.get("declaration") in probe_closure:
            errors.append(f"probe runtime integrity violation: {entry}")
    for name in sorted(probe_closure):
        row = probe_declarations.get(name)
        if row and any(matches(prefix, row.get("home_module") or "")
                       for prefix in FORBIDDEN if prefix != "Zcash.Runtime"):
            errors.append(f"probe kernel closure reaches forbidden declaration {name} in {row['home_module']}")
    errors += paths(pure, (OWNER,), FORBIDDEN_IMPORTS)
    errors += paths(pure, (f"{OWNER}.Spec",),
                    (f"{OWNER}.Exec", f"{OWNER}.Maps", f"{OWNER}.Proofs",
                     f"{OWNER}.Writer", f"{OWNER}.Layout", f"{OWNER}.Payload"))
    errors += paths(stable, STABLE, (OWNER, "Zcash.Experimental.NU8", PROBE))
    errors += paths(probe, (PROBE,), tuple(x for x in FORBIDDEN_IMPORTS if x != "Zcash.Runtime"))
    # The source relation cannot depend on executable/native success; check the
    # actual module graph as well as exposing its elaborated definitions below.
    selected = {name: {"kind": row["kind"], "homeModule": row["home_module"],
                       "type": row["type"], "premises": row["premises"], "body": row["body"],
                       "dependencies": row["dependencies"], "axioms": row["axioms"],
                       "kernel": reports.get(name)}
                for name, row in sorted(declarations.items())
                if matches(OWNER, row.get("home_module") or "") and row.get("visibility") == "public"}
    if binding != v7_handoff.context(ROOT):
        errors.append("source closure, contract or actual tools changed during audit")
    return {"schema": "zpoon.v7-integrity.v2", "ok": not errors, "binding": binding,
            "principalTheorems": list(PRINCIPAL), "allowedAxioms": sorted(allowed),
            "declarations": selected, "pureImportGraph": pure_graph,
            "probeKernel": probe_reports, "probeImportGraph": probe_graph, "stableImportGraph": stable_graph,
            "violations": sorted(set(errors))}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write JSON audit evidence to this path")
    arguments = parser.parse_args()
    try:
        report = audit()
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"V7 integrity audit failed: {error}", file=sys.stderr)
        return 1
    text = json.dumps(report, sort_keys=True, indent=2) + "\n"
    if arguments.output:
        arguments.output.write_text(text, encoding="utf-8")
        print(f"V7 integrity audit {'passed' if report['ok'] else 'failed'}: {arguments.output}")
    else:
        sys.stdout.write(text)
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
