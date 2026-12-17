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
from lean_header import private_imports, read_header
import v7_handoff

ROOT = Path(__file__).resolve().parents[1]
FACADE = "Zcash.Experimental.NU8"
PROBE = "Zcash.Runtime.WireV7.Probe"
OWNER = "Zcash.Transaction.V7.Envelope"
SHIELDED = "Zcash.Transaction.V7.Shielded"
SHIELDED_PROBE = "Zcash.Runtime.WireV7.ShieldedProbe"
TRANSPARENT = "Zcash.Transaction.V7.Transparent"
TRANSPARENT_PROBE = "Zcash.Runtime.WireV7.TransparentProbe"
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
)) + tuple(f"{SHIELDED}.{name}" for name in (
    "signatureMinimum", "readSignature_iff", "readRecord_iff", "readExact_payload", "RecordSpec.partition",
    "Sapling.decode_iff", "Sapling.BodySpec.cardinality", "Sapling.BodySpec.spend", "Sapling.BodySpec.output",
    "Sapling.BodySpec.binding", "Sapling.encode_source", "Sapling.encode_readback",
    "Sapling.BodySpec.reconstruct", "Sapling.BodySpec.replace_source",
    "Protocol.decode_iff", "Protocol.BodySpec.cardinality", "Protocol.BodySpec.action",
    "Protocol.BodySpec.binding", "Protocol.encode_source", "Protocol.encode_readback",
    "Protocol.BodySpec.reconstruct", "Protocol.BodySpec.replace_source",
    "decodeWithBudget_iff", "decodeWithBudget_mono", "SelectionSpec.coverage", "SelectionSpec.exhaustive",
    "Owner.Original.records", "Owner.Original.balance_source", "opaqueEntries_iff", "Source.saplingSites",
    "Source.protocolSites", "context_index", "context_binding", "context_readback", "project_iff",
    "Checked.reconstruct_original", "decodeWithBudget_original",
)) + tuple(f"{TRANSPARENT}.{name}" for name in (
    "inputMinimum", "pqMinimum", "recordMinimum", "readInput_iff", "readPQ_iff", "readRawRecord_iff",
    "readRecord_iff", "readEffects_iff", "readAuth_iff", "decode_iff", "encode_source", "encode_readback",
    "BodySpec.reconstruct", "BodySpec.replace_source", "decodeWithBudget_iff", "decodeWithBudget_mono",
    "wellFormed_readback", "encode_rejected_iff", "decode_replace_source", "opaqueEntries_iff",
    "Owner.Original.effect_record", "Owner.Original.auth_record", "Owner.Original.balance_source",
    "Owner.Original.effect_prefix", "Owner.Original.auth_prefix", "SelectionSpec.exhaustive",
    "readEffects_budget_bounds", "BodySpec.legacy_pair", "BodySpec.pq_pair", "untouchedEntries_iff",
    "sites_iff", "sites_length", "site_coverage", "site_input_origin", "site_auth_origin",
    "site_auth_original_bytes", "record_span_exact",
    "source_site_relations", "outputs_iff", "outputs_length", "output_origin", "wordIndex_iff",
    "legacyValues_iff", "pqCreation_iff", "pqNonNull_iff", "coinbaseInputs_iff", "pqVariants_iff",
    "legacyVariants_iff", "agrees_iff", "project_iff", "Checked.reconstruct_original", "decodeWithBudget_original",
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
    source = "\n".join(["module", "", "import Zcash.Meta.V7IntegrityAudit",
                       *private_imports(ROOT / "lean", [module]), "",
                       *("#v7_integrity_audit " + json.dumps(name) for name in names), ""])
    with tempfile.TemporaryDirectory(prefix="zpoon-v7-integrity-") as temporary:
        path = Path(temporary) / "Audit.lean"
        path.write_text(source, encoding="utf-8")
        output = checked([v7_handoff.lake_command(), "env", "lean", str(path)], ROOT / "lean")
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


ENVELOPE_CALLS = ("decodePrefixWithBudget", "decodeExactWithBudget", "decodeCheckedWithBudget",
                  "encodeWithBudget", "encode", "runPayload", "View.join")
SHIELDED_CALLS = ("decodeWithBudget", "Sapling.decode", "Protocol.decode", "Projection.reassemble",
                  "Sapling.encode", "Protocol.encode", "Projection.remainder", "spendSites", "actionSites",
                  "saplingBinding", "protocolBinding", "UseSite.context")
TRANSPARENT_CALLS = ("decodeWithBudget", "select", "decode", "readInput", "readPQ", "readRecord",
                     "readEffects", "readAuth", "encode", "Projection.reassemble", "Projection.remainder",
                     "sites", "outputs", "localChecks", "Owner.balance", "Owner.coinbase")


def owned(row):
    return matches("Zcash.Transaction.V7", row.get("home_module") or "")


# Probe helpers, including the dispatchers behind each independent main, are
# private in module mode. Select kernel roots by executable owner, not API.
_PROBE_KINDS = frozenset({"defn", "opaque", "thm"})


def audit_evidence(export, declarations, names):
    """Retain the export fields used by the policy, including non-public closure rows."""
    return {
        "declarations": {
            name: {"kind": row["kind"], "homeModule": row.get("home_module"),
                   "visibility": row.get("visibility"), "axioms": row["axioms"],
                   "typeDigest": integrity.digest(row["type"]),
                   "typeDependencies": row["dependencies"]["type"],
                   "ownedDependencies": row["dependencies"]["owned"]}
            for name, row in sorted(declarations.items()) if name in names
        },
        "integrityViolations": export.get("integrity_violations", []),
    }


def validate_report(report, root):
    """Apply one policy to the producer export and its detached representation."""
    allowed = set(tomllib.loads((root / "toolchains.lock.toml").read_text())["lean"]["checking"]["permitted_axioms"])
    contract = integrity.read_contract(root / "requirements/current-contract.json")
    contract_graph = integrity._module_graph({"modules": contract["import_graph"]})
    declarations = {row["name_text"]: row for row in contract["declarations"]}

    def require(condition, message):
        if not condition:
            raise integrity.IntegrityError("V7 audit: " + message)

    require(report.get("schema") == "zpoon.v7-integrity.v4"
            and report.get("ok") is True and report.get("violations") == []
            and report.get("principalTheorems") == list(PRINCIPAL),
            "missing or failed elaborated audit")
    require(report.get("allowedAxioms") == sorted(allowed), "foreign axiom policy")

    def graph(key, roots, rules):
        value = report.get(key)
        require(isinstance(value, dict) and set(roots) <= value.keys(),
                f"{key}: missing graph or root")
        for module, imports in value.items():
            require(isinstance(module, str) and isinstance(imports, list)
                    and all(isinstance(item, str) and item for item in imports)
                    and len(imports) == len(set(imports)), f"{key}: malformed graph")
            require(all(not matches("Zcash", item) or item in value for item in imports),
                    f"{key}: incomplete graph")
        export = {"modules": [{"module": name, "imports": [{"module": item} for item in imports]}
                              for name, imports in value.items()]}
        for starts, targets in rules:
            violations = paths(export, starts, targets)
            require(not violations, f"{key}: import policy: {violations}")
        # The independent contract fixes the complete reachable graph, not
        # just the roots that happened to survive transmission.
        reachable = {}
        pending = list(roots)
        while pending:
            name = pending.pop()
            if name in contract_graph and name not in reachable:
                reachable[name] = contract_graph[name]
                pending.extend(contract_graph[name])
        require(value == reachable, f"{key}: differs from selected import graph")

    graph("pureImportGraph", (FACADE, f"{OWNER}.Spec", f"{SHIELDED}.Spec",
                              f"{SHIELDED}.ProjectionSpec", f"{TRANSPARENT}.Spec", f"{TRANSPARENT}.ProjectionSpec"), [
        ((OWNER, SHIELDED, TRANSPARENT), FORBIDDEN_IMPORTS),
        ((f"{TRANSPARENT}.Spec", f"{TRANSPARENT}.ProjectionSpec"),
         tuple(f"{TRANSPARENT}.{x}" for x in ("Exec", "Projection", "Writer", "Assembly", "Sites"))),
        ((f"{OWNER}.Spec",), tuple(f"{OWNER}.{x}" for x in
          ("Exec", "Maps", "Proofs", "Writer", "Layout", "Payload"))),
        ((f"{SHIELDED}.Spec", f"{SHIELDED}.ProjectionSpec"),
         tuple(f"{SHIELDED}.{x}" for x in ("Exec", "Projection", "Writer", "Assembly", "Sites"))),
    ])
    graph("stableImportGraph", STABLE, [
        (STABLE, ("Zcash.Transaction.V7", "Zcash.Experimental", "Zcash.Runtime"))])
    # Cross-check direct first-party edges from the supplied source itself.
    # The kernel graph above, not a text scan, remains the import authority.
    for module, imports in report["stableImportGraph"].items():
        if not matches("Zcash", module):
            continue
        path = (root / "lean").joinpath(*module.split(".")).with_suffix(".lean")
        header = read_header(path.read_text())
        require(header.is_module, f"legacy source in stable import closure: {module}")
        source_imports = {edge.module for edge in header.imports if matches("Zcash", edge.module)}
        require(set(source_imports) == {name for name in imports if matches("Zcash", name)},
                f"stable source imports differ from elaborated dependencies: {module}")
    for key, module in (("probeImportGraph", PROBE), ("shieldedProbeImportGraph", SHIELDED_PROBE),
                        ("transparentProbeImportGraph", TRANSPARENT_PROBE)):
        graph(key, (module,), [((module,), tuple(x for x in FORBIDDEN_IMPORTS if x != "Zcash.Runtime"))])

    def evidence(key):
        value = report[key]
        rows = value["declarations"]
        require(isinstance(rows, dict) and rows and isinstance(value["integrityViolations"], list),
                f"{key}: missing declaration evidence")
        for name, row in rows.items():
            require(isinstance(name, str) and name and isinstance(row, dict)
                    and isinstance(row["kind"], str) and isinstance(row["visibility"], str)
                    and (row["homeModule"] is None or isinstance(row["homeModule"], str))
                    and isinstance(row["axioms"], list)
                    and all(isinstance(x, str) for x in row["axioms"])
                    and isinstance(row["typeDependencies"], list)
                    and all(isinstance(x, str) for x in row["typeDependencies"])
                    and isinstance(row["ownedDependencies"], list)
                    and all(isinstance(x, str) for x in row["ownedDependencies"]),
                    f"{key}: malformed declaration")
        return rows, value["integrityViolations"]

    def check_closure(rows, closure, label, module=None):
        require((closure & declarations.keys()) <= rows.keys(),
                f"{label}: missing kernel declaration evidence")
        for name, row in rows.items():
            # The contract disambiguates the executable roots. Generated
            # equations can be first emitted in different importing modules.
            key = module + "#main" if module and name == "main" else name
            expected = declarations.get(key)
            require(expected is not None and row["visibility"] == expected["visibility"]
                    and (row["visibility"] == "generated" or row["homeModule"] == expected["home_module"])
                    and row["kind"] == expected["kind"] and row["typeDigest"] == expected["type_digest"]
                    and set(row["axioms"]) == set(expected["axioms"]),
                    f"{label}: declaration differs from contract: {name}")

    def kernel(name, entry, row, label):
        require(isinstance(entry, dict) and entry.get("name") == name
                and entry.get("axioms") == row["axioms"]
                and entry.get("directTypeDependencies") == row["typeDependencies"]
                and isinstance(entry.get("kernelDependencies"), list)
                and all(isinstance(x, str) and x for x in entry["kernelDependencies"])
                and name in entry["kernelDependencies"]
                and isinstance(entry.get("theoremType"), str) and entry["theoremType"]
                and isinstance(entry.get("typeHash"), str) and entry["typeHash"].isdecimal(),
                f"{label}: inconsistent kernel report for {name}")
        require(set(entry["axioms"]) <= set(allowed), f"{label}: forbidden axioms for {name}")
        return set(entry["kernelDependencies"])

    rows, violations = evidence("pureEvidence")
    selected = report["declarations"]
    expected = {name for name, row in rows.items()
                if matches("Zcash.Transaction.V7", row["homeModule"] or "")
                and row["visibility"] == "public"}
    require(isinstance(selected, dict) and set(selected) == expected and expected,
            "incomplete owned declaration coverage")
    require(set(PRINCIPAL) <= expected and all(rows[name]["kind"] == "thm" for name in PRINCIPAL),
            "missing or retyped principal declaration")
    closure = set()
    for name in expected:
        row, selected_row = rows[name], selected[name]
        require(row["homeModule"] in report["pureImportGraph"]
                and all(selected_row[field] == row[field] for field in ("kind", "homeModule", "axioms"))
                and integrity.digest(selected_row["type"]) == row["typeDigest"]
                and selected_row["dependencies"]["type"] == row["typeDependencies"]
                and selected_row["dependencies"]["owned"] == row["ownedDependencies"],
                f"inconsistent owned declaration {name}")
        require(all(dependency in rows for dependency in row["ownedDependencies"]
                    if matches("Zcash.Transaction.V7", dependency)),
                f"incomplete owned declaration dependencies for {name}")
        if row["kind"] == "thm":
            closure.update(kernel(name, selected_row["kernel"], row, "pure"))
        else:
            require(selected_row["kernel"] is None, f"unexpected kernel report for {name}")
    contracted = {name for name, row in declarations.items() if owned(row)}
    require(contracted <= rows.keys(), "incomplete owned declaration coverage against contract")
    check_closure(rows, closure, "pure")
    checked = closure | {name for name, row in rows.items()
                         if matches("Zcash.Transaction.V7", row["homeModule"] or "")}
    for name in checked & rows.keys():
        require(set(rows[name]["axioms"]) <= set(allowed), f"forbidden axioms for {name}")
    for name in closure & rows.keys():
        require(not any(matches(prefix, rows[name]["homeModule"] or "") for prefix in FORBIDDEN),
                f"pure kernel closure reaches forbidden declaration {name}")
    require(not any(entry.get("declaration") in checked for entry in violations),
            "pure runtime integrity violation")

    for key, evidence_key, module, owner, calls in (
        ("probeKernel", "probeEvidence", PROBE, OWNER, ENVELOPE_CALLS),
        ("shieldedProbeKernel", "shieldedProbeEvidence", SHIELDED_PROBE, SHIELDED, SHIELDED_CALLS),
        ("transparentProbeKernel", "transparentProbeEvidence", TRANSPARENT_PROBE, TRANSPARENT, TRANSPARENT_CALLS),
    ):
        rows, violations = evidence(evidence_key)
        reports = report[key]
        expected = {name for name, row in rows.items()
                    if row["homeModule"] == module and row["kind"] in _PROBE_KINDS}
        contracted = {"main" if name == module + "#main" else name
                      for name, row in declarations.items()
                      if row["home_module"] == module and row["kind"] in _PROBE_KINDS}
        require("main" in expected and len(expected) > 1
                and isinstance(reports, dict) and set(reports) == expected == contracted,
                f"{key}: incomplete probe-root reports")
        closure = set()
        for name in expected:
            closure.update(kernel(name, reports[name], rows[name], key))
        check_closure(rows, closure, key, module)
        require({f"{owner}.{call}" for call in calls} <= set(reports["main"]["kernelDependencies"]),
                f"{key}: missing deployed dependencies")
        for name in closure & rows.keys():
            require(not any(matches(prefix, rows[name]["homeModule"] or "")
                            for prefix in FORBIDDEN if prefix != "Zcash.Runtime"),
                    f"{key}: kernel closure reaches forbidden declaration {name}")
        require(not any(entry.get("declaration") in closure for entry in violations),
                f"{key}: probe runtime integrity violation")


def audit() -> dict:
    binding = v7_handoff.context(ROOT)
    package = ROOT / "lean"
    lake = binding["toolchain"]["command"]
    checked([lake, "build", FACADE, PROBE, SHIELDED_PROBE, TRANSPARENT_PROBE, *STABLE, "Zcash.Meta.IntegrityExport",
             "Zcash.Meta.V7IntegrityAudit"], package)
    pure = integrity.export_environment(ROOT, [FACADE], lake=lake)
    stable = integrity.export_environment(ROOT, STABLE, lake=lake)
    declarations = integrity._export_declarations(pure)
    pure_graph = integrity._module_graph(pure)
    stable_graph = integrity._module_graph(stable)
    names = sorted(name for name, row in declarations.items()
                   if owned(row) and row["kind"] == "thm" and row.get("visibility") == "public")
    reports = kernel_reports(names, FACADE)
    allowed = tomllib.loads((ROOT / "toolchains.lock.toml").read_text())["lean"]["checking"]["permitted_axioms"]
    checked_names = {name for name, row in declarations.items() if owned(row)}
    for entry in reports.values():
        checked_names.update(entry["kernelDependencies"])
    probe_reports, probe_graph, probe_evidence = audit_probe(PROBE)
    shielded_reports, shielded_graph, shielded_evidence = audit_probe(SHIELDED_PROBE)
    transparent_reports, transparent_graph, transparent_evidence = audit_probe(TRANSPARENT_PROBE)
    selected = {name: {"kind": row["kind"], "homeModule": row["home_module"],
                       "type": row["type"], "premises": row["premises"], "body": row["body"],
                       "dependencies": row["dependencies"], "axioms": row["axioms"],
                       "kernel": reports.get(name)}
                for name, row in sorted(declarations.items())
                if owned(row) and row.get("visibility") == "public"}
    if binding != v7_handoff.context(ROOT):
        raise integrity.IntegrityError("source closure, contract or actual tools changed during audit")
    evidence_names = checked_names | {
        dependency for name in checked_names if name in declarations
        for dependency in declarations[name]["dependencies"]["owned"]
        if matches("Zcash.Transaction.V7", dependency)
    }
    report = {"schema": "zpoon.v7-integrity.v4", "ok": True, "binding": binding,
              "principalTheorems": list(PRINCIPAL), "allowedAxioms": sorted(allowed),
              "declarations": selected, "pureImportGraph": pure_graph,
              "probeKernel": probe_reports, "probeImportGraph": probe_graph, "stableImportGraph": stable_graph,
              "shieldedProbeKernel": shielded_reports, "shieldedProbeImportGraph": shielded_graph,
              "transparentProbeKernel": transparent_reports, "transparentProbeImportGraph": transparent_graph,
              "transparentProbeEvidence": transparent_evidence,
              "pureEvidence": audit_evidence(pure, declarations, evidence_names),
              "probeEvidence": probe_evidence, "shieldedProbeEvidence": shielded_evidence,
              "violations": []}
    validate_report(report, ROOT)
    return report


def audit_probe(module):
    probe = integrity.export_environment(ROOT, [module], lake=v7_handoff.lake_command())
    graph = integrity._module_graph(probe)
    declarations = integrity._export_declarations(probe)
    names = sorted(name for name, row in declarations.items()
                   if row.get("home_module") == module and row["kind"] in _PROBE_KINDS)
    reports = kernel_reports(names, module)
    closure = {dep for row in reports.values() for dep in row["kernelDependencies"]}
    return reports, graph, audit_evidence(probe, declarations, closure | set(names))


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
