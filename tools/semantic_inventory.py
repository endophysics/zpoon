"""Project the authoritative provision, claim, primitive, and scenario registrations."""
from __future__ import annotations

from collections import defaultdict
from collections.abc import Iterable
from typing import Any


FORWARD = frozenset({"soundness", "equivalence", "projection-fidelity", "executable-refinement", "schedule-refinement"})
CONVERSE = frozenset({"completeness", "equivalence"})


def backlog(rows: Any, rule_ids: set[str]) -> list[dict]:
    """Validate authored dependency order and rule references; never drop unresolved work."""
    if not isinstance(rows, list) or not rows:
        raise ValueError("semantics backlog must be a nonempty ordered list")
    seen: set[str] = set()
    for row in rows:
        if (not isinstance(row, dict) or set(row) != {"id", "depends_on", "rules", "gap"}
                or not isinstance(row["id"], str) or not row["id"] or row["id"] in seen
                or not isinstance(row["gap"], str) or not row["gap"]):
            raise ValueError("invalid or duplicate semantics backlog item")
        for field, allowed in (("depends_on", seen), ("rules", rule_ids)):
            links = row[field]
            if (not isinstance(links, list) or any(not isinstance(item, str) for item in links)
                    or len(links) != len(set(links)) or not set(links) <= allowed
                    or field == "rules" and not links):
                raise ValueError(f"semantics backlog {row['id']} has invalid or out-of-order {field}")
        seen.add(row["id"])
    return rows


def _claims(rows: Iterable[dict], kinds: frozenset[str], direction: str) -> dict:
    selected = [claim for claim in rows if claim["kind"] in kinds]
    return {"claims": selected, "gap": None if selected else f"No selected {direction} theorem for this operation."}


def _definition(operation: dict) -> dict:
    definition = operation["definition"]
    if "exclusion" in operation:
        return {"kind": "excluded", "scope": operation["exclusion"]}
    if definition is None:
        return {"kind": "missing", "scope": operation["definition_scope"]}
    declaration = definition["declaration"]
    return {"kind": definition.get("meaning", "concrete"), "declaration": declaration,
            "scope": operation["definition_scope"]}


def _evidence(scenarios: list[dict], assurance: dict) -> dict:
    registered = defaultdict(list)
    for scenario in scenarios:
        level = {"historical": "integration", "offline": "integration", "seeded": "integration",
                 "control": "control"}.get(scenario["mode"], "component" if scenario.get("selector") else "unselected")
        if scenario.get("gate") == "historical-adversarial":
            level = "component_and_countermodel_gate"
        registered[level].append({"scenario": scenario["id"], "selector": scenario.get("selector"),
                                  "gate": scenario.get("gate"), "required_families": scenario["required_families"]})
    for evidence in assurance.get("evidence", []):
        registered[evidence["kind"]].append(evidence)
    return dict(registered)


def view(model: dict, selected: dict | None = None) -> dict:
    """Resolve claims only at their registered operation scope, not owner-wide.

    Provision and operation associations are navigation, not coverage proofs.
    Applicability from execution profiles describes registered evidence deployments;
    it is not a theorem that they or any other network have accepted ancestry.
    """
    scope = model if selected is None else selected
    rules = {row["id"]: row for row in scope["rules"]}
    claims = {row["id"]: row for rule in model["rules"] for row in rule["claims"]}
    scenarios = {row["id"]: row for row in scope["scenarios"]}
    sources = {row["id"]: row for row in model["sources"]}
    labels = [row["label"] for row in model["upgrade_identities"]]
    deployment_index = model["semantics_deployments"]
    obligation_ids = defaultdict(list)
    provision_index = {row["id"]: row["provisions"] for row in scope["obligations"]}
    by_rule = defaultdict(list)
    for row in scope["obligations"]:
        for owner in row["rules"]:
            obligation_ids[owner].append(row["id"])
    operations = []
    for operation in scope["operations"]:
        rule = rules[operation["rule"]]
        assurance = operation.get("assurance", {})
        applicable = labels if operation["upgrades"] == ["all"] else operation["upgrades"]
        linked = [scenarios[name] for name in rule["scenarios"] if name in scenarios and
                  ("all" in scenarios[name]["upgrades"] or not set(applicable).isdisjoint(scenarios[name]["upgrades"]))]
        evidenced_deployments = [deployment_index[name] for name in dict.fromkeys(s.get("selector") for s in linked)
                                 if name in deployment_index]
        selected_claims = [claims[claim] for claim in operation["claims"]]
        lean = [row["declaration"] for row in operation["executors"] if row["kind"] == "lean"]
        native = [row for row in operation["executors"] if row["kind"] == "native"]
        definition = _definition(operation)
        formats = operation.get("transaction_formats")
        by_rule[rule["id"]].append(operation["id"])
        operations.append({
            "id": operation["id"], "rule": rule["id"], "subject": operation["subject"],
            "obligations": obligation_ids[rule["id"]],
            "provisions": assurance.get("provisions") or [
                {"obligation": identifier, "locator": provision["locator"]}
                for identifier in obligation_ids[rule["id"]] for provision in provision_index[identifier]
            ],
            "pin_locators": [sources[name]["locator"] for name in rule["source_refs"]],
            "applicability": {"revision": operation["revision"], "era_labels": applicable,
                              "transaction_formats": {
                                  "kind": "unclassified" if formats is None else
                                  "listed" if formats else "not-format-specific",
                                  "versions": formats,
                              },
                              "conditions": assurance.get("applicability", operation["definition_scope"]),
                              "registered_evidence_deployments": evidenced_deployments},
            "semantics": definition,
            "execution": {"lean": lean, "native": native,
                          "gap": None if lean or native else "No selected implementation for this operation."},
            "refinement": {"forward": _claims(selected_claims, FORWARD, "forward refinement"),
                           "converse": _claims(selected_claims, CONVERSE, "converse refinement")},
            "properties": [c for c in selected_claims if c.get("properties") or c["kind"] == "property"],
            "external_premises": list(dict.fromkeys([*rule["native_premises"], *assurance.get("remaining_assumptions", [])])),
            "shared_dependencies": assurance.get("common_dependencies", []),
            "evidence": _evidence(linked, assurance),
            "remaining_work": operation["unknown_gaps"],
            "discrepancies": rule.get("discrepancies", []),
        })
    obligations = [{
        "id": row["id"], "subject": row["subject"], "provisions": row["provisions"],
        "normative_scope": row["scope"], "rules": row["rules"],
        "operations": [name for owner in row["rules"] for name in by_rule.get(owner, ())],
        "definition_gap": None if any(owner in by_rule for owner in row["rules"])
        else "No scoped operation is registered for this provision in the selected view.",
        "remaining_work": row["unknown_gaps"],
    } for row in scope["obligations"]]
    result = {
        "operations": operations, "obligations": obligations,
        "rules": [{"id": rule["id"], "applicable_eras": labels if rule["upgrades"] == ["all"] else rule["upgrades"],
                   "scope_limit": rule["incomplete_reason"], "unresolved_dependencies": [
                       edge for edge in rule["depends_on"] if edge["status"] == "unresolved"],
                   "rule_level_registrations": {"definitions": rule["spec"], "implementation": rule["exec"],
                                                "claims": rule["claims"], "native_premises": rule["native_premises"]},
                   "operations": by_rule[rule["id"]]} for rule in rules.values()],
        "source_classification_open": [row["id"] for row in scope["sources"] if row["classification"] == "unresolved"],
        "historical_primitives": model["historical_primitives"], "backlog": model["semantics_backlog"],
    }
    if "missing" in scope:
        result["missing"] = scope["missing"]
    return result


def _cell(text: str) -> str:
    return text.replace("|", r"\|").replace("\n", " ")


def _theorems(claims: list[dict]) -> str:
    return "; ".join(f"`{claim['declaration']}` ({_cell(claim['scope'])})" for claim in claims) or "—"


def render(model: dict) -> list[str]:
    inventory = view(model)
    lines = ["", "## Semantics and refinement", "",
             "Use `query --semantics` with the usual filters for exact provisions, evidence deployments, "
             "operation applicability, declared external premises, and proof scopes. Era labels are not ancestry claims. "
             "A missing format annotation does not mean all formats are covered.", "",
             "Forward and converse columns describe only the named theorem's scope. A scoped equivalence can "
             "appear in both without establishing completeness of a larger transition. A dash means no selected theorem. "
             "Required evidence is a plan, not a passing observation.", "",
             "| Operation | Source and execution | Forward | Converse | Properties |", "|---|---|---|---|---|"]
    for row in inventory["operations"]:
        definition = row["semantics"]
        source = (f"`{definition['declaration']}` ({definition['kind']})"
                  if "declaration" in definition else definition["kind"])
        implementations = [kind for kind in ("lean", "native") if row["execution"][kind]]
        execution = " / ".join(kind.title() for kind in implementations) or "absent"
        forward, converse = row["refinement"]["forward"]["claims"], row["refinement"]["converse"]["claims"]
        properties = "; ".join(
            f"`{prop}`" for prop in sorted({prop for claim in row["properties"] for prop in claim.get("properties", [])})
        ) or "—"
        lines.append(f"| `{row['id']}` | {source}; execution: {execution} | "
                     f"{_theorems(forward)} | {_theorems(converse)} | {properties} |")
    lines.extend(["", "### External historical premises", "",
                  "`HistoricalPrimitives` names interpreted operations, not proved native implementations. "
                  "Bound successful results have assumed meanings; completeness/realizability of successful results is separate. "
                  "Unavailable providers and operational failure are not invalid consensus inputs. Candidate and reference can "
                  "share dependencies; an observed agreement is not an implementation proof. The complete field/job/route "
                  "inventory is in `query --semantics`.", ""])
    for row in inventory["historical_primitives"]["shared"]["assumptions"]:
        lines.append(f"- `{row['id']}` ({row['status']}): {_cell(row['statement'])}")
    lines.extend(["", "### Remaining semantic work (dependency order)", "",
                  "Unclassified source material remains open independently of missing implementations of reviewed provisions. "
                  "See `query --semantics --missing` and `query --source` for the provision inventory.", ""])
    for row in inventory["backlog"]:
        after = f" After {', '.join(f'`{value}`' for value in row['depends_on'])}." if row["depends_on"] else ""
        lines.append(f"- **{row['id']}** — {row['gap']}{after} "
                     + ", ".join(f"`{value}`" for value in row["rules"]) + ".")
    return lines
