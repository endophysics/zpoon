"""Project the authoritative provision, claim, primitive, and scenario registrations."""
from __future__ import annotations

from collections import defaultdict
from collections.abc import Iterable, Mapping
from typing import Any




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


def _claims(rows: Iterable[dict], direction: str) -> dict:
    selected = [claim for claim in rows if claim["role"]["direction"] == direction]
    label = "forward refinement" if direction == "forward" else "converse refinement"
    return {"claims": selected, "gap": None if selected else f"No selected {label} theorem for this operation."}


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

SELECTED_CLAIMS_POINTER = "requirements/current-contract.json#claims"


def _selected_statement(claim: Mapping[str, Any], selected_claims: Mapping[str, dict] | None) -> dict:
    """Expose only statement data from the selected, already-elaborated contract."""
    claim_id = claim["id"]
    if selected_claims is None:
        return {
            "status": "not_supplied",
            "pointer": SELECTED_CLAIMS_POINTER,
            "reason": "No selected contract claim map was supplied to this projection.",
        }
    selected = selected_claims.get(claim_id)
    if not isinstance(selected, Mapping):
        return {
            "status": "not_present",
            "pointer": SELECTED_CLAIMS_POINTER,
            "reason": "This authored claim is not present in the selected contract.",
        }
    if selected.get("declaration") != claim["declaration"]:
        return {
            "status": "not_selected",
            "pointer": SELECTED_CLAIMS_POINTER,
            "reason": (
                f"Selected declaration {selected.get('declaration')!r} does not match "
                f"authored declaration {claim['declaration']!r}."
            ),
        }
    premises = selected.get("premises")
    dependencies = selected.get("statement_dependencies")
    if not isinstance(premises, list) or not isinstance(dependencies, list):
        return {
            "status": "malformed",
            "pointer": SELECTED_CLAIMS_POINTER,
            "reason": "The selected claim lacks elaborated premise or dependency metadata.",
        }
    return {
        "status": "selected",
        "pointer": SELECTED_CLAIMS_POINTER,
        "premises": premises,
        "statement_dependencies": dependencies,
    }


def _logical_premises(projected_claims: Iterable[dict]) -> list[dict]:
    """Keep theorem binders distinct from application and primitive assumptions."""
    rows: list[dict] = []
    seen: set[str] = set()
    for claim in projected_claims:
        claim_id = claim["id"]
        if claim_id in seen:
            continue
        seen.add(claim_id)
        rows.append({
            "claim": claim_id,
            "declaration": claim["declaration"],
            "authored_scope": claim["scope"],
            "selected_statement": claim["selected_statement"],
        })
    return rows


def view(
    model: dict,
    selected: dict | None = None,
    *,
    selected_claims: Mapping[str, dict] | None = None,
) -> dict:
    """Resolve only authored operation scopes, theorem roles, and provision links.

    Rule ownership is navigation: it neither associates a provision with every
    operation nor supplies a theorem premise.  The role registry, rather than
    theorem names or legacy claim kinds, determines every refinement direction.
    """
    scope = model if selected is None else selected
    rules = {row["id"]: row for row in scope["rules"]}
    claims = {row["id"]: row for rule in model["rules"] for row in rule["claims"]}
    scenarios = {row["id"]: row for row in scope["scenarios"]}
    sources = {row["id"]: row for row in model["sources"]}
    labels = [row["label"] for row in model["upgrade_identities"]]

    def eras(upgrades):
        if upgrades == ["experimental"]:
            return []
        return labels if upgrades == ["all"] else upgrades

    deployment_index = model["semantics_deployments"]
    primitive_assumptions = {
        assumption["kind"]: assumption["id"]
        for assumption in model["historical_primitives"]["shared"]["assumptions"]
    }

    roles_by_operation = defaultdict(list)
    for role in model["theorem_roles"]:
        roles_by_operation[role["operation"]].append(role)

    owner_obligations = defaultdict(list)
    for row in scope["obligations"]:
        for owner in row["rules"]:
            owner_obligations[owner].append(row["id"])
    by_rule = defaultdict(list)
    exact_links = defaultdict(list)
    operations = []
    for operation in scope["operations"]:
        rule = rules[operation["rule"]]
        assurance = operation.get("assurance", {})
        application_conditions = assurance.get(
            "applicability",
            operation.get("application_conditions", operation["definition_scope"]),
        )
        formats = operation.get("transaction_formats")
        applicable = eras(operation["upgrades"])
        linked = [scenarios[name] for name in rule["scenarios"] if name in scenarios and
                  (operation["upgrades"] == scenarios[name]["upgrades"] or
                   not set(applicable).isdisjoint(eras(scenarios[name]["upgrades"])))]
        evidenced_deployments = [deployment_index[name] for name in dict.fromkeys(s.get("selector") for s in linked)
                                 if name in deployment_index]
        projected_claims = [
            {
                **claims[role["claim"]],
                "role": role,
                "selected_statement": _selected_statement(claims[role["claim"]], selected_claims),
            }
            for role in roles_by_operation[operation["id"]]
        ]
        lean = [row["declaration"] for row in operation["executors"] if row["kind"] == "lean"]
        native = [row for row in operation["executors"] if row["kind"] == "native"]
        definition = _definition(operation)
        bindings = operation.get("provisions", [])
        by_rule[rule["id"]].append(operation["id"])
        for binding in bindings:
            exact_links[binding["obligation"]].append({
                "operation": operation["id"],
                "locator": binding["locator"],
                "definition": definition,
            })
        operations.append({
            "id": operation["id"], "rule": rule["id"], "subject": operation["subject"],
            "obligations": list(dict.fromkeys(binding["obligation"] for binding in bindings)),
            "owner_obligations": owner_obligations[rule["id"]],
            "provisions": bindings,
            "pin_locators": [sources[name]["locator"] for name in rule["source_refs"]],
            "applicability": {"revision": operation["revision"], "era_labels": applicable,
                              "transaction_formats": {
                                  "kind": "unclassified" if formats is None else
                                  "listed" if formats else "not-format-specific",
                                  "versions": formats,
                              },
                              "conditions": application_conditions,
                              "registered_evidence_deployments": evidenced_deployments},
            "semantics": definition,
            "execution": {"lean": lean, "native": native,
                          "gap": None if lean or native else "No selected implementation for this operation."},
            "refinement": {"forward": _claims(projected_claims, "forward"),
                           "converse": _claims(projected_claims, "converse")},
            "properties": [claim for claim in projected_claims if claim["role"]["direction"] == "none"],
            "premises": {
                "logical": _logical_premises(projected_claims),
                "application": application_conditions,
                "application_assumption_refs": (
                    [primitive_assumptions["projection"]] if native else []
                ),
                "primitive": (
                    {
                        "correctness": [primitive_assumptions["native-truth"]],
                        "realizability": [primitive_assumptions["completeness"]],
                    } if native else {}
                ),
                "authored_assumptions": assurance.get("remaining_assumptions", []),
                "owner_navigation": rule["native_premises"],
                "evidence_limits": {
                    "operation": operation["unknown_gaps"],
                    "primitive": [
                        primitive_assumptions[kind]
                        for kind in ("availability", "independence")
                    ] if native else [],
                },
            },
            "shared_dependencies": assurance.get("common_dependencies", []),
            "evidence": _evidence(linked, assurance),
            "remaining_work": operation["unknown_gaps"],
            "discrepancies": rule.get("discrepancies", []),
        })

    obligations = []
    for row in scope["obligations"]:
        links = exact_links[row["id"]]
        linked_locators = {link["locator"] for link in links}
        missing_locators = [provision["locator"] for provision in row["provisions"]
                            if provision["locator"] not in linked_locators]
        definitions = [link["definition"] for link in links]
        if "exclusion" in row:
            definition_status = {"kind": "excluded", "scope": row["exclusion"]}
            definition_gap = f"Excluded from this catalog scope: {row['exclusion']}"
        elif not links:
            definition_status = {"kind": "missing", "scope": row["scope"]}
            definition_gap = (
                "No exact operation-to-provision link is registered for this obligation; "
                "rule-owner navigation is reported separately and does not credit it."
            )
        elif missing_locators:
            definition_status = {"kind": "incomplete", "scope": row["scope"],
                                 "missing_locators": missing_locators}
            definition_gap = "No exact operation link is registered for every pinned provision."
        elif any(definition["kind"] == "missing" for definition in definitions):
            definition_status = {"kind": "missing", "scope": row["scope"]}
            definition_gap = "A linked operation has no selected definition."
        elif any(definition["kind"] == "abstract-contract" for definition in definitions):
            definition_status = {"kind": "abstract-contract", "scope": row["scope"]}
            definition_gap = "Linked operations use an abstract contract rather than a concrete definition."
        else:
            definition_status = {"kind": "defined", "scope": row["scope"]}
            definition_gap = None
        obligations.append({
            "id": row["id"], "subject": row["subject"], "support": row["support"],
            "exclusion": row.get("exclusion"), "provisions": row["provisions"],
            "normative_scope": row["scope"], "rules": row["rules"],
            "operations": list(dict.fromkeys(link["operation"] for link in links)),
            "owner_operations": [name for owner in row["rules"] for name in by_rule.get(owner, ())],
            "provision_links": links,
            "unlinked_provision_locators": missing_locators,
            "definition_status": definition_status,
            "definition_gap": definition_gap,
            "remaining_work": row["unknown_gaps"],
        })
    result = {
        "operations": operations, "obligations": obligations,
        "rules": [{"id": rule["id"], "applicable_eras": eras(rule["upgrades"]),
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
    return "; ".join(
        f"`{claim['declaration']}` ({claim['role']['role'].replace('_', ' ')}; "
        f"authored scope: {_cell(claim['scope'])})"
        for claim in claims
    ) or "—"


def render(model: dict) -> list[str]:
    inventory = view(model)
    lines = ["", "## Semantics and refinement", "",
             "Use `query --semantics` with the usual filters for exact provisions, evidence deployments, "
             "operation applicability, selected-contract theorem binders, separately named application/primitive/evidence "
             "limits, and authored proof scopes. Era labels and listed representation families do not assert that "
             "every listed format is admitted in every listed era. For contextual format admission, see "
             "`operation:transaction:historical-version-format`. A missing format annotation does not mean all "
             "formats are covered.", "",
             "Forward and converse columns come only from the operation-scoped role registry. A scoped equivalence can "
             "appear in both without establishing completeness of a larger transition. Source, executable, "
             "representation, and schedule properties remain in the final column. Required evidence is a plan, "
             "not a passing observation.", "",
             "| Operation | Source and execution | Forward | Converse | Properties |", "|---|---|---|---|---|"]
    for row in inventory["operations"]:
        definition = row["semantics"]
        source = (f"`{definition['declaration']}` ({definition['kind']})"
                  if "declaration" in definition else definition["kind"])
        implementations = [kind for kind in ("lean", "native") if row["execution"][kind]]
        execution = " / ".join(kind.title() for kind in implementations) or "absent"
        forward, converse = row["refinement"]["forward"]["claims"], row["refinement"]["converse"]["claims"]
        properties = _theorems(row["properties"])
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
