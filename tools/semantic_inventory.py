"""Project the authoritative provision, claim, primitive, and scenario registrations."""
from __future__ import annotations

from collections import Counter, defaultdict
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


def _definition(operation: dict, rule: dict) -> dict:
    definition = operation["definition"]
    if "exclusion" in operation:
        return {"kind": "excluded", "scope": operation["exclusion"]}
    if definition is None:
        return {"kind": "missing", "scope": operation["definition_scope"]}
    result = {"kind": definition.get("meaning", "concrete"), "declaration": definition["declaration"],
              "scope": operation["definition_scope"]}
    if "application_module" in definition:
        result.update(application_module=definition["application_module"], rule_specifications=rule["spec"])
    return result


def _evidence(scenarios: list[dict], assurance: dict, observations: Mapping[str, dict]) -> dict:
    registered = defaultdict(list)
    for scenario in scenarios:
        level = {"historical": "integration", "offline": "integration", "seeded": "integration",
                 "control": "control"}.get(scenario["mode"], "component" if scenario.get("selector") else "unselected")
        if scenario.get("gate") == "historical-adversarial":
            level = "component_and_countermodel_gate"
        selector = scenario.get("selector") or scenario.get("gate")
        registered[level].append({"scenario": scenario["id"], "selector": scenario.get("selector"),
                                  "gate": scenario.get("gate"), "required_families": scenario["required_families"],
                                  "observation": observations.get(scenario["id"], {
                                      "status": "not-executed-here" if selector else "unselected",
                                  })})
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
        "axioms": selected.get("axioms", []),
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


def _route_indexes(model: dict, operations: list[dict], route_filter: str | None) -> tuple[dict, dict]:
    route_scope = model["route_scope"]
    routes = {route["id"]: route for route in route_scope["routes"]}
    if route_filter is not None and route_filter not in routes:
        raise ValueError(f"unknown assurance route {route_filter}")
    jobs = {job["id"]: job for job in model["historical_primitives"]["jobs"]}
    by_operation = defaultdict(list)
    operation_ids = {row["id"] for row in operations}
    for use in route_scope["uses"]:
        if route_filter is not None and use["route"] != route_filter:
            continue
        route = routes[use["route"]]
        for operation in use["operations"]:
            if operation not in operation_ids:
                continue
            by_operation[operation].append({
                "route": route["id"],
                "scope": use["scope"],
                "formal_link": use["formal_link"],
                "adoption": {key: route[key] for key in ("entrypoints", "adoption", "applicability")},
                "boundary": {
                    "external_per_input_jobs": [jobs[job] for job in use["external_jobs"]],
                    "offline_ffi": route["ffi"],
                    "compiled_host": route["host"],
                },
                "evidence": {
                    "status": "not-executed-here",
                    "reason": "Operation/scenario registration does not bind an execution observation to this route.",
                },
            })
    return routes, by_operation


def _formal(semantics: dict, execution: dict, refinement: dict, properties: list[dict]) -> dict:
    forward, converse = refinement["forward"]["claims"], refinement["converse"]["claims"]
    converse_by_id = {row["id"]: row for row in converse}
    assures = defaultdict(dict)
    for row in (*forward, *converse, *properties):
        for label in row["role"].get("assures", []):
            assures[label].setdefault(row["id"], row)
    return {
        "definition": semantics,
        "implementation": execution,
        "soundness": refinement["forward"],
        "completeness": refinement["converse"],
        "equivalence": [
            {"claim": row["id"], "declaration": row["declaration"], "scope": row["scope"],
             "forward": row["role"], "converse": converse_by_id[row["id"]]["role"]}
            for row in forward if row["id"] in converse_by_id and row["kind"] == "equivalence"
        ],
        "constructive_realization": list(assures["constructive-realization"].values()),
        "state_preservation": list(assures["state-preservation"].values()),
        "session_composition": list(assures["session-composition"].values()),
        "properties": properties,
    }


def view(
    model: dict,
    selected: dict | None = None,
    *,
    selected_claims: Mapping[str, dict] | None = None,
    route: str | None = None,
    observations: Mapping[str, dict] | None = None,
) -> dict:
    """Resolve only authored operation scopes, theorem roles, and provision links.

    Rule ownership is navigation: it neither associates a provision with every
    operation nor supplies a theorem premise.  The role registry, rather than
    theorem names or legacy claim kinds, determines every refinement direction.
    """
    scope = model if selected is None else selected
    observations = {} if observations is None else observations
    route_profiles, by_operation = _route_indexes(model, scope["operations"], route)
    provision_index = {
        (row["id"], provision["locator"]): provision
        for row in model["obligations"] for provision in row["provisions"]
    }
    rules = {row["id"]: row for row in scope["rules"]}
    claims = {row["id"]: row for rule in model["rules"] for row in rule["claims"]}
    scenarios = {row["id"]: row for row in scope["scenarios"]}
    sources = {row["id"]: row for row in model["sources"]}
    discrepancies = {row["id"]: row for row in model["discrepancies"]}
    labels = [row["label"] for row in model["upgrade_identities"]]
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
        applicable = labels if operation["upgrades"] == ["all"] else operation["upgrades"]
        linked = [scenarios[name] for name in rule["scenarios"] if name in scenarios and
                  ("all" in scenarios[name]["upgrades"] or not set(applicable).isdisjoint(scenarios[name]["upgrades"]))]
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
        definition = _definition(operation, rule)
        bindings = operation.get("provisions", [])
        operation_routes = by_operation.get(operation["id"], [])
        execution = {"lean": lean, "native": native,
                     "gap": None if lean or native else "No selected implementation for this operation."}
        refinement = {"forward": _claims(projected_claims, "forward"),
                      "converse": _claims(projected_claims, "converse")}
        properties = [claim for claim in projected_claims if claim["role"]["direction"] == "none"]
        by_rule[rule["id"]].append(operation["id"])
        for binding in bindings:
            exact_links[binding["obligation"]].append({
                "operation": operation["id"],
                "locator": binding["locator"],
                "definition": definition,
            })
        operations.append({
            "id": operation["id"], "rule": rule["id"], "subject": operation["subject"],
            "support": operation["support"],
            "routes": operation_routes,
            "obligations": list(dict.fromkeys(binding["obligation"] for binding in bindings)),
            "owner_obligations": owner_obligations[rule["id"]],
            "provisions": [{**binding, **provision_index[binding["obligation"], binding["locator"]]}
                           for binding in bindings],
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
            "execution": execution,
            "refinement": refinement,
            "properties": properties,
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
            "evidence": _evidence(linked, assurance, observations),
            "remaining_work": operation["unknown_gaps"],
            "discrepancies": [discrepancies[name] for name in rule.get("discrepancies", [])],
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
            "scope_reason": model["route_scope"]["obligation_reasons"].get(row["id"]),
        })
    result = {
        "operations": operations, "obligations": obligations,
        "route_profiles": {route: route_profiles[route]} if route is not None else route_profiles,
        "selected_route": route,
        "milestone": model["route_scope"]["milestone"],
        "rules": [{"id": rule["id"], "applicable_eras": labels if rule["upgrades"] == ["all"] else rule["upgrades"],
                   "scope_limit": rule["incomplete_reason"], "unresolved_dependencies": [
                       edge for edge in rule["depends_on"] if edge["status"] == "unresolved"],
                   "rule_level_registrations": {"definitions": rule["spec"], "implementation": rule["exec"],
                                                "claims": rule["claims"], "native_premises": rule["native_premises"]},
                   "operations": by_rule[rule["id"]]} for rule in rules.values()],
        "source_classification_open": [row["id"] for row in scope["sources"] if row["classification"] == "unresolved"],
        "source_review_open": [{key: row[key] for key in ("id", "kind", "locator", "rationale", "line_start", "line_end")
                                if key in row}
                               for row in scope["sources"] if row["classification"] == "unresolved"],
        "historical_primitives": model["historical_primitives"], "backlog": model["semantics_backlog"],
    }
    if "missing" in scope:
        result["missing"] = scope["missing"]
    return result


def report(inventory: dict, topic: str, *, delivery: list[dict] = ()) -> dict:
    """Select a report rather than changing the scope of any formal result."""
    operations = inventory["operations"]
    if topic == "directions":
        route = inventory["selected_route"]
        result = {}
        for row in operations:
            uses = row["routes"]
            if route is not None:
                if not uses:
                    continue
                use, = uses
                if use["formal_link"] == "not-registered":
                    result[row["id"]] = {"route": route, "formal_link": "not-registered", "scope": use["scope"]}
                    continue
            result[row["id"]] = {
                **_formal(row["semantics"], row["execution"], row["refinement"], row["properties"]),
                "route": route,
                "formal_link": uses[0]["formal_link"] if route is not None else "operation",
            }
        return result
    if topic == "routes":
        return {"milestone": inventory["milestone"], "profiles": inventory["route_profiles"],
                "operations": {row["id"]: {"routes": row["routes"], "provisions": row["provisions"],
                                            "applicability": row["applicability"], "support": row["support"],
                                            "selected_interpretation": row["semantics"],
                                            "remaining_assumptions": row["premises"]["authored_assumptions"],
                                            "discrepancies": row["discrepancies"]}
                               for row in operations if row["routes"]}}
    if topic in {"adoption", "availability"}:
        return {row["id"]: {
            use["route"]: {
                "scope": use["scope"],
                **({"adoption": use["adoption"], "formal_link": use["formal_link"]} if topic == "adoption" else {
                    **use["boundary"], "observation": use["evidence"],
                }),
            } for use in row["routes"]
        } for row in operations if row["routes"]}
    if topic == "exclusions":
        return {"obligations": [row for row in inventory["obligations"] if row["scope_reason"]],
                "source_review_open": inventory["source_review_open"]}
    if topic == "evidence":
        return {"operations": {row["id"]: {"scenario_evidence": row["evidence"],
                                           "route_evidence": {use["route"]: use["evidence"] for use in row["routes"]}}
                               for row in operations},
                "retained_delivery_metadata": delivery}
    if topic != "gaps":
        raise ValueError(f"unknown coverage report {topic}")
    return {
        "in_scope_consensus_obligation_gaps": [row for row in inventory["obligations"]
                                               if row["scope_reason"] == "consensus-rule"],
        "missing_formal_rule_or_implementation": [
            {"operation": row["id"], "definition": row["semantics"], "execution": row["execution"]["gap"]}
            for row in operations if row["semantics"]["kind"] in {"missing", "abstract-contract"}
            or row["execution"]["gap"] and row["semantics"]["kind"] != "excluded"
        ],
        "missing_directions": [
            {"operation": row["id"], "not_registered": [direction for direction, scope in row["refinement"].items()
                                                        if scope["gap"]]}
            for row in operations if row["semantics"]["kind"] != "excluded"
            and any(direction["gap"] for direction in row["refinement"].values())
        ],
        "fixed_artifacts_and_native_boundaries": [
            {"operation": row["id"], "routes": {use["route"]: use["boundary"] for use in row["routes"]},
             "selected_claim_axioms": {premise["claim"]: premise["selected_statement"]["axioms"]
                                       for premise in row["premises"]["logical"]
                                       if premise["selected_statement"]["status"] == "selected"}}
            for row in operations if row["routes"]
        ],
        "application_and_initial_state_assumptions": [
            {"operation": row["id"], "application": row["premises"]["application"],
             "authored": row["premises"]["authored_assumptions"], "remaining_work": row["remaining_work"]}
            for row in operations if row["remaining_work"] or row["premises"]["authored_assumptions"]
        ],
        "unsupported_and_unreviewed": {
            "obligations": [row for row in inventory["obligations"] if row["scope_reason"] not in
                            {None, "consensus-rule", "public-history-evidence"}],
            "source_review_open": inventory["source_review_open"],
        },
        "unavailable_or_unexecuted": {
            "public_history_obligations": [row for row in inventory["obligations"]
                                           if row["scope_reason"] == "public-history-evidence"],
            "routes": {
                row["id"]: {use["route"]: use["evidence"] for use in row["routes"]
                            if use["evidence"]["status"] == "not-executed-here"}
                for row in operations if row["routes"]
            },
        },
    }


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
    lines = ["", "## Historical validation routes", "", inventory["milestone"], "",
             "This is a route inventory, not a passing execution report. Use `query --operation ID --route ROUTE "
             "--report routes`, and `--report directions`, `availability`, `adoption`, `exclusions`, `evidence` "
             "or `gaps` to inspect separate dimensions.", "",
             "| Route | Public adoption and applicability | External per-input job types | Offline FFI (not proof roots) |",
             "|---|---|---|---|"]
    for row in inventory["route_profiles"].values():
        native = sorted({job["id"] for operation in inventory["operations"] for use in operation["routes"]
                         if use["route"] == row["id"] for job in use["boundary"]["external_per_input_jobs"]})
        lines.append(f"| `{row['id']}` | {_cell(row['adoption'])} {_cell(row['applicability'])} | "
                     f"{', '.join(native) or 'none'} | {_cell(' '.join(row['ffi'])) or 'none'} |")
    counts = Counter(row["support"] for row in inventory["obligations"])
    lines += ["", "### Scope and remaining work", "",
              "Missing definitions/implementation, missing theorem directions, fixed-artifact/native boundaries, "
              "cryptographic and initial-state assumptions, exclusions, and unexecuted evidence are different things. "
              "`query --report gaps` keeps them separate. Public-chain ancestry, public activation and network-wide "
              "fork choice do not follow from a configured replay.", "",
              f"Indexed obligations: {counts['implemented']} implemented, {counts['partial']} partial, "
              f"{counts['unknown']} unknown, {counts['excluded']} excluded. "
              f"{len(inventory['source_review_open'])} indexed source containers remain unresolved.", "",
              "| Unknown or excluded obligation | Support | Reason |",
              "|---|---|---|"]
    for row in inventory["obligations"]:
        if row["scope_reason"]:
            lines.append(f"| `{row['id']}` | {row['support']} | {row['scope_reason']} |")
    lines += ["", "Unresolved source containers include whole pinned ZIPs and protocol sections; "
              "`query --report exclusions` lists their exact locators. A classified container can still contain "
              "unindexed provisions. The catalogue counts are not a denominator for consensus completeness. "
              "[NU8 source-only assessment and evidence policy](qualification.md#experimental-nu8-source-assessment).",
              "", "## Semantics and refinement", "",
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
