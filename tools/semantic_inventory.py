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


def _claims(rows: Iterable[dict], direction: str, scope: str = "operation") -> dict:
    selected = [claim for claim in rows if claim["role"]["direction"] == direction]
    label = "forward refinement" if direction == "forward" else "converse refinement"
    return {"claims": selected, "gap": None if selected else f"No selected {label} theorem for this {scope}."}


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


def _scenario_observation(scenario: dict, observations: Mapping[str, dict]) -> dict:
    observed = observations.get(scenario["id"])
    if observed is not None:
        return observed
    return {"status": "not-executed-here" if scenario.get("selector") or scenario.get("gate") else "unselected"}


def _evidence(scenarios: list[dict], assurance: dict, observations: Mapping[str, dict]) -> dict:
    registered = defaultdict(list)
    for scenario in scenarios:
        level = {"historical": "integration", "offline": "integration", "seeded": "integration",
                 "control": "control"}.get(scenario["mode"], "component" if scenario.get("selector") else "unselected")
        if scenario.get("gate") == "historical-adversarial":
            level = "component_and_countermodel_gate"
        observed = _scenario_observation(scenario, observations)
        if "counts" in observed:
            observed = {**observed, "counts": {key: value for key, value in observed["counts"].items()
                                               if key in scenario["required_families"]}}
        registered[level].append({"scenario": scenario["id"], "selector": scenario.get("selector"),
                                  "gate": scenario.get("gate"), "required_families": scenario["required_families"],
                                  "observation": observed})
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


def role_ref(role: dict) -> str:
    """Stable within its operation: the role registry forbids repeated claim directions."""
    return f"{role['claim']}#{role['direction']}"


def _native_premises(assumptions: dict) -> dict:
    return {"correctness": [assumptions["native-truth"]], "realizability": [assumptions["completeness"]]}


def _route_indexes(model: dict, operations: list[dict], route_filter: str | None,
                   upgrade: str | None, labels: list[str], native_premises: dict) -> tuple[dict, dict]:
    route_scope = model["route_scope"]
    routes = {route["id"]: route for route in route_scope["routes"]}
    if route_filter is not None and route_filter not in routes:
        raise ValueError(f"unknown assurance route {route_filter}")
    primitives = model["historical_primitives"]
    provider_routes = defaultdict(list)
    for provider in primitives["providers"]:
        for provider_route in provider["routes"]:
            for job in provider_route["job_refs"]:
                provider_routes[job].append(provider_route["id"])
    jobs = {job["id"]: {**job, "provider_route_refs": provider_routes[job["id"]]} for job in primitives["jobs"]}
    job_upgrades = route_scope["job_upgrades"]
    by_operation = defaultdict(list)
    operation_upgrades = {row["id"]: labels if row["upgrades"] == ["all"] else row["upgrades"]
                          for row in operations}
    for use in route_scope["uses"]:
        route_id = use["route"]
        if route_filter is not None and route_id != route_filter:
            continue
        route = routes[route_id]
        for operation in use["operations"]:
            upgrades = operation_upgrades.get(operation)
            if upgrades is None:
                continue
            if upgrade is not None:
                upgrades = [upgrade] if upgrade in upgrades else []
            choices = []
            all_job_eras = defaultdict(set)
            owners = defaultdict(set)
            for choice in use["choices"]:
                selector_id = choice["selector"]
                selector = route["selectors"][selector_id]
                selector_upgrades = selector.get("upgrades", upgrades)
                eras = [era for era in upgrades if era in selector_upgrades]
                if not eras:
                    continue
                job_eras = {job: [era for era in eras if era in job_upgrades[job]]
                            for job in choice["external_jobs"]}
                if route_id == "comparison":
                    eras = [era for era in eras if any(era in applicable for applicable in job_eras.values())]
                    if not eras:
                        continue
                # A combined receipt may compare one primitive and still decide another.
                authority = choice.get("native_authority")
                owner = "validation-provider"
                if route_id == "comparison":
                    owner = "comparison-and-validation-provider" if authority else "comparison-reference"
                external = []
                for job, applicable in job_eras.items():
                    if applicable:
                        all_job_eras[job].update(applicable)
                        owners[job].add(owner)
                        external.append({**jobs[job], "era_labels": applicable, "residual_owner": owner})
                choice_id = f"{route_id}:{selector_id}"
                role_eras = defaultdict(set)
                for binding in route_scope["formal_roles"].get(operation, ()):
                    if choice_id in binding["choices"]:
                        applicable = set(eras if "upgrades" not in binding else
                                         (era for era in eras if era in binding["upgrades"]))
                        if applicable:
                            for ref in binding["roles"]:
                                role_eras[ref].update(applicable)
                choices.append({
                    "id": selector_id, "selector": selector["selector"], "era_labels": eras,
                    "entrypoints": [route["entrypoints"][point] for point in selector["entrypoints"]],
                    "external_per_input_jobs": external,
                    **({"native_authority": authority} if authority is not None else {}),
                    "primitive_premises": native_premises if external and owner != "comparison-reference" else {},
                    "role_applicability": {ref: [era for era in eras if era in applicable]
                                           for ref, applicable in role_eras.items()},
                })
            if not choices:
                continue
            entrypoints = [point for point in route["entrypoints"]
                           if any(point in choice["entrypoints"] for choice in choices)]
            by_operation[operation].append({
                "route": route_id,
                "scope": use["scope"],
                "formal_link": use["formal_link"],
                "adoption": {"entrypoints": entrypoints, "adoption": route["adoption"],
                             "applicability": route["applicability"]},
                "choices": choices,
                "boundary": {
                    "external_per_input_jobs": [
                        {**jobs[job], "era_labels": [era for era in upgrades if era in eras],
                         "residual_owner": next(iter(owners[job])) if len(owners[job]) == 1 else "selector-dependent"}
                        for job, eras in all_job_eras.items()
                    ],
                    "primitive_premises": native_premises if any(c["primitive_premises"] for c in choices) else {},
                    "offline_ffi": route["ffi"],
                    "compiled_host": route["host"],
                },
                "evidence": {
                    "status": "not-executed-here",
                    "reason": "Operation/scenario registration does not bind an execution observation to this route.",
                },
            })
    return routes, by_operation


def _direction_gaps(claims: Iterable[dict]) -> list[str]:
    present = {row["role"]["direction"] for row in claims}
    return [direction for direction in ("forward", "converse") if direction not in present]


def _claim_axioms(claims: Iterable[dict]) -> dict:
    return {row["id"]: row["selected_statement"]["axioms"] for row in claims
            if row["selected_statement"]["status"] == "selected"}


def _route_claims(uses: list[dict], claims: list[dict], selected_route: str | None) -> list[dict]:
    """Project directions and proof trust once from the same exact role bindings."""
    by_ref = {role_ref(row["role"]): row for row in claims}
    result = []
    for use in uses:
        refs = set()
        for choice in use["choices"]:
            applicability = choice["role_applicability"]
            if use["formal_link"] == "operation":
                applicability.update(dict.fromkeys(by_ref, choice["era_labels"]))
            selected = [by_ref[ref] for ref in applicability]
            choice["formal_link"] = use["formal_link"] if selected else "not-registered"
            choice["missing_directions"] = _direction_gaps(selected)
            covered_eras = defaultdict(set)
            for ref, eras in applicability.items():
                covered_eras[by_ref[ref]["role"]["direction"]].update(eras)
            choice["missing_direction_eras"] = {
                direction: [era for era in choice["era_labels"] if era not in covered_eras[direction]]
                for direction in ("forward", "converse")
            }
            choice["selected_claim_axioms"] = _claim_axioms(selected)
            refs.update(applicability)
        selected = [row for ref, row in by_ref.items() if ref in refs]
        use["formal_link"] = use["formal_link"] if selected else "not-registered"
        use["missing_directions"] = _direction_gaps(selected)
        # Component iff proofs do not establish correspondence of the route operation.
        use["missing_operation_directions"] = (use["missing_directions"] if use["formal_link"] == "operation"
                                                else ["forward", "converse"])
        use["boundary"]["selected_claim_axioms"] = _claim_axioms(selected)
        if use["route"] == selected_route:
            result = selected
    return result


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
            for row in forward if row["id"] in converse_by_id
            and all(row["role"][key] == converse_by_id[row["id"]]["role"][key]
                    for key in ("operation", "source_predicates", "executable_predicates"))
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
    labels = [row["label"] for row in model["upgrade_identities"]]
    upgrade = scope.get("selected_upgrade")
    provision_index = {
        (row["id"], provision["locator"]): provision
        for row in model["obligations"] for provision in row["provisions"]
    }
    rules = {row["id"]: row for row in scope["rules"]}
    claims = {row["id"]: row for rule in model["rules"] for row in rule["claims"]}
    scenarios = {row["id"]: row for row in scope["scenarios"]}
    sources = {row["id"]: row for row in model["sources"]}
    discrepancies = {row["id"]: row for row in model["discrepancies"]}
    deployment_index = model["semantics_deployments"]
    primitive_assumptions = {
        assumption["kind"]: assumption["id"]
        for assumption in model["historical_primitives"]["shared"]["assumptions"]
    }

    native_premises = _native_premises(primitive_assumptions)
    route_profiles, by_operation = _route_indexes(model, scope["operations"], route, upgrade, labels, native_premises)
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
        # Owner membership and era overlap are navigation only. Only directly
        # associated scenario families may carry an observation on this operation.
        linked = [{**scenarios[name], "required_families": families}
                  for name, families in operation.get("scenario_families", {}).items() if name in scenarios]
        evidenced_deployments = [deployment_index[name] for name in dict.fromkeys(s.get("selector") for s in linked)
                                 if name in deployment_index]
        operation_routes = by_operation.get(operation["id"], [])
        definition = _definition(operation, rule)
        bindings = operation.get("provisions", [])
        by_rule[rule["id"]].append(operation["id"])
        for binding in bindings:
            exact_links[binding["obligation"]].append({
                "operation": operation["id"],
                "locator": binding["locator"],
                "definition": definition,
            })
        if route is not None and not operation_routes:
            continue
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
        execution = {"lean": lean, "native": native,
                     "gap": None if lean or native else "No selected implementation for this operation."}
        operation_only = None
        has_native_jobs = consumes_native_verdict = bool(native)
        needs_native_projection = bool(native)
        if operation_routes:
            selected_for_route = _route_claims(operation_routes, projected_claims, route)
            if route is not None:
                use, = operation_routes
                selected_refs = {role_ref(claim["role"]) for claim in selected_for_route}
                other_claims = [claim for claim in projected_claims if role_ref(claim["role"]) not in selected_refs]
                operation_only = {
                    "scope": "Operation registrations not attributed to this route selection.",
                    "execution": execution,
                    "refinement": {direction: _claims(other_claims, direction) for direction in ("forward", "converse")},
                    "properties": [claim for claim in other_claims if claim["role"]["direction"] == "none"],
                    "logical_premises": _logical_premises(other_claims),
                    "native_assumption_refs": list(primitive_assumptions.values()) if native else [],
                }
                execution = {"scope": "selected-route", "entrypoints": use["adoption"]["entrypoints"], "gap": None}
                projected_claims = selected_for_route
                has_native_jobs = bool(use["boundary"]["external_per_input_jobs"])
                consumes_native_verdict = bool(use["boundary"]["primitive_premises"])
                needs_native_projection = False
        refinement = {direction: _claims(projected_claims, direction, "route use" if route else "operation")
                      for direction in ("forward", "converse")}
        properties = [claim for claim in projected_claims if claim["role"]["direction"] == "none"]
        operations.append({
            "id": operation["id"], "rule": rule["id"], "subject": operation["subject"],
            "support": operation["support"],
            "routes": operation_routes,
            "obligations": list(dict.fromkeys(binding["obligation"] for binding in bindings)),
            "owner_obligations": owner_obligations[rule["id"]],
            "provision_scope": ({"kind": "exact"} if bindings else
                                {"kind": "application-only", "scope": operation["application_only"]}
                                if "application_only" in operation else {"kind": "unlinked"}),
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
            **({"operation_only": operation_only} if operation_only is not None else {}),
            "premises": {
                "logical": _logical_premises(projected_claims),
                "application": application_conditions,
                "application_assumption_refs": (
                    [primitive_assumptions["projection"]] if needs_native_projection else []
                ),
                "primitive": native_premises if consumes_native_verdict else {},
                "authored_assumptions": [*assurance.get("remaining_assumptions", []),
                                         *operation.get("remaining_assumptions", [])],
                "owner_navigation": rule["native_premises"],
                "evidence_limits": {
                    "operation": operation["unknown_gaps"],
                    "primitive": [
                        primitive_assumptions[kind]
                        for kind in ("availability", "independence")
                    ] if has_native_jobs else [],
                },
            },
            "shared_dependencies": assurance.get("common_dependencies", []),
            "evidence": _evidence(linked, assurance, observations if route is None else {}),
            "owner_scenarios": [name for name in rule["scenarios"] if name in scenarios],
            "remaining_work": operation["unknown_gaps"],
            "discrepancies": [discrepancies[name] for name in dict.fromkeys(
                [*rule.get("discrepancies", []), *operation.get("discrepancies", [])])],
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
        # Profile and gate observations are independent of operation and route filtering.
        "scenarios": {
            row["id"]: {"mode": row["mode"], "upgrades": row["upgrades"],
                        "selector": row.get("selector"), "gate": row.get("gate"),
                        "required_families": row["required_families"],
                        "observation": _scenario_observation(row, observations)}
            for row in model["scenarios"]
        },
        "route_profiles": {route: route_profiles[route]} if route is not None else route_profiles,
        "selected_route": route,
        "selected_upgrade": upgrade,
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


def _route_equivalence(use: dict, claim: str) -> dict[str, list[str]]:
    forward, converse = f"{claim}#forward", f"{claim}#converse"
    result = {}
    for choice in use["choices"]:
        scopes = choice["role_applicability"]
        eras = [era for era in scopes.get(forward, ()) if era in scopes.get(converse, ())]
        if eras:
            result[choice["id"]] = eras
    return result


def _missing_directions(operations: list[dict], route: str | None) -> list[dict]:
    gaps = []
    for row in operations:
        if row["semantics"]["kind"] == "excluded":
            continue
        if route is None:
            missing = [direction for direction, scope in row["refinement"].items() if scope["gap"]]
            if missing:
                gaps.append({"operation": row["id"], "route": None, "not_registered": missing})
        for use in row["routes"]:
            choice_gaps = {choice["id"]: choice["missing_direction_eras"] for choice in use["choices"]
                           if any(choice["missing_direction_eras"].values())}
            if choice_gaps or use["missing_operation_directions"]:
                gaps.append({"operation": row["id"], "route": use["route"], "formal_link": use["formal_link"],
                             "not_registered": use["missing_directions"], "choices": choice_gaps,
                             "missing_operation_directions": use["missing_operation_directions"]})
    return gaps


def _proof_boundaries(row: dict, route: str | None) -> dict:
    scope = row if route is None else row["operation_only"]
    bound = {ref for use in row["routes"] for choice in use["choices"] for ref in choice["role_applicability"]}
    other_axioms = _claim_axioms(
        claim for group in (scope["refinement"]["forward"]["claims"], scope["refinement"]["converse"]["claims"],
                            scope["properties"])
        for claim in group if role_ref(claim["role"]) not in bound
    )
    return {
        "operation": row["id"],
        "routes": {use["route"]: {**use["boundary"], "choices": use["choices"]} for use in row["routes"]},
        "operation_only_selected_claim_axioms": other_axioms,
    }


def report(inventory: dict, topic: str, *, delivery: list[dict] = ()) -> dict:
    """Select a report rather than changing the scope of any formal result."""
    operations = inventory["operations"]
    route = inventory["selected_route"]
    if topic == "directions":
        result = {}
        for row in operations:
            if route is None:
                result[row["id"]] = {
                    **_formal(row["semantics"], row["execution"], row["refinement"], row["properties"]),
                    "route": None, "formal_link": "operation",
                }
                continue
            use, = row["routes"]
            selected = {
                "route": route, "formal_link": use["formal_link"], "scope": use["scope"],
                "missing_directions": use["missing_directions"], "choices": use["choices"],
                "missing_operation_directions": use["missing_operation_directions"],
                "selected_claim_axioms": use["boundary"]["selected_claim_axioms"],
                "operation_only": row["operation_only"],
            }
            if use["formal_link"] != "not-registered":
                formal = _formal(row["semantics"], row["execution"], row["refinement"], row["properties"])
                formal["equivalence"] = [
                    {**pair, "selector_eras": eras} for pair in formal["equivalence"]
                    if (eras := _route_equivalence(use, pair["claim"]))
                ]
                selected.update(formal)
            result[row["id"]] = selected
        return result
    if topic == "routes":
        return {"milestone": inventory["milestone"], "profiles": inventory["route_profiles"],
                "selected_route": route, "selected_upgrade": inventory["selected_upgrade"],
                "operations": {row["id"]: {"routes": row["routes"], "provisions": row["provisions"],
                                            "applicability": row["applicability"], "support": row["support"],
                                            "provision_scope": row["provision_scope"],
                                            "selected_interpretation": row["semantics"],
                                            "remaining_assumptions": row["premises"]["authored_assumptions"],
                                            "discrepancies": row["discrepancies"]}
                               for row in operations if row["routes"]}}
    if topic in {"adoption", "availability"}:
        return {row["id"]: {
            use["route"]: {
                "scope": use["scope"], "formal_link": use["formal_link"], "choices": use["choices"],
                **({"adoption": use["adoption"]} if topic == "adoption" else {
                    **use["boundary"], "observation": use["evidence"],
                }),
            } for use in row["routes"]
        } for row in operations if row["routes"]}
    if topic == "exclusions":
        return {"obligations": [row for row in inventory["obligations"] if row["scope_reason"]],
                "source_review_open": inventory["source_review_open"]}
    if topic == "evidence":
        return {"operations": {row["id"]: {"scenario_evidence": row["evidence"],
                                           "owner_scenarios": row["owner_scenarios"],
                                           "route_evidence": {use["route"]: use["evidence"] for use in row["routes"]}}
                               for row in operations},
                "scenarios": inventory["scenarios"],
                "retained_delivery_metadata": delivery}
    if topic != "gaps":
        raise ValueError(f"unknown coverage report {topic}")
    return {
        "in_scope_consensus_obligation_gaps": [row for row in inventory["obligations"]
                                               if row["scope_reason"] == "consensus-rule" or
                                               (row["support"] == "partial" and row["definition_gap"])],
        "unlinked_provisions": [
            {"obligation": row["id"], "support": row["support"], "locators": row["unlinked_provision_locators"]}
            for row in inventory["obligations"] if row["unlinked_provision_locators"] and not row["exclusion"]
        ],
        "missing_formal_rule_or_implementation": [
            {"operation": row["id"], "definition": row["semantics"], "execution": row["execution"]["gap"]}
            for row in operations if row["semantics"]["kind"] in {"missing", "abstract-contract"}
            or row["execution"]["gap"] and row["semantics"]["kind"] != "excluded"
        ],
        "missing_directions": _missing_directions(operations, route),
        "fixed_artifacts_and_native_boundaries": [_proof_boundaries(row, route) for row in operations if row["routes"]],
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
             "or `gaps` to inspect separate dimensions. The table shows a union across alternative selectors; "
             "availability identifies the exact entrypoint, selector, era and residual owner. A combined comparison "
             "may still depend on native proof or signature validity; inspect each choice’s native authority. "
             "Selected-claim axiom roots are reported separately from per-input jobs and offline FFI.", "",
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
