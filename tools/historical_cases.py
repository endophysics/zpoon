"""Transport independent cases without transferring their expected answers."""
from __future__ import annotations

import json
from pathlib import Path

import catalog
from observations import canonical_hash, identity
from qualification import require


TARGET = "historical_adversarial_probe"
DOMAINS = catalog.NEUTRAL_DOMAINS
_OUTCOME_ROLES = {
    "accept": "positive", "accepted": "positive", "reject": "negative", "rejected": "negative",
    "constructor-rejected": "negative", "unsupported": "capability", "unsupported-input": "capability",
    "resource-refused": "capability",
}


def select_cases(*, seed: int, generated: int, domain: str | None = None, case_id: str | None = None) -> dict:
    import legacy_v1_cases
    import monetary_cases
    import nullifier_cases
    import transition_cases

    all_cases = {}
    for source in (monetary_cases, transition_cases, nullifier_cases, legacy_v1_cases):
        for case in source.iter_cases(seed=seed, generated=generated):
            case_name = case["id"]
            require(isinstance(case_name, str) and catalog.CASE_SLUG.fullmatch(case_name)
                    and case_name not in all_cases, f"missing, invalid, or duplicate adversarial case ID: {case_name!r}")
            require(case["domain"] in DOMAINS and isinstance(case["input"], dict)
                    and isinstance(case["expected"], dict) and isinstance(case["input"].get("op"), str)
                    and case["level"] in {"component", "model-only"} and bool(case["origin"])
                    and isinstance(case["decodedInput"], dict),
                    f"missing applicable, independently defined case: {case_name}")
            all_cases[case_name] = case
    if domain is None and case_id is None:
        require(set(case["domain"] for case in all_cases.values()) == set(DOMAINS), "model domain inventory incomplete")
    selected = {name: case for name, case in all_cases.items() if (domain is None or case["domain"] == domain)
                and (case_id is None or case_id == name)}
    require(selected, "no neutral historical case matched the selection")
    return selected


def validate_obligations(root: Path, cases: dict) -> None:
    model = catalog.load(root)
    ids = {row["id"] for group in ("rules", "obligations", "operations") for row in model[group]}
    unbound = {case["obligation"] for case in cases.values()} - ids
    require(not unbound, f"unknown adversarial source obligations: {sorted(unbound)}")

def campaign_requirements(root: Path, *, digest: str | None = None) -> dict:
    matching = [row["neutral_campaign"] for row in catalog.load(root)["scenarios"]
                if row["id"] == catalog.ADVERSARIAL_SCENARIO and "neutral_campaign" in row]
    require(len(matching) == 1, "missing required neutral campaign inventory")
    if digest is not None:
        from integrity import read_contract

        selected = read_contract(root / "requirements/current-contract.json")
        sealed = [row.get("neutral_campaign") for row in selected["requirements"]["scenarios"]
                  if row["id"] == catalog.ADVERSARIAL_SCENARIO]
        require(selected["digest"] == digest and sealed == matching,
                "neutral campaign inventory differs from the selected contract")
    return matching[0]


def _role(level: str, result: dict) -> str:
    if level == "model-only":
        require(result.get("outcome") == "not-applicable", "model-only case must disclose its nonexecution")
        return "model-only"
    outcome = result.get("outcome")
    require(outcome in _OUTCOME_ROLES, f"unknown neutral case disposition: {outcome!r}")
    return _OUTCOME_ROLES[outcome]


def planned_inventory(cases: dict) -> list[dict]:
    return [{"id": case["id"], "domain": case["domain"], "obligation": case["obligation"], "level": case["level"],
             "role": _role(case["level"], case["expected"]), "generator": case["input"].get("generator")}
            for case in cases.values()]


def executed_inventory(observations: dict) -> list[dict]:
    executed = []
    for row in observations["executed"]:
        require(row["observationLevel"] == "component", f"{row['id']}: invalid executed case level")
        executed.append({"id": row["id"], "domain": row["domain"], "obligation": row["obligation"],
                         "level": row["observationLevel"], "role": _role("component", row["observed"]),
                         "generator": row["generator"]})
    excluded = {}
    for case in observations["modelOnly"]:
        require(case["level"] == "model-only" and case["id"] not in excluded, "invalid model-only case disposition")
        excluded[case["id"]] = case
    return executed + planned_inventory(excluded)


def require_inventory(requirements: dict, inventory: list[dict], *, seed: int, generated: int) -> None:
    fields = ("domain", "obligation", "level", "role")
    required = {name: tuple(group[field] for field in fields)
                for group in requirements["curated"] for name in group["cases"]}
    curated, seen = {}, set()
    ordinals = {(domain, family): set() for domain, families in requirements["generated_families"].items()
                for family in families}
    for row in inventory:
        name, domain, generator = row["id"], row["domain"], row["generator"]
        require(name not in seen, f"duplicate neutral case in mandatory inventory: {name}")
        seen.add(name)
        if generator is None:
            curated[name] = tuple(row[field] for field in fields)
            continue
        name_of_family = generator.get("name") if isinstance(generator, dict) else None
        family = (domain, name_of_family)
        require(isinstance(name_of_family, str) and family in ordinals and row["level"] == "component",
                f"{name}: unregistered generated case family or level for {domain}")
        marker = generator.get("seed")
        ordinal = generator.get("ordinal", generator.get("index"))
        require((type(marker) is int and marker == seed or isinstance(marker, str) and marker == str(seed))
                and type(ordinal) is int and ordinal >= 0 and ordinal not in ordinals[family],
                f"{name}: wrong generated seed or repeated ordinal for {domain}")
        ordinals[family].add(ordinal)
    missing, extra = required.keys() - curated.keys(), curated.keys() - required.keys()
    require(not missing and not extra,
            f"curated neutral case inventory differs: missing={sorted(missing)}, unexpected={sorted(extra)}")
    drift = sorted(name for name, metadata in curated.items() if metadata != required[name])
    require(not drift, f"curated neutral case role, level, or ownership changed: {drift}")
    wrong_counts = {f"{domain}/{family}": len(items) for (domain, family), items in ordinals.items()
                    if len(items) != generated}
    require(not wrong_counts, f"generated neutral family budget {generated} differs: {wrong_counts}")


def require_completed(requirements: dict, planned: list[dict], observations: dict, *, seed: int, generated: int) -> None:
    executed = executed_inventory(observations)
    require_inventory(requirements, executed, seed=seed, generated=generated)
    require({row["id"]: row for row in planned} == {row["id"]: row for row in executed},
            "executed neutral case inventory does not match the frozen plan")


def case_input(case: dict) -> dict:
    return {field: case[field] for field in ("id", "domain", "input")}


def seal_cases(path: Path, cases: dict) -> dict:
    with path.open("x", encoding="utf-8") as stream:
        json.dump([case_input(case) for case in cases.values()], stream, ensure_ascii=True, separators=(",", ":"),
                  sort_keys=True, allow_nan=False)
        stream.write("\n")
    return identity(path)


def received(report: dict, cases: dict, profile: dict) -> dict:
    require(report.get("schemaVersion") == 1 and report.get("profileSha256") == profile["sha256"],
            "candidate did not bind the selected component profile")
    observations = report["observations"]
    require(isinstance(observations, list) and [row["id"] for row in observations] == list(cases),
            "candidate changed the selected case inventory or its order")
    rows = {}
    for row in observations:
        case = cases[row["id"]]
        input_digest = canonical_hash(case["input"])
        expected_decoded = case["decodedInput"]
        decoded_digest = canonical_hash(row["decoded"])
        require(decoded_digest == canonical_hash(expected_decoded),
                f"{row['id']}: production adapter changed decoded input: "
                f"expected {expected_decoded!r}; observed {row['decoded']!r}")
        require(isinstance(row["observed"], dict), f"{row['id']}: candidate produced no typed observation")
        rows[row["id"]] = {**row, "inputSha256": input_digest, "decodedInputSha256": decoded_digest,
                           "expectedSha256": canonical_hash(case["expected"]),
                           "observedSha256": canonical_hash(row["observed"]), "expectationOrigin": case["origin"],
                           "domain": case["domain"], "observationLevel": case["level"],
                           "obligation": case["obligation"], "generator": case["input"].get("generator")}
    return rows


def compare(observed: dict, case: dict) -> None:
    require(canonical_hash(observed["observed"]) == canonical_hash(case["expected"]),
            f"{case['id']}: expected {case['expected']!r}; observed {observed['observed']!r}")
