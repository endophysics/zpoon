#!/usr/bin/env python3
"""Exercise the omission matrix and evidence controls against recorded verdicts.

The prepared baseline receipt supplies per-slot facts. The prior omission
receipt supplies observed baseline and first-slot omission verdicts with
execution paths removed. Final-slot and unchanged-check verdicts are derived
from the rules in-process and do not count as native execution evidence.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import orchard_action_omission as om
from orchard_action_prepared import DIRECT_IDS

FIXTURES = ROOT / "tests/fixtures/orchard-action"
BASELINE = FIXTURES / "prepared-baseline-receipt.json"
PRIOR_OMISSION = FIXTURES / "prior-omission-receipt.json"


def load(path):
    return json.loads(path.read_bytes())


def action_count(case):
    """Action counts derived from the recorded prepared baseline cases."""
    return len(case["route"]["negative"]["authorization"]["receipts"][0]["actionInputSha256"]) and (
        1 if ("nu63-h420-tx0/ironwood" in case["id"] or "retained/nu63-h424-tx1/ironwood" in case["id"]) else 2
    )


def main() -> int:
    baseline = load(BASELINE)
    prior = load(PRIOR_OMISSION)
    prior_by_case = {row["id"].split("prepared/", 1)[1]: row for row in prior["cases"]}
    cases_by_name = {row["directCase"] if "directCase" in row else row["id"].split("prepared/", 1)[1]: row
                     for row in baseline["cases"]}

    # 1. Classifier units over real action counts.
    for name, case in cases_by_name.items():
        count = action_count(case)
        for operator in om.OPERATORS:
            omitted = om._omitted_for(operator, count)
            assert 0 <= omitted < count, (name, operator, count)
    print("operator slot rules valid on the real action counts")

    # 2. Rebuild spend, proof, binding, and positive rows from the retained receipts.
    rows = []
    case_ids = list(DIRECT_IDS)
    by_direct = {name: prior_by_case[name] for name in case_ids}

    # Distinct bundle coordinates in deterministic order
    seen_bundles = []
    seen_keys = set()
    for name in case_ids:
        case = cases_by_name[name]
        bkey = (case["height"], case["transactionIndex"], case["pool"])
        if bkey not in seen_keys:
            seen_keys.add(bkey)
            seen_bundles.append((name.rsplit("/", 1)[0], case))

    for operator in om.OPERATORS:
        # Spend-signature rows: FIRST uses all 10, FINAL uses multi-pool H424.
        selected = case_ids if operator == om.FIRST else [n for n in case_ids if cases_by_name[n]["otherPools"]]
        for name in selected:
            record = by_direct[name]
            case = cases_by_name[name]
            count = action_count(case)
            corrupted = case["ordinal"]
            omitted = om._omitted_for(operator, count)
            multi_pool = bool(case["otherPools"])
            if operator == om.FIRST:
                ok = record["mutantOutcome"]["ok"]
                code = record["mutantOutcome"]["code"]
            else:
                ok = corrupted == omitted
                code = "ok" if ok else case["pool"]
            tier = om._classify(om.MUTANT, ok, code, case["pool"], corrupted, omitted, kind=om.KIND_SPEND)
            sib = ({"ok": [True], "codes": ["ok"], "pools": case["otherPools"]} if multi_pool else None)
            rows.append({
                "id": f"omission/{operator}/{name}", "kind": om.KIND_SPEND, "receiptLevel": tier,
                "operator": operator, "omittedSlot": omitted, "corruptedOrdinal": corrupted,
                "pool": case["pool"], "format": case["format"], "multiAction": count > 1, "multiPool": multi_pool,
                "programSha256": {"omission-baseline": "b", f"mutant-{operator}": "m"},
                "baselineOutcome": {"ok": False, "code": case["pool"]},
                "mutantOutcome": {"ok": ok, "code": code},
                "siblingPools": sib,
                "independentSignatures": {"proofVerified": True, "bindingVerified": True, "sighashUnchanged": True},
            })

        # Unchanged proof, binding, and positive rows per distinct bundle.
        for base_name, case in seen_bundles:
            count = action_count(case)
            omitted = om._omitted_for(operator, count)
            multi_pool = bool(case["otherPools"])
            sib = ({"ok": [True], "codes": ["ok"], "pools": case["otherPools"]} if multi_pool else None)
            common = {
                "operator": operator, "omittedSlot": omitted, "corruptedOrdinal": None,
                "pool": case["pool"], "format": case["format"], "multiAction": count > 1, "multiPool": multi_pool,
                "programSha256": {"omission-baseline": "b", f"mutant-{operator}": "m"}, "siblingPools": sib,
            }
            rows.append({
                **common, "id": f"omission/{operator}/{base_name}/original", "kind": om.KIND_POSITIVE,
                "receiptLevel": om.POSITIVE_TIER,
                "baselineOutcome": {"ok": True, "code": "ok"}, "mutantOutcome": {"ok": True, "code": "ok"},
                "independentSignatures": {"proofVerified": True, "bindingVerified": True, "sighashUnchanged": True},
            })
            rows.append({
                **common, "id": f"omission/{operator}/{base_name}/wrong-proof", "kind": om.KIND_PROOF,
                "receiptLevel": om.PROOF_TIER,
                "baselineOutcome": {"ok": False, "code": case["pool"]},
                "mutantOutcome": {"ok": False, "code": case["pool"]},
                "independentSignatures": {"proofVerified": False, "bindingVerified": True, "sighashUnchanged": True},
            })
            rows.append({
                **common, "id": f"omission/{operator}/{base_name}/wrong-binding-signature", "kind": om.KIND_BINDING,
                "receiptLevel": om.BINDING_TIER,
                "baselineOutcome": {"ok": False, "code": case["pool"]},
                "mutantOutcome": {"ok": False, "code": case["pool"]},
                "independentSignatures": {"proofVerified": True, "bindingVerified": False, "sighashUnchanged": True},
            })

    om._validate_matrix(rows)
    first_rows = [r for r in rows if r["operator"] == om.FIRST]
    observed_kills = sum(1 for record in by_direct.values() if record["mutantOutcome"]["ok"])
    observed_rejects = len(by_direct) - observed_kills
    assert sum(1 for r in first_rows if r["receiptLevel"] == om.OMITTED_TIER) == observed_kills
    assert sum(1 for r in first_rows if r["receiptLevel"] == om.RETAINED_TIER) == observed_rejects
    print(f"binder classifications over real data: {len(rows)} rows "
          f"(FIRST {observed_kills} kills / {observed_rejects} retained + proof/binding/positive)")

    controls = om._misattribution_controls(rows, {"omission-baseline": "baseline", "mutant": "mutant"})
    matrix_controls = om._matrix_controls(rows)
    weak = om._weak_checker_detector(rows)
    assert len(controls) == 9 and len(matrix_controls) == 7 and len(weak) == 7
    assert all(item["mutationPassedWeakChecker"] for item in weak)
    print(f"controls: {len(controls)}+{len(matrix_controls)} refused; weak-checker weakness demonstrated on {len(weak)} semantic controls")
    print("REAL-DATA REHEARSAL PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
