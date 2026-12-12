"""Independent, source-bound qualification of the experimental V7 envelope."""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path

from observations import canonical_hash, identity
import v7_cases
import v7_handoff
import v7_mutations
import v7_mutation_audit
import v7_reference

SOURCE = "fe4349d6a619e05226c261a9b2517c86a5fe18bf"
ZIP = "4d381fe5c007aa77771d289c2918c835ddf96bb07f5b3ecebfea21b8d1181cbf"
GATE = "v7-envelope"
STABLE_GUARDS = {f"{op}-{name}" for op in ("selector", "decode")
                 for name in ("v1", "v2", "legacy-7", "v3", "v4", "v5", "v6", "v7-refused")}
STABLE_GUARDS.add("computed-plan-v7-refused")


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def validate_pin(lock, manifest, zip_identity):
    require(lock.get("commit") == SOURCE and manifest.get("commit") == SOURCE, "stale source pin")
    entries = [item for item in manifest.get("files", []) if item.get("path") == "zips/zip-0248.rst"]
    require(len(entries) == 1 and entries[0].get("sha256") == ZIP, "stale ZIP manifest")
    require(zip_identity.get("sha256") == ZIP, "stale ZIP source")


def validate_responses(rows, responses):
    require(isinstance(responses, list) and len(responses) == len(rows) and len(rows) > 0,
            "empty, missing, or extra probe responses")


def compare_rows(rows, responses, identities):
    validate_responses(rows, responses)
    checked = []
    for row, actual in zip(rows, responses):
        digest = identities[row["id"]]
        require(canonical_hash(row["request"]) == digest, f'{row["id"]}: changed request')
        expected = v7_reference.observe(row["request"])
        require(isinstance(actual, dict), f'{row["id"]}: invalid response')
        require(expected.get("source") == SOURCE and expected.get("zip") == ZIP,
                f'{row["id"]}: stale reference source pin')
        require(v7_reference.compare(expected, actual),
                f'{row["id"]}: complete typed observation mismatch')
        checked.append({"id": row["id"], "family": row["family"], "request": row["request"],
                        "requestSha256": digest, "expected": expected, "actual": actual})
    return checked


def rejected(label, expected, fn):
    try:
        fn()
    except ValueError as error:
        require(expected in str(error), f"{label}: unrelated refusal: {error}")
        return {"id": label, "rejected": True, "diagnostic": str(error)}
    raise ValueError(f"evidence control accepted {label}")


def evidence_controls(rows, checked, lock, manifest, zip_identity):
    controls = [
        rejected("empty-inventory", "zero executions", lambda: v7_cases.validate_inventory([])),
        rejected("duplicate-case", "duplicate case identity",
                 lambda: v7_cases.validate_inventory(rows + [rows[0]])),
        rejected("omitted-case", "inventory mismatch", lambda: v7_cases.validate_inventory(rows[1:])),
        rejected("omitted-effect-only", "inventory mismatch",
                 lambda: v7_cases.validate_inventory([r for r in rows if r["id"] != "effect-only"])),
        rejected("omitted-family", "inventory mismatch",
                 lambda: v7_cases.validate_inventory([r for r in rows if r["family"] != "generated"])),
        rejected("omitted-response", "empty, missing, or extra probe responses",
                 lambda: validate_responses(rows, checked[:-1])),
        rejected("stale-source", "stale source pin",
                 lambda: validate_pin({**lock, "commit": "0" * 40}, manifest, zip_identity)),
        rejected("stale-zip", "stale ZIP source",
                 lambda: validate_pin(lock, manifest, {**zip_identity, "sha256": "0" * 64})),
    ]
    # Poison one genuine successful multi-entry observation without changing the
    # request. Copy, swap and drop are distinct failure modes, including a
    # same-cardinality substitution that a count-only comparator would miss.
    found = None
    for index, row in enumerate(checked):
        for map_index, mapping in enumerate(row["actual"].get("maps", [])):
            records = mapping.get("records", [])
            if len(records) >= 2 and records[0] != records[1]:
                found = index, map_index
                break
        if found is not None:
            break
    require(found is not None, "no successful distinguishable multi-entry comparator witness")
    expected = checked[index]["expected"]
    actual = checked[index]["actual"]
    for mode in ("copied-entry", "swapped-entries", "dropped-entry"):
        maps = list(actual["maps"])
        mapping = dict(maps[map_index])
        records = list(mapping["records"])
        if mode == "copied-entry":
            records[1] = records[0]
        elif mode == "swapped-entries":
            records[0], records[1] = records[1], records[0]
        else:
            records.pop()
        mapping["records"] = records
        maps[map_index] = mapping
        poisoned = {**actual, "maps": maps}
        require(not v7_reference.compare(expected, poisoned), f"comparator accepted {mode}")
        controls.append({"id": mode, "rejected": True, "case": checked[index]["id"]})
    return controls


def run(root: Path, output: Path, arguments):
    # Deferred import avoids a qualification -> component -> qualification cycle.
    from qualification import run_process, run_unittest_controls
    require(root == Path(__file__).resolve().parents[1], "qualification must run from the selected source tree")
    cases = arguments.partial_qualification.cases
    artifacts = arguments.partial_qualification.artifacts
    arguments.partial_qualification.report = lambda: {"component": GATE}
    sealed = v7_handoff.context(root)
    lake = sealed["toolchain"]["command"]
    artifacts.extend(sealed["normative"])
    source_paths = [Path(row["path"]) for row in sealed["normative"]]
    model_path = root / "requirements/model.json"
    script_paths = [Path(__file__), Path(v7_reference.__file__), Path(v7_cases.__file__),
                    Path(v7_mutations.__file__), Path(v7_mutation_audit.__file__), root / "requirements/current-contract.json",
                    model_path, v7_cases.REQUESTS, root / "tools/qualification.py",
                    root / "tools/v7_handoff.py", root / "tools/v7_integrity.py",
                    root / "tests/v7_reference_controls.py", root / "tests/v7_runner_controls.py",
                    root / "examples/downstream/V7Envelope.lean", root / "examples/downstream/lakefile.toml",
                    root / "lean/lakefile.toml", root / "lean/Zcash/Experimental/NU8.lean",
                    root / "lean/lean-toolchain", root / "toolchains.lock.toml",
                    root / "lean/Zcash/Runtime/WireV7/Probe.lean",
                    *sorted((root / "lean/Zcash/Transaction/V7/Envelope").glob("*.lean")),
                    root / "lean/Tests/WireV7Stable.lean"]
    bound = [identity(path) for path in script_paths]
    artifacts.extend(bound)
    lock, manifest = (json.loads(path.read_text(encoding="utf-8")) for path in source_paths[:2])
    validate_pin(lock, manifest, sealed["normative"][2])
    model = json.loads(model_path.read_text(encoding="utf-8"))
    scenario, = [s for s in model["scenarios"] if s["id"] == "scenario:experimental-v7-envelope"]
    require(scenario["mode"] == "investigative" and scenario["upgrades"] == ["experimental"],
            "V7 envelope qualification must be opt-in only")
    require(identity(v7_cases.REQUESTS)["sha256"] == scenario["v7_requests_sha256"],
            "reviewed V7 request inventory changed")
    rows = v7_cases.cases()
    identities = v7_cases.validate_inventory(rows)
    required = scenario["v7_mutations"]
    v7_mutations.verify_selection(required, v7_mutations.plan(v7_mutations.FAULTS), "planned")
    handoff = v7_handoff.build(root, output, cases, artifacts, sealed,
                               arguments.expected_contract_digest, arguments.v7_probe)
    audit = json.loads((output / v7_handoff.AUDIT).read_bytes())
    request_path = output / "v7-requests.jsonl"
    with request_path.open("x", encoding="utf-8") as stream:
        for row in rows:
            stream.write(json.dumps(row["request"], separators=(",", ":"), ensure_ascii=True) + "\n")
    requests = identity(request_path)
    executable = identity(arguments.v7_probe, executable=True)
    v7_handoff.verify(root, output, handoff, v7_handoff.context(root), audit, executable)
    _, stdout, _ = run_process(root, output, "v7-reference", [executable["path"]], cases,
                               timeout=60, stdin=request_path)
    responses = [json.loads(line) for line in Path(stdout).read_text(encoding="utf-8").splitlines()]
    require(cases[-1]["stdin"] == requests, "request file changed before dispatch")
    checked = compare_rows(rows, responses, identities)
    controls = evidence_controls(rows, checked, lock, manifest, sealed["normative"][2])
    families, tests, _ = run_unittest_controls(root, output, gate=GATE,
                                              tests=("v7_reference_controls.py",), family="v7-literals")
    cases.extend(tests)
    transcript, _, _ = run_process(root / "lean", output, "v7-stable",
                                   [lake, "env", "lean", "Tests/WireV7Stable.lean"], cases, timeout=120)
    stable = transcript.splitlines()
    require(len(stable) == len(STABLE_GUARDS) and set(stable) == STABLE_GUARDS,
            f"missing, unexpected or duplicate stable observations: {stable}")
    stable_evidence = {"guards": stable, "invocation": cases[-1], "source": bound[-1]}
    context = v7_mutation_audit.Context(output, lake, audit)
    planned, challenges = v7_mutations.run(context, checked, cases, artifacts, required=required)
    inventory = v7_mutations.verify_outcomes(required, planned, challenges, checked, context=context)
    report_path = output / "v7-evidence.json"
    report = {"source": SOURCE, "zip": ZIP, "productionComparison": "unavailable for selected draft",
              "handoff": handoff, "probe": executable, "requests": requests, "mutationInventory": inventory,
              "referenceCases": checked, "caseFamilies": dict(Counter(row["family"] for row in rows)),
              "evidenceControls": controls, "challenges": challenges,
              "stable": stable_evidence}
    with report_path.open("x", encoding="utf-8") as stream:
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write("\n")
    evidence = identity(report_path)
    artifacts.append(evidence)
    runner = "v7_runner_controls.py"
    result, tests, _ = run_unittest_controls(root, output, gate=GATE, tests=(runner,),
                                            family="v7-runner-controls", script_args={runner: (str(report_path),)})
    cases.extend(tests)
    families.update(result)
    families.update({"v7-reference": len(checked), "v7-controls": len(controls),
                     "v7-mutations": len(challenges), "v7-stable": len(stable)})
    require(sorted(families) == sorted(scenario["required_families"]) and all(families.values()),
            "missing, empty or unexpected experimental family")
    v7_handoff.verify(root, output, handoff, v7_handoff.context(root), audit, executable)
    arguments.partial_qualification.execution_accounting = {
        "unit": "mixed qualification checks (not transactions)", "contractDigest": arguments.expected_contract_digest,
        "sourceSha256": sealed["sourceSha256"], "evidence": evidence, "requests": requests,
        "requestSha256ById": identities, "mutations": inventory, "probe": executable,
    }
    for invocation in cases:
        artifacts.extend(invocation[key] for key in ("stdin", "stdout", "stderr") if key in invocation)
    for before in artifacts:
        require(identity(Path(before["path"])) == before, f'changed qualification input or output: {before["path"]}')
    return families, cases, artifacts
