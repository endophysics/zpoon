#!/usr/bin/env python3
"""Current ZPOON consensus workflow. All native runs use fresh output directories."""
from __future__ import annotations

import argparse
import json
import os
import shlex
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
from urllib.parse import quote

sys.dont_write_bytecode = True
import catalog
import integrity
from lean_artifacts import (checked_lean_toolchain, expected_git_packages, guard_project_roots, package_artifact_roots,
                            package_source_root, pinned_git_checkout, require_package, selected_lake)
from lean_owners import IRONWOOD_LEGACY, NU8_IRONWOOD_LEGACY, VENDOR_LOCK, locked_vendor_files
import module_audits
import native_semantics
import offline_config
import semantic_inventory
import shielded_witness_controls
import public_consumer
import source_inventory
import upgrade_identities
from source_identity import ZEBRA_UPSTREAM, provision_vendor
from qualification import CATALOG_TESTS, SHA_TESTS, run_unittest_controls
from observations import canonical_hash, identity, source_closure, fresh_pass

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = ROOT / "requirements/current-contract.json"
DOC = ROOT / "docs/consensus-coverage.md"
LAKE = selected_lake()
IRONWOOD_COMPARE = "Zcash.Runtime.Ironwood.Main"
IRONWOOD_AXIOMS = Path("tools/ironwood/locks/first-party-axioms.json")


def selected_modules(root: Path = ROOT, *, source_names=None) -> tuple[list[str], list[str]]:
    return source_inventory.selected_modules(root, source_names=source_names)


def run_checked(argv: list[str], cwd: Path = ROOT) -> None:
    subprocess.run(argv, cwd=cwd, check=True)


def ironwood_axiom_candidate() -> dict:
    """Inspect already-built bridge declarations before choosing exact native allowances."""
    package = ROOT / "lean"
    module_audits.check(ROOT)
    modules = IRONWOOD_LEGACY - {IRONWOOD_COMPARE}
    if (package / "Zcash/Experimental/NU8.lean").is_file():
        modules |= NU8_IRONWOOD_LEGACY
    ordinary = tomllib.loads((ROOT / "toolchains.lock.toml").read_text())["lean"]["checking"]["permitted_axioms"]
    candidate = {}
    for roots in (sorted(modules), [IRONWOOD_COMPARE]):
        result = integrity.export_environment(ROOT, roots, owned_prefixes=roots, lake=LAKE)
        candidate.update(integrity.ironwood_certificate_axioms(result["declarations"], ordinary))
    return candidate


def _check_linked_comparator(audit: Path) -> None:
    """Exercise the audited executable's startup and typed JSON boundary without a proof fixture."""
    checker = ROOT / "lean/.lake/build/bin/ironwood_compare"
    runtime = audit / "Comparator.runtime.json"
    receipt = offline_config.strict_json(runtime.read_text(encoding="utf-8"), runtime)
    expected = receipt["checkerSha256"]
    if identity(checker, executable=True)["sha256"] != expected:
        raise ValueError("linked comparator differs from the runtime audit")
    job = {
        "name": "linked-unsupported",
        "source": {"pool": "ironwood", "revision": "FixedPostNu6_2", "anchor": "", "flags": 3,
                   "actions": [], "proof": ""},
        "boundary": {"proof": "", "count": 0, "instances": [], "description": "", "vkTranscript": ""},
    }
    probe = audit / "linked-probe.json"

    def run():
        probe.write_text(json.dumps(job), encoding="utf-8")
        try:
            return subprocess.run([str(checker), str(probe)], cwd=ROOT, timeout=20,
                                  capture_output=True, text=True)
        except subprocess.TimeoutExpired as error:
            raise ValueError("linked Ironwood comparator exceeded its startup bound") from error

    good = run()
    if good.returncode:
        raise ValueError("linked comparator failed on a well-typed unsupported job: " + good.stderr)
    record = offline_config.strict_json(good.stdout, "linked comparator row")
    elapsed = record.pop("elapsedMs", None) if isinstance(record, dict) else None
    if type(elapsed) is not int or elapsed < 0 or record != {
        "schema": "zcash.ironwood.comparison.v1", "name": job["name"],
        "result": "unsupported", "acceptedWork": None,
    }:
        raise ValueError("linked comparator did not return the expected unsupported row")
    job["boundary"]["count"] = True
    bad = run()
    if bad.returncode == 0 or bad.stdout or "count" not in bad.stderr or "Natural number expected" not in bad.stderr:
        raise ValueError("linked comparator did not reject Boolean boundary.count before emitting a verdict")
    if identity(checker, executable=True)["sha256"] != expected:
        raise ValueError("linked comparator changed during the runtime check")
    print("linked Ironwood comparator: unsupported job recognized; Boolean count rejected at decoding")


def _certificate_claims(rules: list[dict], certificates: dict) -> dict:
    # A declaration lock alone must not grant a claim permission to depend
    # on native evaluation. Select both the claim and its exact endpoint.
    bridges = {
        "claim:action-local:producer-alternatives": "Zcash.Validation.Historical.Ironwood.Finished.Source.producerAlternativesAt",
        "claim:action-local:producer-witness": "Zcash.Validation.Historical.Ironwood.Finished.Source.producerExtractAt",
        "claim:historical-inventory:certified-bound": "Zcash.Validator.Historical.Proofs.install_certified_monetary_bound",
        "claim:historical-inventory:typed-observation": "Zcash.Validator.Historical.Proofs.install_monetary_observe",
        "claim:orchard:accepted-concrete-nullifier": "Zcash.Validation.Historical.Ironwood.FormalUse.poseidonAlternatives",
        "claim:orchard:installed-concrete-nullifier": "Zcash.Chain.Historical.Lifecycle.composePoseidon",
        "claim:historical-inventory:publication": "Zcash.Chain.Historical.Monetary.publishFullLocalState_of_authorizer",
        "claim:accounting:published-local": "Zcash.Chain.Historical.Monetary.publishFullLocal",
    }
    return {claim["id"]: certificates[claim["declaration"]]
            for rule in rules for claim in rule["claims"]
            if bridges.get(claim["id"]) == claim["declaration"] and claim["declaration"] in certificates}


def current_model(plain: dict, *, closure=None, closure_checkpoint: bool = False,
                  closure_targets: tuple[str, ...] = ()) -> tuple[dict, dict]:
    module_audits.check(ROOT)
    vendor = locked_vendor_files(ROOT, required=True)
    modules, applications = selected_modules()
    package_artifact_roots(ROOT / "lean")
    reported = subprocess.check_output([LAKE, "env", "lean", "--version"], cwd=ROOT / "lean", text=True).strip()
    lean = checked_lean_toolchain(ROOT, reported)
    audited = [*modules, *applications, "Zcash.Meta.CompilerLowering", "Zcash.Meta.IntegrityExport",
               "Zcash.Meta.IronwoodAudit"]
    if closure is None:
        run_checked([LAKE, "build", *("+" + module for module in audited), "Tests", "ironwood_compare"], ROOT / "lean")
    for name, pin in expected_git_packages().items():
        pinned_git_checkout(package_source_root(ROOT / "lean", name), pin["rev"], untracked=True)
    changed = None
    if closure is not None:
        import changed_closure
        try:
            changed = changed_closure.update(
                ROOT, closure, modules, applications, targets=tuple(dict.fromkeys(("ironwood_compare", *closure_targets))),
                extra_modules=("Zcash.Meta.IntegrityExport", "Zcash.Meta.IronwoodAudit", "Tests"),
                lake=LAKE, reviewed_vendor=vendor)
        except changed_closure.UnresolvedClosure as error:
            print("changed-closure", json.dumps({"status": "unresolved", "reason": str(error),
                                                "fallback": None if closure_checkpoint else "uncached full producer"}),
                  file=sys.stderr)
            if closure_checkpoint:
                raise
            run_checked([LAKE, "build", *("+" + module for module in audited), "Tests", "ironwood_compare",
                         *closure_targets], ROOT / "lean")
    if changed is None:
        integrity.verify_artifact_groups(ROOT, audited, lake=LAKE)
    upgrade_identities.verify_lean(ROOT, lake=LAKE)
    native_semantics.verify_elaborated(ROOT, plain["historical_primitives"], lake=shlex.quote(LAKE))
    with tempfile.TemporaryDirectory(prefix="zpoon-ironwood-audit-") as temporary:
        audit = Path(temporary).resolve() / "public"
        run_checked([sys.executable, "-B", "tools/ironwood/audit.py", "--all-public", str(audit)])
        _check_linked_comparator(audit)
    model = contract_model(plain, modules, applications, vendor, lean)
    if changed is None or closure_checkpoint:
        full = integrity.export_selected_environment(ROOT, modules, applications, lake=LAKE, reviewed_vendor=vendor)
        if changed is None:
            return model, full
        if changed.export != full:
            raise ValueError("incremental integrity export differs from the uncached complete export")
    print("changed-closure", json.dumps({"manifest": str(closure.output / "closure.json"),
                                        "sha256": changed.seal, "source": changed.record["source"],
                                        "effective": changed.record["effective"],
                                        "uncached_comparison": closure_checkpoint}, sort_keys=True))
    return model, changed.export


def _contract_policy_inputs(plain: dict, vendor: dict, lean: dict) -> dict:
    """The source pins and trust policy shared by static and elaborated comparisons."""
    from ironwood.audit import public_checks
    endpoints = public_checks(ROOT / "lean")
    bindings = dict(plain.get("configuration_inputs", {}))
    bindings.update({"lean/vendor/" + name: sha for name, sha in vendor.items()})
    for path in ("toolchains.lock.toml", "lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain",
                 "tools/integrity.py", "tools/public_consumer.py", "lean/Zcash/Meta/IntegrityExport.lean",
                 "lean/Zcash/Meta/IronwoodAudit.lean", "tools/ironwood/audit.py", "tools/ironwood/check.py",
                 "tools/ironwood/prepare.py", "tools/ironwood/clients/LocalWorker.lean", VENDOR_LOCK.as_posix(),
                 IRONWOOD_AXIOMS.as_posix(), *(f"tools/ironwood/locks/{name}.json" for name in endpoints)):
        bindings[path] = identity(ROOT / path)["sha256"]
    lakefile = tomllib.loads((ROOT / "lean/lakefile.toml").read_text(encoding="utf-8"))
    routes = plain.get("route_scope", {}).get("routes", ())
    extern_pins, extern_policy = integrity.offline_sprout_extern_policy(
        lakefile.get("lean_exe", ()), declared=any(route["id"] == "offline-setup" for route in routes))
    for path, expected in extern_pins.items():
        actual = identity(ROOT / path)["sha256"]
        if actual != expected:
            raise integrity.IntegrityError(f"unapproved offline Sprout extern source {path}: expected {expected}, got {actual}")
        bindings[path] = actual
    bindings.update(extern_policy)
    certificate_axioms = offline_config.strict_json((ROOT / IRONWOOD_AXIOMS).read_text(encoding="utf-8"), IRONWOOD_AXIOMS)
    return {**plain, "configuration_inputs": bindings,
            "allowed_axioms": {"global": lean["checking"]["permitted_axioms"],
                               "claims": _certificate_claims(plain["rules"], certificate_axioms)},
            "ironwood_certificate_axioms": certificate_axioms,
            "runtime_partial_loops": lean["checking"]["runtime_partial_loops"]}


def contract_model(plain: dict, modules: list[str], applications: list[str], vendor: dict, lean: dict) -> dict:
    """Bind the same endpoint inventory for complete and changed-closure exports."""
    return {**_contract_policy_inputs(plain, vendor, lean),
            "import_policy": integrity.selected_import_policy(modules, applications)}


def select_contract(current: dict, exported: dict, candidate: dict) -> str:
    """Explicitly select the reviewed candidate and check the written selection with the same live export."""
    violations = candidate["integrity"]["violations"]
    if violations:
        raise ValueError("candidate violates integrity:\n- " + "\n- ".join(violations))
    integrity.apply(CONTRACT, candidate)
    result = integrity.check(ROOT, current, exported, CONTRACT, candidate["digest"])
    if not result.ok:
        raise ValueError("selected integrity contract failed:\n- "
                         + "\n- ".join(result.differences + result.violations))
    print("selected integrity contract checked against the live export", result.selected_digest)
    return result.selected_digest


def check_rust_layers(root: Path) -> None:
    workspace = tomllib.loads((root / "Cargo.toml").read_text())["workspace"].get("dependencies", {})
    packages = {manifest.parent.resolve(): tomllib.loads(manifest.read_text())
                for manifest in (root / "crates").glob("*/Cargo.toml")}
    harness = (root / "crates/validation-runner").resolve()
    edges = {}
    for package, manifest in packages.items():
        dependencies = set()
        for section in [manifest, *manifest.get("target", {}).values()]:
            for role in ("dependencies", "build-dependencies", "dev-dependencies"):
                for name, detail in section.get(role, {}).items():
                    if not isinstance(detail, dict):
                        continue
                    base = package
                    if detail.get("workspace"):
                        detail, base = workspace.get(name, {}), root
                    if isinstance(detail, dict) and "path" in detail:
                        dependencies.add((base / detail["path"]).resolve())
        edges[package] = dependencies
    for provider, dependencies in edges.items():
        if provider == harness:
            continue
        pending, seen = list(dependencies), {provider}
        while pending:
            dependency = pending.pop()
            if dependency == harness:
                raise ValueError(f"lower-layer Rust package imports the verification harness: {provider.relative_to(root)}")
            if dependency not in seen:
                seen.add(dependency)
                pending.extend(edges.get(dependency, ()))


def pure_check(model: dict, expected: str | None, *, scripted_controls: bool = True,
               sha_output: Path | None = None, witness_output: Path | None = None) -> str:
    check_rust_layers(ROOT)
    current, exported = current_model(model)
    result = integrity.check(ROOT, current, exported, CONTRACT, expected)
    for line in result.differences + result.violations:
        print(line, file=sys.stderr)
    if not result.ok:
        raise ValueError("selected integrity contract failed; use `contract diff` to inspect (checking never updates it)")
    # Use a disposable Lake project that imports the actual public package.
    with tempfile.TemporaryDirectory(prefix="zpoon-consumer-") as temporary:
        consumer = Path(temporary).resolve()
        original = ROOT / "examples/downstream"
        config = (original / "lakefile.toml").read_text().replace('"../../lean"', json.dumps(str(ROOT / "lean")))
        (consumer / "lakefile.toml").write_text(config)
        for source in (original / "lean-toolchain", *sorted(original.glob("*.lean"))):
            (consumer / source.name).write_bytes(source.read_bytes())
        targets = tomllib.loads(config)
        public_consumer.provision_dependencies(ROOT / "lean", consumer)
        run_checked([LAKE, "build", *targets["defaultTargets"],
                     *(exe["name"] for exe in targets.get("lean_exe", []))], consumer)
        print("downstream manifest", public_consumer.local_dependency(consumer, ROOT / "lean"))
        public_consumer.check_visibility(
            consumer, experimental=(ROOT / "lean/Zcash/Experimental/NU8.lean").is_file())
    # Keep the legacy verifier out of the ordinary module-mode client.
    run_checked([LAKE, "env", "lean", "../examples/public/LifecycleFormal.lean"], ROOT / "lean")
    run_checked([LAKE, "env", "lean", "--run", "Tests/PureExample.lean"], ROOT / "lean")
    # --run elaborates the countermodels as well as running the driver. Never
    # delegate its observation/trace comparison to an optional native campaign.
    with tempfile.TemporaryDirectory(prefix="zpoon-witness-") as temporary:
        evidence = witness_output.resolve() if witness_output else Path(temporary) / "bounded"
        evidence.mkdir(parents=True)
        counts = shielded_witness_controls.run(ROOT, evidence, lake=LAKE)
        print("Tests.ShieldedWitness / shielded_witness_controls", json.dumps(counts, sort_keys=True))
    # Bounded verification delegates catalog controls, never the compiled SHA witnesses.
    import concrete_sha_qualification as sha
    with tempfile.TemporaryDirectory(prefix="zpoon-sha-") as temporary:
        evidence = sha_output.resolve() if sha_output else Path(temporary) / "fast"
        run_checked([sys.executable, "-B", "tools/qualification.py", "--root", str(ROOT),
                     "--output", str(evidence), sha.FAST])
        print(sha.FAST, sha.verify_fast(evidence), "native campaign not selected")
    if scripted_controls:
        with tempfile.TemporaryDirectory(prefix="zpoon-pallas-audit-") as temporary:
            audit = [LAKE, "env", sys.executable, "-B", "../tools/pallas/inventory.py"]
            run_checked([*audit, str(Path(temporary) / "main")], ROOT / "lean")
            run_checked([*audit, "--grouphash", str(Path(temporary) / "grouphash")], ROOT / "lean")
            run_checked([*audit, "--sinsemilla", str(Path(temporary) / "sinsemilla")], ROOT / "lean")
        run_checked([LAKE, "build", "historical_worker", "historical_policy_observer",
                     "offline_context_probe"], ROOT / "lean")
        # Share the qualification loader: a zero exit without any tests is not a pass.
        with tempfile.TemporaryDirectory(prefix="zpoon-controls-") as temporary:
            directory = Path(temporary)
            try:
                _, cases, _ = run_unittest_controls(
                    ROOT, directory, gate="check",
                    tests=tuple(t for t in CATALOG_TESTS if t not in SHA_TESTS) + ("test_lean_json_transport.py",),
                    family="catalog and compiled transport")
            except ValueError:
                for log in directory.glob("*.stderr.log"):
                    if "Traceback" in (text := log.read_text()):
                        print(text, file=sys.stderr)
                raise
            for case in cases:
                print(f"{case['label']}: {case['testsRun']} passed: {', '.join(case['passedTestIds'])}")
    print(f"integrity contract {result.selected_digest} (external expectation {'checked' if result.expected_digest_used else 'not supplied'})")
    return result.selected_digest


def toolchain_identities(*, native: bool) -> dict:
    versions = {"pin": identity(ROOT / "toolchains.lock.toml"),
                "lean": subprocess.check_output([LAKE, "env", "lean", "--version"], cwd=ROOT / "lean", text=True).strip()}
    if native:
        cargo = os.environ.get("ZPOON_CARGO", "cargo")
        versions["cargo"] = subprocess.check_output([cargo, "-V"], cwd=ROOT, text=True).strip()
        versions["clang"] = subprocess.check_output([os.environ.get("CC", "clang"), "--version"], cwd=ROOT, text=True).strip()
        versions["rustc"] = subprocess.check_output(["rustc", "-vV"], cwd=ROOT, text=True).strip()
        selection = tomllib.loads((ROOT / "toolchains.lock.toml").read_text())["project"]
        if selection["rust_commit"] not in versions["rustc"]:
            raise ValueError(f"actual Rust revision is not {selection['rust']}")
    return versions


def _discrepancy_line(entry: dict) -> str:
    label = f"`{entry['id']}`"
    if target := entry.get("issue"):
        if not catalog.is_external_issue(target):
            target = quote(Path(os.path.relpath(ROOT / target, DOC.parent)).as_posix())
        label = f"[{label}]({target})"
    disposition = ""
    if decision := entry.get("decision"):
        target = quote(Path(os.path.relpath(ROOT / decision["path"], DOC.parent)).as_posix())
        disposition = f" [Local decision]({target})."
    return f"- {label}: {entry['rationale']}{disposition}"


def _coverage_observations(model: dict, report: Path, contract: str) -> tuple[dict, list[dict]]:
    from execution import (
        CONTROL_GATES, HISTORICAL_IDENTITY_FILES, HISTORY_BACKEND_ENV, check_historical_workers,
        check_offline_workers, historical_counts, invocation_executable, load_json, native_counts,
        observed_families, profiles, require, runner_workers, scenario_receipts,
    )

    rows = {}
    for row in offline_config.strict_json(report.read_bytes(), report)["observations"]:
        if row["scenario"] in rows:
            raise ValueError("duplicate execution profile in observations")
        rows[row["scenario"]] = row
    version = toolchain_identities(native=True)
    source = source_closure(ROOT)
    available = profiles(ROOT)

    def read_bound(row: dict, binding: dict) -> tuple[dict, dict | None]:
        """Project results only from the files bound to this workload, not its outer summary."""
        if not fresh_pass(row, contract=contract, source=source, toolchains=version):
            raise ValueError("stale observation binding")
        selector, workload = row["scenario"], row["workload"]
        path = Path(row["receipt"]["path"])
        runtime = path.parent
        evidence = {item["path"]: item for item in row["evidence"]}
        invocation = evidence[str(runtime.parent / "invocation.json")]
        run = load_json(Path(invocation["path"]))
        argv = run["argv"]
        require(argv == row["command"] and all(run[key] == row[key] for key in
                ("sourceSha256", "contractSha256", "toolchains"))
                and all(item in row[key] for key in ("inputs", "executables") for item in run[key]),
                "receipt invocation differs from observation")
        binding["supportingEvidence"] = supporting = [invocation]
        if workload == "bounded-control":
            require(path.name == "receipt.json" and argv[1:8] == [
                "-B", str(ROOT / "tools/qualification.py"), "--root", str(ROOT), "--output", str(runtime), selector,
            ], "receipt is not from the selected control invocation")
            receipt = load_json(path)
            families = receipt["families"]
            require(receipt["gate"] == selector and receipt["status"] == "passed"
                    and families.keys() == CONTROL_GATES[selector]["families"]
                    and all(type(count) is int and count > 0 for count in families.values())
                    and row["executions"] == receipt["executions"] == sum(families.values())
                    and all(evidence.get(item["path"]) == item for item in receipt["artifacts"]),
                    "control family receipt is incomplete or belongs to a different gate")
            return families, None

        def argument(flag: str) -> str:
            return argv[argv.index(flag) + 1]

        spec = available[selector]
        mode = spec["mode"]
        profile = ROOT / spec["document"]
        inputs = {item["path"]: item for item in run["inputs"]}
        executables = {item["path"]: item for item in run["executables"]}
        require(str(ROOT / "profiles/execution.json") in inputs and str(profile) in inputs,
                "receipt selected a different execution profile")
        profile_hash = inputs[str(profile)]["sha256"]
        if mode == "historical":
            receipt, deployment = load_json(path), load_json(profile)
            require(path.name == "qualification.json" and argument("--profile") == str(profile)
                    and argument("--output") == str(runtime) and receipt["status"] == "completed_not_promoted"
                    and receipt["profileId"] == deployment["profileId"]
                    and receipt["profileSha256"] == profile_hash,
                    "historical receipt is for a different profile or invocation")
            supporting.extend(evidence[str(runtime / name)] for name in HISTORICAL_IDENTITY_FILES)
            action = ("history-verify" if workload == "bounded-verification" and spec.get("qualification") == "full"
                      else "history-replay")
            check_historical_workers(runtime, receipt, argv, executables, command=action, canopy=spec["canopyOracle"],
                                     history_backend=run.get("environment", {}).get(HISTORY_BACKEND_ENV))
            if workload != "historical-replay":
                require("--work-root" not in argv, "bounded observation references a supervised replay")
                # The runner receipt has no inventory of the Python qualification's derived families.
                return {}, None
            height = receipt["validatedThrough"]
            require("history-replay" in argv and argument("--work-root") == str(runtime)
                    and receipt["sourceReferenceReplay"] is True
                    and type(height) is int and height >= 0 and height == int(argument("--stop-height")),
                    "replay receipt did not validate the requested endpoint")
            corpus = Path(argument("--corpus"))
            supporting.extend(inputs[str(corpus / name)] for name in
                              ("manifest.json", "prefix.index.jsonl", "controls.index.jsonl"))
            supporting.append(evidence[str(runtime / "events.jsonl")])
            # Replay readback only: do not run the bounded historical qualification.
            executed, observed = historical_counts(
                runtime, corpus, {**spec, "canopyHeight": deployment["consensus"]["activations"]["canopy"]},
                full=False, end=height, compact="--measure-io" in argv,
            )
            detail = {key: observed[key] for key in ("lastHeight", "lastBlockHash")}
            endpoint = detail["lastBlockHash"]
            require(executed == row["executions"] and isinstance(endpoint, str) and len(endpoint) == 64
                    and all(character in "0123456789abcdef" for character in endpoint)
                    and type(row["detail"]["lastHeight"]) is int
                    and all(row["detail"].get(key) == value for key, value in detail.items()),
                    "reported replay endpoint differs from the receipt")
            return {}, detail

        require(workload == "bounded-verification", "only historical profiles support replay")
        invocation_executable(argv[0], executables)
        if mode == "offline":
            require(path.name == "runtime.json" and len(argv) == 5 and argv[1] == str(profile)
                    and argv[-1] == str(runtime), "receipt is not from the selected offline invocation")
        else:
            require(path.name == "result.json" and argv[1:] == [mode + "-check", "--output", str(runtime)],
                    "receipt is not from the selected bounded invocation")
        executed, receipt = native_counts(path, mode)
        require(executed == row["executions"], "reported execution count differs from the native receipt")
        if mode == "offline":
            check_offline_workers(receipt, invocation_executable(argv[2], executables),
                                  invocation_executable(argv[3], executables))
            require(receipt["configuration"]["selected_profile"] == {
                "path": str(profile), "sha256": profile_hash, "profile_id": load_json(profile)["profile_id"],
            }, "native receipt selected a different offline profile")
        elif mode == "context":
            require(receipt["metadata"]["profile"] == {
                "path": spec["document"], "sha256": profile_hash, "id": load_json(profile)["profile_id"],
            }, "native receipt selected a different context profile")
        elif mode == "seeded":
            require(receipt["metadata"]["profile_digest"] == profile_hash,
                    "native receipt selected a different seeded profile")
        if mode != "offline":
            runner_workers(receipt, {item["path"]: item for item in row["executables"]})
        families = observed_families(mode, receipt)
        for item in evidence.values():
            tested = Path(item["path"])
            if tested.parent != runtime.parent or not tested.name.endswith(".tested.json"):
                continue
            unit = load_json(tested)
            results, tests, counts = unit["results"], unit["executedTests"], unit["executionsByFamily"]
            require(unit["executable"] in row["executables"] and [result["test"] for result in results] == tests
                    and all(result["exitCode"] == 0 for result in results)
                    and all(type(count) is int and count > 0 for count in counts.values())
                    and sum(counts.values()) == len(tests),
                    "unit family receipt is incomplete or uses a different executable")
            supporting.append(item)
            families.update(counts)
        return families, None

    scenarios = {}
    for scenario in model["scenarios"]:
        selector = scenario.get("selector") or scenario.get("gate")
        if selector:
            workload = "bounded-control" if scenario.get("gate") else "bounded-verification"
            scenarios.setdefault((selector, workload), []).append(scenario)

    observations, replays = {}, []
    for selector, row in rows.items():
        workload = row.get("workload")
        required = scenarios.get((selector, workload), ())
        if not required and workload != "historical-replay":
            continue
        status = "stale"
        binding = {key: row.get(key) for key in
                   ("sourceSha256", "contractSha256", "toolchains", "inputs", "executables", "command", "receipt")}
        families = {}
        if (row.get("contractSha256"), row.get("sourceSha256"), row.get("toolchains")) == (contract, source, version):
            if row["status"] in {"blocked", "failed"}:
                status = row["status"]
            else:
                try:
                    families, endpoint = read_bound(row, binding)
                except (KeyError, TypeError, ValueError, OSError, IndexError, AttributeError):
                    pass
                else:
                    status = "fresh"
                    if endpoint is not None:
                        replays.append({"scenario": selector, "status": status, "workload": workload,
                                        "detail": endpoint, "binding": binding})
        summaries = row.get("scenarios")
        for scenario in required:
            scenario_id = scenario["id"]
            outcome, counts = status, {}
            if status == "fresh":
                names = scenario["required_families"]
                summary = summaries.get(scenario_id) if isinstance(summaries, dict) else None
                if (not isinstance(summary, dict) or summary.keys() != set(names)
                        or any(type(count) is not int or count <= 0 for count in summary.values())):
                    outcome = "incomplete"
                elif any(name in families and (type(families[name]) is not int or families[name] != summary[name])
                         for name in names):
                    outcome = "stale"
                elif any(name not in families for name in names):
                    outcome = "reported"
                else:
                    counts = scenario_receipts([scenario], families)[scenario_id]
            observations[scenario_id] = {
                "status": outcome, "counts": counts, "selector": selector, "workload": workload,
                "binding": binding, "route": "not-established-by-profile",
            }
    return observations, replays


def _coverage_delivery() -> list[dict]:
    path = ROOT / "maintenance/applicability.json"
    delivery = offline_config.strict_json(path.read_bytes(), path)
    origin_status = {
        "original fresh execution": "retained-original",
        "fresh execution of current changed code": "retained-original",
        "reconsumed original evidence": "retained-reconsumed",
        "reuse with checked unchanged dependencies": "retained-reused",
        "unavailable/blocked": "blocked",
    }
    return [{**row, "freshness": origin_status[row["origin"]],
             "source": "maintenance/applicability.json#gates"}
            for row in delivery["gates"] if row["track"] in {"main", "historical", "both"}]


def render_docs(model: dict, report: Path | None) -> str:
    observations, replay = ({}, []) if report is None else _coverage_observations(
        model, report, integrity.read_contract(CONTRACT)["digest"])
    lines = ["# Current consensus coverage", "", "Generated by `python3 tools/zpoon.py docs`. This is a requirements view, not a deployment guarantee.",
             "", f"Source containers and indexed locations: **{len(model['sources'])}** "
             f"(not a completeness denominator). Authored rules: **{len(model['rules'])}**. "
             f"Indexed atomic obligations: **{len(model['obligations'])}**.",
             "Use `query --source`, `query --obligation`, or `query --missing` for provision-level status.",
             "", "| Domain | Rule | Upgrades | Scope |", "|---|---|---|---|"]
    for rule in sorted(model["rules"], key=lambda rule: (rule["domain"], rule["id"])):
        lines.append(f"| {rule['domain']} | `{rule['id']}` | {', '.join(rule['upgrades'])} | "
                     f"{len(rule['operations'])} scoped operations; see `query --domain {rule['domain']}` |")
    lines += ["", "## Required scenarios", "", "No observation is carried forward from a different input, source closure, or executable.",
              "", "| Scenario | Execution profile or gate | Observation |", "|---|---|---|"]
    for case in sorted(model["scenarios"], key=lambda row: row["id"]):
        profile = case.get("selector") or case.get("gate")
        observed = observations.get(case["id"])
        result = "not observed here" if profile else "unselected — " + case["mode"]
        if observed is not None:
            result = (observed["status"] if observed["status"] != "fresh" else
                      "fresh: " + "; ".join(f"{name}: {observed['counts'][name]}" for name in case["required_families"]))
        lines.append(f"| `{case['id']}` | {profile or 'not selected'} | {result} |")
    for case in model["scenarios"]:
        provenance = case.get("provenance_cases")
        if provenance is None:
            continue
        lines += ["", "### Required original-history signing uses", "",
                  "| Consumer | Profile | Height | Transaction ordinal | Selector |",
                  "|---|---|---:|---:|---|"]
        for name, uses in provenance["consumers"].items():
            for use in uses:
                selector = (f"transparent input {use['inputIndex']}, `0x{use['hashType']:02x}`"
                            if use["target"] == "transparent" else "Sapling binding")
                lines.append(f"| `{use['id']}` | `{provenance['histories'][name]['profile']}` | "
                             f"{use['height']} | {use['ordinal']} | {use['format'].upper()} {selector} |")
    if replay:
        lines += ["", "## Observed historical replays", "",
                  "| Profile | Accepted through, inclusive | Endpoint hash |", "|---|---:|---|"]
        for row in replay:
            details = row["detail"]
            lines.append(f"| {row['scenario']} | {details['lastHeight']} | `{details['lastBlockHash']}` |")
    for status, title in catalog.DISCREPANCY_SECTIONS.items():
        entries = sorted((entry for entry in model["discrepancies"] if entry["status"] == status),
                         key=lambda entry: entry["id"])
        if entries or status == "unresolved":
            lines += ["", f"## {title}", ""]
            lines.extend(map(_discrepancy_line, entries) if entries else ["- None."])
    lines.extend(semantic_inventory.render(model))
    return "\n".join(lines) + "\n"


def fresh_dir(path: Path | None) -> Path:
    if path is not None:
        return path.resolve()
    parent = ROOT / "artifacts/verification"
    parent.mkdir(parents=True, exist_ok=True)
    return Path(tempfile.mkdtemp(dir=parent, prefix="checks-")) / "run"


def common_native(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--inputs", type=Path, help="provisioned adapter binaries, parameters, and bounded corpora")
    parser.add_argument("--source-archives", type=Path, help="directory of original pinned source archives; default INPUTS/sources")
    parser.add_argument("--run-dir", type=Path, help="fresh directory for the exact invocation and observations")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected-contract-digest", default=os.environ.get("ZPOON_EXPECTED_CONTRACT_SHA256") or None)
    sub = parser.add_subparsers(dest="command", required=True)
    import dev_checks
    dev = sub.add_parser("dev", help="run cached checks of changes and affected callers (ordinary CI)")
    dev_checks.arguments(dev)
    grouphash = sub.add_parser("grouphash", help="qualify byte-level Pallas GroupHash through Lean and the locked SDKs")
    commands = grouphash.add_subparsers(dest="grouphash_command", required=True)
    live = commands.add_parser("run", help="run the full Lean and locked SDK roster into a fresh directory")
    live.add_argument("--out", required=True, type=Path)
    live.add_argument("--lean", type=Path, help="override the built grouphash_vectors worker")
    live.add_argument("--cargo-home", type=Path, help="existing locked crate archive cache (default CARGO_HOME)")
    live.add_argument("--rust-toolchain", default="1.100.0", help="installed rustup toolchain")
    live.add_argument("--timeout", type=int, default=240, help="seconds per subprocess")
    retained = commands.add_parser("read", help="recompare the exact retained observation slice")
    retained.add_argument("--evidence", required=True, type=Path)
    retained.add_argument("--manifest-sha256", help="independently selected evidence.json SHA-256")
    consumer = sub.add_parser("consumer", help="run selected ordinary public clients (all if no --target is given)")
    consumer.add_argument("--target", action="append", metavar="NAME",
                          help="ordinary executable in examples/public/lakefile.toml; repeat to select several")
    import lean_diagnostics
    diagnostics = sub.add_parser("diagnostics", help="check bounded compiler and saved-file language-server diagnostics")
    lean_diagnostics.check_arguments(diagnostics)
    check = sub.add_parser("check", help="run the full registered pure integrity, downstream and control gates")
    check.add_argument("--sha-output", type=Path, help="retain the mandatory fast SHA receipt in a fresh directory")
    check.add_argument("--witness-output", type=Path, help="retain bounded witness observations and merge trace in a fresh directory")
    vendor = sub.add_parser("vendor", help="provision exact vendored sources into a Gitless package")
    vendor.add_argument("dependency", choices=("zebra",))
    vendor.add_argument("--repository", default=ZEBRA_UPSTREAM,
                        help="upstream Git repository URL or local checkout containing the pinned revision")
    config = sub.add_parser("config", help="generate or check offline configuration and the source-bound upgrade projection")
    config.add_argument("action", choices=("generate", "check"))
    config.add_argument("--refresh-upgrades", action="store_true", help="regenerate the identity projection using Lean")
    contract = sub.add_parser("contract", help="inspect or explicitly replace the selected integrity contract")
    contract.add_argument("action", choices=("consistency", "diff", "update", "ironwood-axioms"),
                          help="consistency checks registrations and source pins only, without invoking Lake")
    contract.add_argument("--apply", action="store_true", help="explicitly replace, then check against the same live export")
    contract.add_argument("--closure-output", type=Path, help="record a fresh selected changed-closure manifest")
    contract.add_argument("--closure-base", type=Path, help="compact independently selected closure.json")
    contract.add_argument("--closure-base-sha256", help="expected immutable closure manifest SHA-256")
    contract.add_argument("--closure-checkpoint", action="store_true", help="compare against a fresh uncached complete export")
    contract.add_argument("--closure-target", action="append", default=[], help="also link a registered Lake executable")
    contract.add_argument("--closure-retain-artifacts", action="store_true", help="retain workspace source and audit companions")
    contract.add_argument("--closure-logs", type=Path, help="retain original subprocess streams in a fresh directory")
    contract.add_argument("--export-sha256", help="require an independently measured complete export digest")
    docs = sub.add_parser("docs", help="generate or check the requirements coverage view")
    docs.add_argument("--check", action="store_true")
    docs.add_argument("--observations", type=Path, help="render a named runtime result to stdout, without changing documentation")
    query = sub.add_parser("query", help="view requirements by owner, upgrade, source, provision, operation, impact, or missing coverage")
    for field in ("domain", "upgrade", "source", "obligation", "operation", "affected"):
        query.add_argument("--" + field)
    query.add_argument("--missing", action="store_true")
    query.add_argument("--route", help="select one registered assurance route")
    query.add_argument("--observations", type=Path, help="optionally verify a named scenario observation report")
    query_output = query.add_mutually_exclusive_group()
    query_output.add_argument("--graph", action="store_true")
    query_output.add_argument("--semantics", action="store_true", help="show scoped semantic definitions, refinements, evidence, and gaps")
    query_output.add_argument("--report", choices=("routes", "directions", "availability", "adoption",
                                                  "exclusions", "evidence", "gaps"))
    verify = sub.add_parser("verify", help="check the contract and run selected actual bounded native/oracle work")
    verify.add_argument("--suite", required=True, choices=("bounded", "integration"))
    verify.add_argument("--profile")
    common_native(verify)
    adversarial = sub.add_parser("adversarial", help="execute isolated historical semantic experiments")
    adversarial.add_argument("--domain", choices=(*catalog.NEUTRAL_DOMAINS, "script-sigops", "ironwood-recovery", "sapling-recovery", "blake2b256"))
    adversarial.add_argument("--mutant", help="select one exact curated mutation")
    adversarial.add_argument("--case", help="one neutral case or, for blake2b256, pure-provider without mutations")
    adversarial.add_argument("--tier", choices=("fast", "mandatory", "extended"), default="fast")
    adversarial.add_argument("--reference", type=Path, help="pinned Zebra accounting component executable")
    adversarial.add_argument("--nullifier-reference", type=Path,
                             help="historical-canopy-reference built with pinned Zebra for V4 nullifier comparisons")
    adversarial.add_argument("--nu6-observation", type=Path,
                             help="fresh configured NU6 integration observations for the genuine native V4 mutant")
    adversarial.add_argument("--nu62-observation", type=Path,
                             help="fresh configured NU6.2 observations for the historical Orchard mutant")
    adversarial.add_argument("--nu63-observation", type=Path,
                             help="fresh configured NU6.3 observations for the PostNu6_3, pool-binding, or profile mutant")
    adversarial.add_argument("--nu7-observation", type=Path,
                             help="fresh configured NU7 integration observations for branch-bound authorization mutation")
    adversarial.add_argument("--run-dir", type=Path, help="fresh directory for case and mutation receipts")
    replay = sub.add_parser("replay", help="run an explicitly provisioned historical corpus, not the bounded qualification")
    common_native(replay)
    replay.add_argument("--profile", required=True)
    replay.add_argument("--corpus", type=Path, required=True)
    replay.add_argument("--retention", choices=("compact", "full"), required=True)
    replay.add_argument("--stop-height", type=int, required=True)
    for option in ("deadline-seconds", "disk-gib", "reserve-gib", "memory-gib"):
        replay.add_argument("--" + option, required=True, type=int)
    args = parser.parse_args()
    if args.command == "dev":
        return dev_checks.command(ROOT, args)
    try:
        if args.command == "grouphash":
            from grouphash import qualify
            return qualify.execute(args, ROOT)
        if args.command == "diagnostics":
            return lean_diagnostics.command(ROOT, args)
        if args.command == "consumer":
            client = ROOT / "examples/public"
            targets = public_consumer.local_targets(client)
            if args.target:
                unknown = sorted(set(args.target).difference(targets))
                if unknown:
                    parser.error(f"not an ordinary public client target: {', '.join(unknown)}")
                targets = tuple(dict.fromkeys(args.target))
            package = ROOT / "lean"
            require_package(package)
            guard_project_roots(package)
            locked_vendor_files(ROOT, required=True)
            public_consumer.provision_dependencies(package, client)
            manifest = client / "lake-manifest.json"
            before = None
            if manifest.exists() or manifest.is_symlink():
                before = public_consumer.local_dependency(client, package)
            clients = {}
            for target in targets:
                module, _ = public_consumer._PUBLIC_TARGETS[target]
                source = client / f"{module}.lean"
                clients[target] = source, public_consumer.scan_target(source, package, target)
            run_checked([LAKE, "build", *targets], client)
            selected = public_consumer.local_dependency(client, package)
            if before is not None and before != selected:
                raise ValueError("client dependency changed during build")
            for target, (source, nodes) in clients.items():
                bindings = public_consumer.check_resolved_imports(client, package, nodes, offline=False)
                run_checked([LAKE, "env", "lean", "--run", source.name], client)
                binary = client / ".lake/build/bin" / target
                run_checked([str(binary)], client)
                if public_consumer.local_dependency(client, package) != selected:
                    raise ValueError("client dependency changed during execution")
                require_package(package)
                print("consumer binding", json.dumps({"target": target, "manifest": selected, "executable": identity(binary),
                      "resolvedImports": len(bindings), "importsSha256": canonical_hash(bindings)}, sort_keys=True))
            return 0
        if args.command == "vendor":
            print(json.dumps(provision_vendor(ROOT, args.repository), sort_keys=True))
            return 0
        if args.command == "config":
            if args.action == "generate":
                if args.refresh_upgrades:
                    upgrade_identities.generate(ROOT, lake=LAKE)
                offline_config.generate(ROOT)
            else:
                if args.refresh_upgrades:
                    parser.error("--refresh-upgrades requires `config generate`")
                offline_config.check(ROOT)
            return 0
        config_inputs = offline_config.check(ROOT)
        model = {**catalog.load(ROOT), "configuration_inputs": config_inputs}
        if args.command == "query":
            if args.graph and (args.route or args.observations):
                parser.error("--route and --observations cannot be used with --graph")
            if args.observations and not (args.semantics or args.report == "evidence"):
                parser.error("--observations requires --semantics or --report evidence")
            result = catalog.graph(model) if args.graph else catalog.view(
                model, domain=args.domain, upgrade=args.upgrade, source=args.source, obligation=args.obligation,
                operation=args.operation, affected=args.affected, missing=args.missing)
            if args.semantics or args.route or args.report:
                expected = args.expected_contract_digest
                need_contract = (expected is not None or args.semantics or args.route is not None or
                                 args.report in {"directions", "gaps", "routes", "availability"} or
                                 args.observations is not None)
                selected = integrity.read_contract(CONTRACT) if need_contract and CONTRACT.is_file() else None
                digest = selected["digest"] if selected is not None else None
                if expected is not None and expected != digest:
                    raise ValueError("selected contract disagrees with the independent expected digest")
                if selected is not None:
                    drift, violations = integrity.selected_requirements_drift(selected, model)
                    if drift or violations:
                        raise ValueError("selected contract requirement drift:\n- " + "\n- ".join(drift + violations))
                if args.observations and digest is None:
                    raise ValueError("an observation needs a selected contract")
                claims = {row["id"]: row for row in selected["claims"]} if selected is not None else None
                observations, replays = (_coverage_observations(model, args.observations, digest)
                                         if args.observations else (None, []))
                result = semantic_inventory.view(model, result, selected_claims=claims, route=args.route,
                                                 observations=observations)
                if args.report:
                    result = {"report": args.report, "data": semantic_inventory.report(
                        result, args.report, delivery=_coverage_delivery() if args.report == "evidence" else ())}
                    if args.report == "evidence":
                        result["data"]["historical_replays"] = replays
                if need_contract:
                    result["selected_contract_sha256"] = digest
            print(json.dumps(result, indent=2, sort_keys=True))
            return 0
        if args.command == "docs":
            text = render_docs(model, args.observations)
            if args.observations:
                print(text, end="")
            elif args.check:
                if not DOC.is_file() or DOC.read_text() != text:
                    raise ValueError(f"stale coverage view: {DOC.relative_to(ROOT)}; regenerate with `docs`")
            else:
                DOC.write_text(text)
            return 0
        if args.command == "contract":
            if args.apply != (args.action == "update"):
                parser.error("contract replacement requires exactly `contract update --apply`")
            closure_options = (args.closure_output, args.closure_base, args.closure_base_sha256, args.closure_checkpoint,
                               args.closure_target, args.closure_retain_artifacts, args.closure_logs)
            if args.action in ("consistency", "ironwood-axioms"):
                if any(closure_options) or args.export_sha256:
                    parser.error("export/closure options require `contract diff` or `contract update`")
                if args.action == "ironwood-axioms":
                    print(json.dumps(ironwood_axiom_candidate(), indent=2, sort_keys=True))
                    return 0
                lean = tomllib.loads((ROOT / "toolchains.lock.toml").read_text())["lean"]
                current = _contract_policy_inputs(model, locked_vendor_files(ROOT, required=True), lean)
                result = integrity.consistency(current, CONTRACT, args.expected_contract_digest)
                if not result.ok:
                    raise ValueError("selected contract registration/pin drift:\n- "
                                     + "\n- ".join(result.differences + result.violations))
                print("selected contract registrations and source pins match (no elaborated audit)", result.selected_digest)
                return 0
            if bool(args.closure_base) != bool(args.closure_base_sha256) or (
                    not args.closure_output and any(closure_options[1:])):
                parser.error("closure base and seal must be provided together, with --closure-output")
            closure = None
            if args.closure_output:
                from changed_closure import Request
                base = (args.closure_base.absolute(), args.closure_base_sha256) if args.closure_base else None
                # Qualification source identities are immutable historical
                # contracts. Add root documentation only to this view's source
                # identity, rather than relabeling existing execution receipts.
                source = integrity.digest({"policy": "zpoon.integrity.source.v1", "qualification": source_closure(ROOT),
                                           "root_docs": {path.name: identity(path)["sha256"]
                                                         for path in sorted(ROOT.glob("*.md"))}})
                closure = Request(fresh_dir(args.closure_output), source, base=base,
                                  retained=args.closure_retain_artifacts,
                                  logs=args.closure_logs.resolve() if args.closure_logs is not None else None)
            current, exported = current_model(model, closure=closure, closure_checkpoint=args.closure_checkpoint,
                                              closure_targets=tuple(args.closure_target))
            export_sha = integrity.digest(exported)
            print("effective integrity export", export_sha)
            if args.export_sha256 not in (None, export_sha):
                raise ValueError("effective integrity export differs from the independently measured digest")
            candidate = integrity.propose(ROOT, current, exported)
            if CONTRACT.exists():
                selected = integrity.read_contract(CONTRACT)
                if args.expected_contract_digest and selected["digest"] != args.expected_contract_digest:
                    raise ValueError("selected contract disagrees with the independent expected digest")
                for item in integrity.differences(selected, candidate):
                    print(item)
            else:
                if args.expected_contract_digest:
                    raise ValueError("selected contract missing; cannot check the independent expectation")
                print("No current contract selected")
            print("proposed", candidate["digest"])
            if args.apply:
                select_contract(current, exported, candidate)
            elif violations := candidate["integrity"]["violations"]:
                raise ValueError("candidate violates integrity:\n- " + "\n- ".join(violations))
            return 0
        if args.command == "check":
            pure_check(model, args.expected_contract_digest, sha_output=args.sha_output, witness_output=args.witness_output)
            return 0
        if args.command == "adversarial":
            import historical_adversarial
            contract = integrity.read_contract(CONTRACT)
            selected = contract["digest"]
            if args.expected_contract_digest is not None and selected != args.expected_contract_digest:
                raise ValueError("selected contract disagrees with the independent expected digest")
            if args.domain in {"script-sigops", "ironwood-recovery", "sapling-recovery", "blake2b256"}:
                smoke = args.domain == "blake2b256" and args.case == "pure-provider"
                if args.mutant or (args.case is not None and not smoke) or args.tier != "fast" or any(
                        (args.reference, args.nullifier_reference, args.nu6_observation, args.nu62_observation,
                         args.nu63_observation, args.nu7_observation)):
                    parser.error(f"{args.domain} requires its finite fast inventory")
                output = fresh_dir(args.run_dir)
                output.mkdir(parents=True, exist_ok=False)
                frozen = source_closure(ROOT)
                if args.domain == "blake2b256":
                    import blake2b256_controls
                    campaign = blake2b256_controls.run(ROOT, output, LAKE, contract, mutations=not smoke)
                else:
                    if args.domain == "script-sigops":
                        import script_sigops_mutations as faults
                        target = "Tests.ScriptSigopsDependencies"
                    elif args.domain == "sapling-recovery":
                        import sapling_recovery_mutations as faults
                        target = "Tests.SaplingRecovery"
                    else:
                        import ironwood_recovery_mutations as faults
                        target = "Tests.IronwoodRecovery"
                    run_checked([LAKE, "build", target], ROOT / "lean")
                    campaign = faults.run(ROOT, output / "mutations", LAKE)
                if frozen != source_closure(ROOT):
                    raise ValueError(f"{args.domain} campaign changed baseline sources")
                campaign.update(schemaVersion=1, status="passed", sourceSha256=frozen, contractSha256=selected,
                                domain=args.domain, tier=args.tier)
                (output / "campaign.json").write_text(json.dumps(campaign, sort_keys=True) + "\n")
                if args.domain == "blake2b256":
                    print(f"{campaign['baseline']['executions']} compiled pure BLAKE2b-256 observations")
                    print(f"{len(campaign['mutants'])} BLAKE2b-256 behavioral distinctions: {output}")
                else:
                    print(f"{len(campaign['mutants'])} {args.domain} classified mutations: {output}")
                return 0
            del contract
            report = historical_adversarial.command(ROOT, fresh_dir(args.run_dir), digest=selected,
                                                    domain=args.domain, mutant=args.mutant, case_id=args.case,
                                                    tier=args.tier, reference=args.reference,
                                                    nu6_observation=args.nu6_observation,
                                                    nu62_observation=args.nu62_observation,
                                                    nu63_observation=args.nu63_observation,
                                                    nu7_observation=args.nu7_observation,
                                                    nullifier_reference=args.nullifier_reference)
            return 0 if report["status"] == "passed" else 1
        # Import the generated exchange only after stale or missing outputs
        # have been rejected; generation itself does not need those outputs.
        import execution

        available = execution.profiles(ROOT)
        scenarios = {}
        control_scenarios = {}
        for row in model["scenarios"]:
            if row.get("selector"):
                scenarios.setdefault(row["selector"], []).append(row)
            elif row.get("gate"):
                control_scenarios.setdefault(row["gate"], []).append(row)
        if set(scenarios) - set(available):
            raise ValueError("required scenarios reference unknown execution profiles")
        if args.command == "verify":
            if (args.suite == "integration") != (args.profile is not None):
                parser.error("integration takes one --profile; bounded always selects every required execution profile")
            if args.profile:
                names = [args.profile]
            else:
                supported = {name for name, spec in available.items() if spec["mode"] != "unsupported"}
                if set(scenarios) != supported:
                    raise ValueError(f"bounded execution profiles without required scenarios or not supported: "
                                     f"{sorted(supported ^ set(scenarios))}")
                names = list(scenarios)
            workload = None
        else:
            if args.run_dir is None:
                parser.error("replay requires an explicit fresh --run-dir")
            names = [args.profile]
            if available.get(args.profile, {}).get("mode") != "historical":
                raise ValueError(f"integrated historical replay unsupported for {args.profile}")
            workload = execution.Replay(args.corpus.resolve(), args.stop_height, args.retention, args.deadline_seconds,
                                        args.disk_gib, args.reserve_gib, args.memory_gib)
        if any(name not in available for name in names):
            raise ValueError(f"unknown execution profile: {args.profile}")
        inputs = args.inputs.resolve() if args.inputs else None
        archives = args.source_archives.resolve() if args.source_archives else (inputs / "sources" if inputs else None)
        bounded = args.command == "verify" and args.suite == "bounded"
        digest = pure_check(model, args.expected_contract_digest, scripted_controls=not bounded)
        run_dir = fresh_dir(args.run_dir)
        result = execution.run_suite(ROOT, run_dir, {name: available[name] for name in names},
                                     scenarios=scenarios, native_inputs=inputs, archives=archives, replay=workload,
                                     control_scenarios=control_scenarios if bounded else None,
                                     contract=digest, source=source_closure(ROOT), toolchains=toolchain_identities(native=True))
        print(f"{result['status']}: {run_dir / 'observations.json'}")
        return 0 if result["status"] == "passed" else 1
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
