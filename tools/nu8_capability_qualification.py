"""Bound the configured NU8 cutoff without admitting NU8 history."""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import sys

import nu8_native_controls as native
from observations import identity, source_closure
from qualification import require, run_process

GATE = "nu8-capability-boundary"
TARGET = "historical_nu8_raw_probe"
PROFILE = "profiles/configured-regtest-nu7.json"
CUTOFF_FAMILY = "configured-nu8-cutoff"
REGISTRY_FAMILY = "nu8-draft-registries"
VARIANTS = {"scheduled": 482, "omitted": None, "null": None}
RAW_CASES = {
    "raw-below-malformed": (598, "source", "truncated"),
    "raw-at-malformed": (599, "capability", "nu8"),
    "raw-after-malformed": (600, "capability", "nu8"),
}
NATIVE_CASES = ("old-claimed-481", "malformed-hex", "malformed-bytes", "old-claimed-481-repeat")
CASE_FAMILIES = {
    **dict.fromkeys((*(f"runner-below-{variant}" for variant in VARIANTS), "projected-worker-at-cutoff",
                     *RAW_CASES, "native-below-scheduled", "native-below-null", *(f"native-{id}" for id in NATIVE_CASES)),
                    CUTOFF_FAMILY),
    "draft-registries": REGISTRY_FAMILY,
}
FAMILIES = set(CASE_FAMILIES.values())


def require_inventory(cases, families):
    ids = [row.get("id") for row in cases]
    require(len(ids) == len(CASE_FAMILIES) and set(ids) == set(CASE_FAMILIES),
            f"{GATE}: executed case inventory differs from the mandatory case IDs")
    observed = dict.fromkeys(FAMILIES, 0)
    for row in cases:
        family = CASE_FAMILIES[row["id"]]
        require(row.get("family") == family and row.get("outcome") == "passed"
                and type(row.get("executions")) is int and row["executions"] == 1,
                f"{GATE}: incorrect execution for {row['id']}")
        observed[family] += 1
    require(families == observed, f"{GATE}: family counts disagree with executed cases")


def arguments(parser):
    for name in ("runner", "worker", "raw-probe", "canopy-adapter", "history-blake2b", "inputs", "source-archives"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--toolchains", required=True)


def read_json(path):
    return json.loads(path.read_bytes())


def write_json(path, value):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


def fixture_profiles(root, output):
    original = root / PROFILE
    require(identity(original)["sha256"] == native.MANIFEST_SHA_PROFILE, "original NU7 profile digest differs")
    base = read_json(original)
    paths = {}
    for variant, cutoff in VARIANTS.items():
        profile = deepcopy(base)
        profile["profileId"] = f"configured-regtest-nu7-nu8-{variant}"
        if variant != "omitted":
            profile["consensus"]["activations"]["nu8"] = cutoff
        paths[variant] = output / f"profile-{variant}.json"
        write_json(paths[variant], profile)
    return paths


def retain_prefix(corpus, output, scheduled):
    try:
        rows, _ = native.checked_inputs(corpus, scheduled)
        retained = output / "original-prefix"
        retained.mkdir()
        for row in rows:
            raw = native.block(corpus, row)
            path = retained / row["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as stream:
                stream.write(raw)
    except RuntimeError as error:
        raise ValueError(f"NU8 source prefix: {error}") from error
    index = b"".join((corpus / "prefix.index.jsonl").read_bytes().splitlines(keepends=True)[:len(rows)])
    (retained / "prefix.index.jsonl").write_bytes(index)
    return retained, rows, hashlib.sha256(index).hexdigest()


def rebind_prefix(retained, rows, index_sha256, original_manifest, profile, destination):
    destination.mkdir()
    # The work directory owns these files; link the immutable copied originals
    # to each derived corpus without copying the same payload three more times.
    for row in rows:
        name = row["path"]
        path = destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        os.link(retained / name, path)
    os.link(retained / "prefix.index.jsonl", destination / "prefix.index.jsonl")
    (destination / "controls.index.jsonl").write_bytes(b"")
    write_json(destination / "manifest.json", {
        "schemaVersion": 2, "profileId": read_json(profile)["profileId"], "profileSha256": identity(profile)["sha256"],
        "sourcePin": native.SOURCE_PIN, "firstHeight": 0, "lastHeight": 481,
        "receivedAt": original_manifest["receivedAt"], "indexSha256": index_sha256,
        "controlsSha256": hashlib.sha256(b"").hexdigest(), "selectedSnapshots": [481],
        "generation": {"scope": "byte-identical bounded prefix; only the distinct profile ID and future cutoff differ",
                       "originalIndexSha256": native.INDEX_SHA256}, "coverage": {},
    })


def raw_cases(path):
    for line in path.read_text().splitlines():
        row = json.loads(line)
        id = row["id"]
        require(row["outcome"] == "passed", f"{id}: compiled raw control failed")
        if id == "draft-registries":
            require(row["branchId"] == 0x42e13092 and row["activeBundles"] == [[i, 0] for i in range(7)]
                    and row["activeSighashes"] == [[i, 0] for i in (0, 2, 3, 4)], "incorrect compiled draft identity")
        else:
            parent, kind, code = RAW_CASES[id]
            require(row["caseScope"] == "supplied-state raw mixed preparation" and row["cutoffHeight"] == 600
                    and row["parentHeight"] == parent and row["candidateHeight"] == parent + 1,
                    f"{id}: incorrect supplied-state scope")
            require(len(row["observations"]) == 2 and all(
                step["kind"] == kind and step["code"] == code and step["stateUnchanged"] is True
                and step["providerCalls"] == step["shaCalls"] == step["blakeCalls"] == 0
                for step in row["observations"]), f"{id}: incorrect early refusal or exchange")
        yield id


def native_cases(path, profile, null_profile, binary, rows):
    yield from native_observations(path, profile, null_profile, identity(binary, executable=True)["sha256"], rows)


def validate_native_summary(result, profile, null_profile, binary_sha256, rows):
    """Validate a historical summary, without asserting raw observation closure."""
    require(type(result["schemaVersion"]) is int and result["schemaVersion"] in (1, 2)
            and result["scope"] == "historical-canopy-reference validate; H0..105 original checkpoint admission, H106..481 semantic commits; not projected runner or NU8 consensus"
            and result["candidateDispatchEvidence"] == "every verifier dispatch is preceded by a distinct attempt file",
            "native summary schema or scope differs")
    require(result["sourcePin"] == native.SOURCE_PIN and result["corpusIndexSha256"] == native.INDEX_SHA256
            and result["profileSha256"] == identity(profile)["sha256"]
            and result["nullProfileSha256"] == identity(null_profile)["sha256"]
            and result["binarySha256"] == binary_sha256, "native bindings differ")
    def accepted(row):
        return {"schemaVersion": 2, "outcome": "accepted", "stage": "commit", "reasonCode": "ok",
                "height": row["height"], "blockHash": row["blockHash"]}
    base = read_json(profile)
    require(base["profileId"] == "configured-regtest-nu7-nu8-scheduled"
            and base["consensus"]["activations"]["nu8"] == 482, "native profile differs")
    expected = deepcopy(base)
    expected["profileId"] = "configured-regtest-nu7-nu8-null"
    expected["consensus"]["activations"]["nu8"] = None
    require(read_json(null_profile) == expected, "native profile differs")
    require(len(rows) == 482 and [row["height"] for row in rows] == list(range(482)),
            "native original rows differ")
    scheduled = result["scheduled"]
    candidates = {f"{i:010}-{r['height']:010}-{r['rawSha256']}.raw": r['rawSha256']
                  for i, r in enumerate(rows[106:], 1)}
    require(scheduled["candidateFilesSha256"] == hashlib.sha256(native.canonical(candidates)).hexdigest(),
            "native candidate summary differs")
    require(scheduled["firstAccepted"] == accepted(rows[106]) and scheduled["lastAccepted"] == accepted(rows[481])
            and result["nullPositive"] == accepted(rows[106]), "native positive endpoint differs")
    hello = scheduled["hello"]
    require(hello.get("schemaVersion") == 2 and hello.get("outcome") == "ok"
            and hello.get("stage") == "initialize" and hello.get("reasonCode") == "ok"
            and hello.get("sourcePin") == native.SOURCE_PIN
            and hello.get("profileSha256") == identity(profile)["sha256"]
            and hello.get("profileId") == read_json(profile)["profileId"]
            and hello.get("parent") == {"height": 105, "hash": rows[105]["blockHash"]}
            and hello.get("genesis") == {"hash": rows[0]["blockHash"], "rawSha256": rows[0]["rawSha256"]},
            "native hello identity differs")
    require(scheduled["acceptedRange"] == [106, rows[-1]["height"]]
            and scheduled["candidateFileCount"] == len(candidates), "native summary continuation differs")
    snapshot = scheduled["snapshot"]
    require(snapshot["begin"]["state"]["height"] == 481
            and snapshot["begin"]["state"]["tip"] == rows[481]["blockHash"]
            and snapshot["begin"]["state"]["profileSha256"] == identity(profile)["sha256"]
            and snapshot["begin"]["state"]["profileId"] == read_json(profile)["profileId"]
            and hashlib.sha256(native.canonical(snapshot)).hexdigest() == scheduled["snapshotSha256"],
            "native summary snapshot differs")
    require(snapshot["begin"]["schemaVersion"] == snapshot["end"]["schemaVersion"] == 2
            and snapshot["begin"]["outcome"] == "snapshot_begin"
            and snapshot["end"]["outcome"] == "snapshot_end", "native snapshot frames differ")
    counts, ordinals = {}, {}
    for page in snapshot["pageIdentities"]:
        component = page["component"]
        require(page["ordinal"] == ordinals.get(component, 0) and type(page["count"]) is int
                and page["count"] >= 0 and len(page["sha256"]) == 64
                and all(c in "0123456789abcdef" for c in page["sha256"]),
                "native snapshot page identities differ")
        ordinals[component] = page["ordinal"] + 1
        counts[component] = counts.get(component, 0) + page["count"]
    require(len(snapshot["pagesSha256"]) == 64
            and all(c in "0123456789abcdef" for c in snapshot["pagesSha256"]),
            "native snapshot digest differs")
    require(set(counts) <= set(snapshot["end"]["counts"])
            and all(counts.get(k, 0) == v for k, v in snapshot["end"]["counts"].items()),
            "native snapshot page counts differ")
    require([item["case"] for item in scheduled["observations"]] == list(NATIVE_CASES),
            "native refusal cases differ")
    for item in scheduled["observations"]:
        require(item["response"] == {"schemaVersion": 2, "outcome": "unsupported", "stage": "capability",
                                     "reasonCode": "nu8", "height": 482}
                and item["newCandidateAttempts"] == 0
                and item["snapshotSha256"] == scheduled["snapshotSha256"]
                and item["candidateFilesSha256"] == scheduled["candidateFilesSha256"],
                "native refusal summary differs")


def native_observations(path, profile, null_profile, binary_sha256, rows):
    result = read_json(path)
    validate_native_summary(result, profile, null_profile, binary_sha256, rows)
    yield "native-below-scheduled"
    yield "native-below-null"
    for observed in result["scheduled"]["observations"]:
        yield "native-" + observed["case"]


def projected_cases(path, variant, profile, endpoint):
    report = read_json(path)
    positive = report["supported"]
    require(report["identities"]["profileSha256"] == identity(profile)["sha256"]
            and report["cutoffHeight"] == VARIANTS[variant] and report["initialized"]["outcome"] == "initialized"
            and report["genesisReceipt"]["ok"] is True and report["acceptedRange"] == [0, 481]
            and positive["outcome"] == "accepted" and positive["height"] == 481
            and positive["blockHash"] == endpoint["blockHash"] and report["supportedRawSha256"] == endpoint["rawSha256"]
            and report["primitiveJobs"] >= 481 and report["supportedReceipts"] and positive["historyStage"],
            f"{variant}: runner did not initialize and commit original H481 with checked jobs")
    yield f"runner-below-{variant}"
    refusals = report["refusals"]
    if variant != "scheduled":
        require(refusals == [], "unscheduled runner reported a configured refusal")
        return
    require([row["attempt"] for row in refusals] == [1, 2] and all(
        row["response"] == {"schemaVersion": 2, "outcome": "unsupported", "stage": "capability", "reasonCode": "nu8"}
        and row["parentHeight"] == row["candidateCoinbaseHeight"] == 481 and row["successorHeight"] == 482
        and row["rawSha256"] == endpoint["rawSha256"] and row["projections"] == 1 and row["primitiveJobs"] == 0
        and row["pending"]["reason"] == "prepare required" and row["snapshot"] == report["snapshot"] for row in refusals),
        "projected worker did not repeatedly refuse against its unchanged committed/pending state")
    yield "projected-worker-at-cutoff"


def run(root, output, args):
    cases = args.partial_qualification.cases
    artifacts = args.partial_qualification.artifacts
    commands = []
    args.partial_qualification.report = lambda: {"completedCaseIds": [case["id"] for case in cases],
                                                  "commands": commands}
    families = dict.fromkeys(FAMILIES, 0)

    def record(ids, evidence):
        binding = identity(evidence)
        artifacts.append(binding)
        for id in ids:
            family = CASE_FAMILIES[id]
            cases.append({"id": id, "outcome": "passed", "family": family, "executions": 1, "evidence": binding})
            families[family] += 1

    source = source_closure(root)
    _, stdout, _ = run_process(root, output, "raw-cutoff", [str(args.raw_probe)], commands, timeout=30)
    record(raw_cases(Path(stdout)), Path(stdout))
    profiles = fixture_profiles(root, output)
    artifacts.extend(identity(path) for path in profiles.values())
    corpus = args.inputs / "corpora/nu7"
    manifest_path = corpus / "manifest.json"
    index_path = corpus / "prefix.index.jsonl"
    original_inputs = [identity(root / PROFILE), identity(manifest_path), identity(index_path)]
    paths = {"runner": args.runner, "worker": args.worker, "rawProbe": args.raw_probe,
             "native": args.canopy_adapter, "historyBlake2b": args.history_blake2b,
             "era": args.inputs / "bin/historical-era-modern", "legacy": args.inputs / "bin/historical-era-legacy"}
    # Retain native and raw results independently if the full zcashd SDKs are missing.
    native_output = output / "native"
    run_process(root, output, "native-cutoff", [sys.executable, "-B", str(root / "tools/nu8_native_controls.py"),
                "--binary", str(paths["native"]), "--profile", str(profiles["scheduled"]), "--corpus", str(corpus),
                "--output", str(native_output)], commands, timeout=600)
    artifacts.append(identity(native_output / "configured-nu8-null.json"))
    native_report = native_output / "native-controls.json"
    retained, rows, index_sha256 = retain_prefix(corpus, output, profiles["scheduled"])
    record(native_cases(native_report, profiles["scheduled"], native_output / "configured-nu8-null.json", paths["native"], rows), native_report)
    import native_session_review
    sessions = native_session_review.check_pair(native_output, profiles["scheduled"], corpus, rows,
                                                identity(paths["native"], executable=True),
                                                profiles["scheduled"], corpus, native_output)
    artifacts.extend(identity(path) for path in sessions)
    executables = {name: identity(path, executable=True) for name, path in paths.items()}
    original_manifest = read_json(manifest_path)
    env = {**os.environ, "ZPOON_HISTORY_BLAKE2B": str(paths["historyBlake2b"].resolve())}
    for variant, profile in profiles.items():
        run_output = output / f"projected-{variant}"
        rebound = output / f"corpus-{variant}"
        rebind_prefix(retained, rows, index_sha256, original_manifest, profile, rebound)
        artifacts.append(identity(rebound / "manifest.json"))
        run_process(root, output, f"projected-{variant}", [str(paths["runner"]), "history-nu8", "--root", str(root),
                    "--profile", str(profile), "--corpus", str(rebound), "--adapter", str(paths["era"]),
                    "--legacy-adapter", str(paths["legacy"]), "--canopy-adapter", str(paths["native"]),
                    "--worker", str(paths["worker"]), "--params", str(args.inputs / "parameters"),
                    "--source-archives", str(args.source_archives), "--deadline-secs", "550", "--output", str(run_output)],
                    commands, timeout=560, env=env)
        projected = run_output / "nu8-projected-worker.json"
        record(projected_cases(projected, variant, profile, rows[-1]), projected)
    require_inventory(cases, families)
    require(source == source_closure(root) and all(identity(Path(item["path"])) == item for item in original_inputs)
            and all(identity(paths[name], executable=True) == item for name, item in executables.items()),
            "NU8 gate sources, inputs or executables changed during qualification")
    bindings = output / "nu8-identities.json"
    write_json(bindings, {"sourceSha256": source, "toolchains": json.loads(args.toolchains), "inputs": original_inputs,
                          "executables": executables, "profileVariants": {k: identity(v) for k, v in profiles.items()},
                          "boundedIndex": identity(retained / "prefix.index.jsonl"), "commands": commands})
    artifacts.append(identity(bindings))
    return families, cases, artifacts
