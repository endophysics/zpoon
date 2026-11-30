"""Export attributable NU7 review records without copying a local run directory."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re

import catalog
import historical_cases
from execution import CONTROL_GATES, load_json
from historical_adversarial import INDEPENDENT_RULE_PROOFS, _expect_results, required_operators, settings
from historical_effective_v2_bytes import FAMILIES as SPROUT_FAMILIES, GATE as SPROUT_GATE, SCOPE as SPROUT_SCOPE
from historical_v1_block_bytes import FAMILIES as BLOCK_FAMILIES, GATE as BLOCK_GATE, SCOPE as BLOCK_SCOPE
from historical_v1_bytes import FAMILIES as V1_FAMILIES, GATE as V1_GATE, SCOPE as V1_SCOPE
from legacy_v1_cases import GENESIS_BLOCK_SHA, GENESIS_SLICE_SHA, GENESIS_START, GENESIS_STOP, GENESIS_TXID
from legacy_v1_block_cases import GENESIS_TRANSACTION_SPANS
from historical_review_capsule import export_nu7
from integrity import read_contract
from observations import canonical_hash, fresh_pass, identity, sha256, source_closure
from qualification import require
from zpoon import ROOT, toolchain_identities

# The only bytes copied directly from a run are selected public fixture exchanges,
# audited Lean witnesses, and individual control transcripts.
HOST_PATH = re.compile(rb"(?<![\w:/])/(?:home|Users|root|tmp|private/tmp|var/folders|nix/store)/")
LANES = {
    "configured-regtest-nu7": ("nu7Ledger", "nu7PublicParameterLedger", "nu7ReviewOmissionRejections"),
    "configured-regtest-nu7-funding": ("nu7FundingLedger", "nu7FundingReviewOmissionRejections"),
}
PUBLIC_HEADERS = "profile::tests::public_nu7_parameters_match_zebra_and_independent_integer_crossovers"
COMPILED_WITNESSES = ("genesis", "accountingCountermodel", "difficultyCountermodel")


def _one(rows, label: str):
    rows = list(rows)
    require(len(rows) == 1, f"expected one {label}, found {len(rows)}")
    return rows[0]


def _portable(value, roots: dict[Path, str], aliases: dict[str, str]):
    if isinstance(value, dict):
        return {key: _portable(item, roots, aliases) for key, item in value.items()}
    if isinstance(value, list):
        return [_portable(item, roots, aliases) for item in value]
    if isinstance(value, str):
        name, sep, rhs = value.partition("=")
        if sep and name.isidentifier() and rhs.startswith("/"):
            return name + sep + _portable(rhs, roots, aliases)
    if isinstance(value, str) and value.startswith("/") and "\n" not in value:
        if value in aliases:
            return aliases[value]
        path = Path(value)
        for root, label in roots.items():
            if path.is_relative_to(root):
                return f"{label}/{path.relative_to(root).as_posix()}"
        return f"recorded:{path.name}"
    return value


def _put(output: Path, relative: str, data: bytes) -> None:
    require(HOST_PATH.search(data) is None, f"host path in portable {relative}")
    path = output / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)


def _copy(output: Path, relative: str, bound: dict, aliases: dict[str, str]) -> None:
    path = Path(bound["path"])
    require(identity(path) == bound, f"changed retained evidence for {relative}")
    _put(output, relative, path.read_bytes())
    aliases[bound["path"]] = f"evidence/{relative}"


def _bound(stage: dict, name: str) -> dict:
    return _one((item for item in stage["evidence"] if Path(item["path"]).name == name), name)


def _campaign(path: Path, tier: str, source: str, contract: str) -> dict:
    report = load_json(path)
    require((report["status"], report["tier"], report["selection"], report["sourceSha256"], report["contractSha256"])
            == ("passed", tier, "complete", source, contract), f"not a current complete {tier} campaign")
    required = historical_cases.campaign_requirements(ROOT, digest=contract)
    _, seed, generated = settings(ROOT, tier)
    if tier == "fast":
        generated = 0
    require((report["seed"], report["generatedCasesPerFamily"]) == (seed, generated),
            f"{tier} campaign used a different seed or generated-case budget")
    historical_cases.require_completed(required, report["plannedCases"], report["cases"], seed=seed, generated=generated)
    operators = required_operators()
    if tier == "fast":
        operators = {name: operators[name] for name in required["fast_operators"]}
    require(report["selectedOperators"] == list(operators), f"incomplete {tier} operator inventory")
    _expect_results(report["experiments"], operators)
    return report


def export(bounded: Path, fast: Path, output: Path) -> None:
    contract = read_contract(ROOT / "requirements/current-contract.json")["digest"]
    source = source_closure(ROOT)
    toolchains = toolchain_identities(native=True)
    model = catalog.load(ROOT)
    expected = {row["selector"] for row in model["scenarios"] if row.get("selector")} | CONTROL_GATES.keys()
    report = load_json(bounded)
    stages = {row["scenario"]: row for row in report["observations"]}
    require(report["status"] == "passed" and report["requiredLanes"] == sorted(expected)
            and len(stages) == len(report["observations"]) and stages.keys() == expected
            and all(fresh_pass(row, contract=contract, source=source, toolchains=toolchains) for row in stages.values()),
            "review requires every current bounded qualification stage")
    mandatory = Path(_bound(stages["historical-adversarial"], "adversarial.json")["path"])
    campaigns = {tier: (path, _campaign(path, tier, source, contract))
                 for tier, path in (("fast", fast), ("mandatory", mandatory))}

    output.mkdir()
    roots = {ROOT: "source", bounded.parent: "recorded:bounded", fast.parent: "recorded:fast"}
    command = stages["configured-regtest-nu7"]["command"]

    def option(name: str) -> Path:
        return Path(command[command.index(name) + 1]).resolve(strict=True)

    roots.update({
        option("--corpus").parent: "inputs/corpora",
        option("--params"): "inputs/parameters",
        option("--source-archives"): "inputs/sources",
        option("--adapter").parent: "inputs/bin",
    })
    # Bound run roots take precedence when the ordinary default artifact directory
    # puts the reports below the checkout.
    roots = dict(sorted(roots.items(), key=lambda row: -len(row[0].parts)))
    aliases: dict[str, str] = {}

    def emit(relative: str, value) -> None:
        data = json.dumps(_portable(value, roots, aliases), indent=2, sort_keys=True, ensure_ascii=False)
        _put(output, relative, (data + "\n").encode())

    for experiment in campaigns["mandatory"][1]["experiments"]:
        if experiment["id"] in INDEPENDENT_RULE_PROOFS:
            prefix = f"compiled-witnesses/{experiment['id']}"
            formal = experiment["formal"]
            _copy(output, f"{prefix}/witness.lean", formal["witness"], aliases)
            _copy(output, f"{prefix}/mutation.diff", experiment["patch"], aliases)
            _put(output, f"{prefix}/diagnostic.log", (formal["diagnostic"] + "\n").encode())
        for kind in COMPILED_WITNESSES:
            for side, witness in experiment.get(kind, {}).items():
                prefix = f"compiled-witnesses/{experiment['id']}/{side}"
                _copy(output, f"{prefix}/witness.lean", witness["script"], aliases)
                for stream in ("stdout", "stderr"):
                    _copy(output, f"{prefix}/{stream}.log", witness["compilation"][stream], aliases)
        if any(kind in experiment for kind in COMPILED_WITNESSES):
            _copy(output, f"compiled-witnesses/{experiment['id']}/mutation.diff", experiment["patch"], aliases)

    for gate, case, stream in (("catalog-integrity", "review_capsule_controls", "stderr"),
                               ("lean-integrity", "lean_integrity_mutations", "stdout")):
        stage = stages[gate]
        receipt = load_json(Path(stage["receipt"]["path"]))
        control = _one((row for row in receipt["cases"] if row["label"] == case), case)
        _copy(output, f"controls/{case}.log", control[stream], aliases)
        emit(f"controls/{gate}.json", receipt)
    adversarial = stages["historical-adversarial"]
    emit("controls/historical-adversarial.json", load_json(Path(adversarial["receipt"]["path"])))

    wire = stages[V1_GATE]
    wire_receipt = load_json(Path(wire["receipt"]["path"]))
    wire_binding = _bound(wire, "v1-field-comparison.json")
    wire_record = load_json(Path(wire_binding["path"]))
    genesis = _one((row for row in wire_record["observations"] if row["family"] == "original-v1-fields"),
                   "original V1 projection")
    require(set(wire_receipt["families"]) == V1_FAMILIES and wire_record["scope"] == V1_SCOPE
            and wire_record["nativeStage"] == "project"
            and wire_record["originalBlock"]["rawSha256"] == GENESIS_BLOCK_SHA
            and genesis["txIndex"] == 0 and genesis["slice"] == {
                "start": GENESIS_START, "stop": GENESIS_STOP, "sha256": GENESIS_SLICE_SHA}
            and genesis["lean"]["txid"] == GENESIS_TXID
            and all(item in wire["executables"] for item in wire_record["executables"]),
            "portable V1 results do not bind the original indexed slice and selected provider")
    for name in ("native-requests.jsonl", "pinned-zcashd.stdout.log", "pinned-zcashd.stderr.log",
                 "original-v1-fields.blk",
                 "original-v1-fields.json", "original-v1-fields.stdout.log", "synthetic-v1-representation.blk",
                 "synthetic-v1-representation.json", "synthetic-v1-representation.stdout.log"):
        _copy(output, f"legacy-v1/{name}", _bound(wire, name), aliases)
    emit(f"controls/{V1_GATE}.json", wire_receipt)
    emit("legacy-v1/v1-field-comparison.json", {"originalSha256": wire_binding["sha256"], "record": wire_record})

    block = stages[BLOCK_GATE]
    block_receipt = load_json(Path(block["receipt"]["path"]))
    block_binding = _bound(block, "v1-block-framing-comparison.json")
    block_record = load_json(Path(block_binding["path"]))
    require(set(block_receipt["families"]) == BLOCK_FAMILIES and block_record["scope"] == BLOCK_SCOPE
            and block_record["nativeStage"] == "project" and block_record["admission"] == "not-run"
            and block_record["originalBlock"]["rawSha256"] == GENESIS_BLOCK_SHA
            and all(item in block["executables"] for item in block_record["executables"]),
            "portable V1 block results do not bind the original fixture and selected provider")
    genesis_block = _one((row for row in block_record["observations"]
                          if row["family"] == "original-v1-block-framing"), "original V1 block framing")
    require(genesis_block["lean"]["transactionSpans"] == GENESIS_TRANSACTION_SPANS,
            "portable V1 block evidence lost the derived genesis extent")
    for name in ("native-requests.jsonl", "pinned-zcashd-block-framing.stdout.log",
                 "pinned-zcashd-block-framing.stderr.log",
                 *(f"{row['family']}{suffix}" for row in block_record["observations"]
                   for suffix in (".blk", ".json", ".stdout.log"))):
        _copy(output, f"legacy-v1-block/{name}", _bound(block, name), aliases)
    emit(f"controls/{BLOCK_GATE}.json", block_receipt)
    emit("legacy-v1-block/v1-block-framing-comparison.json",
         {"originalSha256": block_binding["sha256"], "record": block_record})

    sprout = stages[SPROUT_GATE]
    sprout_receipt = load_json(Path(sprout["receipt"]["path"]))
    sprout_binding = _bound(sprout, "effective-v2-sprout-comparison.json")
    sprout_record = load_json(Path(sprout_binding["path"]))
    require(set(sprout_receipt["families"]) == SPROUT_FAMILIES and sprout_record["scope"] == SPROUT_SCOPE
            and sprout_record["nativeStage"] == "project" and sprout_record["admission"] == "not-run"
            and all(item in sprout["executables"] for item in sprout_record["executables"])
            and all(item in sprout["inputs"] for item in sprout_record["boundInputs"]),
            "portable Sprout evidence does not bind its native stage, fixtures, and executables")
    # The comparison binds stdin directly; the control receipt's artifact list
    # contains the captured logs but not this native invocation input.
    native_stdin = sprout_record["nativeInvocation"]["stdin"]
    require(Path(native_stdin["path"]) == Path(sprout_binding["path"]).with_name("native-requests.jsonl"),
            "Sprout native request did not originate in its component output")
    _copy(output, "effective-v2-sprout/native-requests.jsonl", native_stdin, aliases)
    for name in ("pinned-zcashd-effective-v2.stdout.log",
                 "pinned-zcashd-effective-v2.stderr.log",
                 *(f"ordinary-{row['family']}.{stream}.log" for row in sprout_record["ordinaryCompiles"]
                   for stream in ("stdout", "stderr"))):
        _copy(output, f"effective-v2-sprout/{name}", _bound(sprout, name), aliases)
    for row in sprout_record["observations"]:
        case = row["case"]
        for key, suffix in (("frame", ".blk"), ("request", ".json")):
            name = case + suffix
            binding = _bound(sprout, name)
            require(binding == row[key], f"changed effective-V2 {key} binding for {case}")
            _copy(output, f"effective-v2-sprout/{name}", binding, aliases)
        name = case + ".stdout.log"
        _copy(output, f"effective-v2-sprout/{name}", _bound(sprout, name), aliases)
    emit(f"controls/{SPROUT_GATE}.json", sprout_receipt)
    emit("effective-v2-sprout/effective-v2-sprout-comparison.json",
         {"originalSha256": sprout_binding["sha256"], "record": sprout_record})

    primary = stages["configured-regtest-nu7"]
    policy_observers = [item for item in primary["evidence"]
                        if Path(item["path"]).parent.name == "nu7-public-policy"]
    require(policy_observers, "missing paired public/configured policy observer receipts")
    for item in policy_observers:
        path = Path(item["path"])
        if path.name.endswith(".argv.json"):
            emit(f"policy-observers/{path.name}", {"originalSha256": item["sha256"],
                                                  "arguments": json.loads(path.read_bytes())})
        elif path.suffix == ".json":
            _copy(output, f"policy-observers/{path.name}", item, aliases)
    difficulty = {Path(item["path"]).name: item for group in ("inputs", "evidence") for item in primary[group]
                  if Path(item["path"]).parent.name == "nu7-difficulty-vectors"}
    expected = {"lean-vectors.json", "native-vectors.json", "lean.json", "zebra.json", "lean.stderr",
                "zebra.stderr", "lean.argv.json", "zebra.argv.json", "difficulty-comparison.json"}
    require(difficulty.keys() == expected, "incomplete exact difficulty evidence")
    selection = _one((row for row in model["scenarios"] if row.get("selector") == primary["scenario"]),
                     "exact difficulty scenario")
    comparison = load_json(Path(difficulty["difficulty-comparison.json"]["path"]))
    inventory = comparison["fixtureInventory"]
    require(comparison["inventorySha256"] == canonical_hash(inventory) == selection["difficulty_vectors_sha256"]
            and inventory["leanFixtureSha256"] == difficulty["lean-vectors.json"]["sha256"]
            and inventory["nativeRequestSha256"] == difficulty["native-vectors.json"]["sha256"],
            "portable difficulty evidence differs from the selected fixture inventory")
    for name, item in sorted(difficulty.items()):
        if not name.endswith(".argv.json") and name != "difficulty-comparison.json":
            _copy(output, f"difficulty/{name}", item, aliases)
    for name in ("lean.argv.json", "zebra.argv.json", "difficulty-comparison.json"):
        item = difficulty[name]
        emit(f"difficulty/{name}", {"originalSha256": item["sha256"],
                                   "record": load_json(Path(item["path"]))})
    native_tests = _bound(primary, "historical-canopy-reference.tested.json")
    header_test = _one((row for row in load_json(Path(native_tests["path"]))["results"]
                        if row["test"] == PUBLIC_HEADERS), "public header test")
    headers = [json.loads(line) for line in header_test["stdout"].splitlines() if line.startswith("{")]
    require(header_test["exitCode"] == 0 and [row["network"] for row in headers] == ["mainnet", "testnet"],
            "missing successful numeric public header boundary results")
    emit("public-headers.json", {"receipt": native_tests, "test": PUBLIC_HEADERS, "rows": headers})

    for name, detail in LANES.items():
        stage = stages[name]
        emit(f"{name}.json", {key: stage["detail"][key] for key in detail})
    for tier, (path, campaign) in campaigns.items():
        emit(f"campaign-{tier}.json", {"originalSha256": sha256(path), **{
            key: value for key, value in campaign.items() if key != "reproduce"}})

    capsule = export_nu7(bounded, output / "capsule")
    for path in (output / "capsule").rglob("*"):
        if path.is_file() and path.suffix != ".raw":
            require(HOST_PATH.search(path.read_bytes()) is None, f"host path in portable capsule/{path.name}")
    portable_toolchains = {**toolchains, "clang": "\n".join(
        line for line in toolchains["clang"].splitlines() if not line.startswith("InstalledDir:"))}
    emit("qualification.json", {
        "schemaVersion": 1, "sourceSha256": source, "contractSha256": contract,
        "boundedObservationSha256": sha256(bounded), "capsuleManifestSha256": capsule,
        "toolchains": portable_toolchains, "requiredLanes": report["requiredLanes"],
        "stages": [{key: row[key] for key in ("scenario", "status", "executions", "scenarios", "inputs",
                                              "executables", "receipt", "command")}
                   for row in report["observations"]],
    })


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bounded", type=Path, help="passed bounded observations.json")
    parser.add_argument("fast", type=Path, help="passed complete fast adversarial.json")
    parser.add_argument("output", type=Path, help="fresh evidence directory")
    args = parser.parse_args()
    try:
        export(args.bounded.resolve(strict=True), args.fast.resolve(strict=True), args.output)
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, f"NU7 review evidence: {error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
