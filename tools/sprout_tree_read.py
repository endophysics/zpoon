#!/usr/bin/env python3
"""Semantic readback of bounded Sprout evidence; never launches an archived executable."""
from __future__ import annotations

import argparse
from copy import deepcopy
import json
from pathlib import Path
import re
import shutil

from sprout_tree_cases import RAW_LITERALS, cases, case_expectation, digest, job, requests, require, sample, tree_trials
from sprout_tree_history import equal, identity, read_json, rows, select, verify, wire
from sprout_tree_reference import Frontier, Refusal, checked, construct, original, undisplay

ZEBRA_PIN = "534549fe6b4c851b4785515fd03380cbea9e1a23"
ZEBRA_EXE = "d35697b13fe9a8830e50a0d3ce4a80868496306c25972a53c4d64da3a347b488"
SDK = ("0512e9eb00f97172346e0fac854625d59771e4f7", "6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d")
ORIGINAL_PACKET = "e998e1fd6a4128d944b7c507c0b4c5e79820160f76b9012472c78ebb089df7f2"
REUSED_MANIFEST = "original-manifest.json"
BOUNDARY_DEPLOYMENT = "history/boundary-deployment.json"
READER_OVERLAYS = ("sprout_tree_controls", "sprout_tree_history", "sprout_tree_read", "sprout_tree_reference")
HISTORY_CAPTURES = ("actor-build.json", "actor-source", "deployment.json", "joint", "retained")
NO_WORK_FILES = ("SproutTreeCases.lean", "stdin", "stdout", "stderr", "launch.json")


def native(root: Path, suite, profile: str) -> dict:
    folder = root / "zebra"
    equal(rows(folder / "stdin.jsonl"), requests(suite, profile), "native source/Job roster differs")
    provenance = read_json(folder / "identity.json")
    equal(provenance["executable"]["sha256"], ZEBRA_EXE, "foreign selected Zebra executable")
    equal(provenance["sourcePin"], ZEBRA_PIN, "foreign selected Zebra build pin")
    equal(provenance["architecture"], "Mach-O 64-bit executable arm64", "incorrect excluded executable architecture")
    measured = read_json(folder / "compiled-closure.json")
    equal(provenance["executable"], measured["programs"]["native"]["executable"], "Zebra executable not bound to native build")
    equal(provenance["revision"], measured["revision"], "foreign producer worktree")
    equal(provenance["sourcePin"], measured["vendorZebra"]["revision"], "foreign native dependency revision")
    for name in ("crates/offline-native/src/historical/nu5_primitives.rs", "vendor/zebra/zebra-chain/src/sprout/tree.rs"):
        equal(identity(folder / "source" / name), measured["inputs"][name], "selected exact native source differs: " + name)
    argv = (folder / "argv.lines").read_text().splitlines()
    equal([Path(arg).name for arg in argv], ["historical-canopy-reference", "--primitives", "--profile",
          "configured-regtest-nu5-sprout.json", "--prefix-index", "prefix.index.jsonl"], "foreign Zebra invocation")
    equal((folder / "exit").read_text(), "0\n", "native process failed")
    stream = iter(rows(folder / "stdout.jsonl"))
    hello = next(stream)
    equal(select(hello, ("outcome", "profileSha256", "sourcePin")), {"outcome": "ok", "profileSha256": profile,
          "sourcePin": ZEBRA_PIN}, "native hello does not bind profile/source")
    stats = []
    for case in suite:
        if not case.jobs:
            continue
        source = original(case.raw)
        project = next(stream)
        require(project.get("outcome") == "ok", case.id + ": original projection was refused")
        block = project["block"]
        equal(select(block, ("rawSha256", "parentHash", "hash")), {"rawSha256": source["rawSha256"],
              "parentHash": source["parentHash"], "hash": source["blockHash"]}, case.id + ": projected another original")
        for tx, expected in zip(block["transactions"], source["transactions"], strict=True):
            equal(tx["hash"], expected["txid"], case.id + ": wrong selected transaction")
            equal(tx["joinSplits"], expected["splits"], case.id + ": wrong original JoinSplit fields")
        for kind in case.jobs:
            response = next(stream)
            if kind == 4 and case.append_error:
                equal(select(response, ("outcome", "stage", "code")), {"outcome": "operational", "stage": "execute",
                      "code": case.append_error}, case.id + ": frontier failure class")
                require("receipts" not in response, case.id + ": malformed cache presented as consensus rejection")
                continue
            require(response["outcome"] == "ok", case.id + ": native operation not reached")
            [receipt] = response["receipts"]
            equal(receipt["job"], job(case, source, profile, kind), case.id + ": foreign native result")
            expected = case_expectation(case, source, kind, "zebra")
            equal(select(receipt, expected), expected, case.id + f": semantic disagreement kind {kind}")
        stats.append(case.id)
    equal(list(stream), [{"schemaVersion": 2, "outcome": "closed"}], "native exchange is missing its exact end")
    return {"cases": stats, "scope": "real selected Zebra primitive service; supplied states and structural inputs are not valid blocks"}


def cdata_schedule(suite) -> tuple[str, list[str]]:
    in_, out = [], []
    for left, right, literal in RAW_LITERALS:
        in_.append(f"compress {left.hex()} {right.hex()}")
        out.append(literal)

    def append(before, leaves, after=None, *, failure=None):
        in_.append(" ".join(["append", before, str(len(leaves)), *(undisplay(leaf).hex() for leaf in leaves)]))
        out.append(failure if failure else f"{after['leafCount']} {after['root']} {after['frontier']}")

    for item in tree_trials():
        target = item["expected"]
        failure = target.get("refusal")
        if failure in {"count", "root"}:
            continue  # CDataStream has no count/root claim fields.
        if item["id"] == "readable-long-one":
            failure = "codec tree has non-canonical representation of parent"
        elif failure == "codec":
            failure = "codec "  # raw streams retain the SDK-specific text
        elif failure == "capacity":
            failure = "append tree is full"
        append(item["frontier"], item["leaves"], target, failure=failure)
    for case in suite:
        if case.id not in {"branch-global-separated", "equal-root-different-frontier", "funded-mixed-h109"}:
            continue
        source = original(case.raw)
        result = construct(source, case.current, case.anchors, selection="modern")
        append(case.current["frontier"], [leaf["value"] for leaf in source["leaves"]], result["global"])
        for row in result["trace"]:
            leaves = source["transactions"][row["txIndex"]]["splits"][row["joinSplitIndex"]]["commitments"]
            append(row["inputFrontier"], leaves, {"leafCount": row["outputLeafCount"], "root": row["outputRoot"],
                                                "frontier": row["outputFrontier"]})
    return "\n".join(in_) + "\n", out


def components(root: Path, suite) -> dict:
    literal = root / "components/openssl"
    equal((literal / "stdin.raw").read_bytes().hex(), b"".join(left + right for left, right, _ in RAW_LITERALS).hex(),
          "foreign literal compression block")
    equal((literal / "stdout").read_text().splitlines(), [value for _, _, value in RAW_LITERALS], "independent unpadded literals differ")
    sent, expected = cdata_schedule(suite)
    for pin in SDK:
        folder = root / "components" / pin
        equal((folder / "stdin").read_text(), sent, "changed exact SDK tree schedule")
        for n, (got, want) in enumerate(zip((folder / "stdout").read_text().splitlines(), expected, strict=True)):
            require(got.startswith(want) if want.startswith("codec ") else got == want,
                    f"{pin}: pinned zcashd CDataStream operation differs at {n}")
    for leaf in (*SDK, "openssl"):
        folder = root / "components" / leaf
        equal([(folder / name).read_text() for name in ("build.exit", "exit")], ["0\n", "0\n"], leaf + ": did not execute")
        provenance = read_json(folder / "identity.json")
        require(provenance["executable"]["bytes"] > 0 and provenance["architecture"].endswith("arm64"), leaf + ": missing excluded executable identity")
        if leaf in SDK:
            equal(provenance["revision"], leaf, "wrong SDK revision")
            for name, binding in provenance["sourceFiles"].items():
                equal(identity(root / "sdk" / leaf / name), binding, f"{leaf}: changed exact SDK source role {name}")
            if leaf == SDK[0]:
                original_cpp = root / "sdk" / leaf / "src/zcash/IncrementalMerkleTree.cpp"
                original_lines = original_cpp.read_bytes().splitlines(keepends=True)
                retained = [line for line in original_lines
                            if not (line.startswith(b"template class ") and line.rstrip().endswith(b"PedersenHash>;"))]
                require(len(original_lines) - len(retained) == 4, "legacy producer removed other source")
                equal((folder / "SproutOnly.cpp").read_bytes().hex(), b"".join(retained).hex(),
                      "legacy compiler slice changed an actual Sprout body")
    return {"compressionLiterals": len(RAW_LITERALS), "sdkSourceComponentOperationsPerPin": len(expected),
            "scope": "exact pinned zcashd Sprout tree code and CDataStream; no full SDK, adjacent Sapling FFI or proof claim"}


def _trim_trace(rows_):
    return [{k: v for k, v in row.items() if not k.endswith("LeafCount")} for row in rows_]


def pure_schedule(suite) -> tuple[list[dict], list[dict]]:
    entries, outputs = [], []
    names = {"branch-global-separated", "cross-transaction-intermediate", "forward-intermediate", "unknown-original-anchor",
             "equal-root-equal-frontier", "equal-root-different-frontier", "funded-mixed-h109", "healthy-h110",
             "supplied-one-over", "supplied-fill-to-capacity", "supplied-readable-not-canonical", "effective-v2-alias-source-only"}
    for case in suite:
        if case.id not in names:
            continue
        if case.id == "supplied-fill-to-capacity":
            anchors = [{**case.anchors[0]}] if case.anchors else [next(i for i in suite if i.id == "branch-global-separated").anchors[0]]
        else:
            anchors = case.anchors
        request = {"id": case.id, "raw": case.raw.hex(), "current": case.current, "anchors": anchors, "comparisons": []}
        entries.append(request)
        source = original(case.raw)
        try:
            result = construct(source, case.current, anchors, selection="replace")
        except Refusal as error:
            outputs.append({"refusal": "global capacity" if str(error) == "capacity" and case.id == "supplied-one-over" else str(error)})
            continue
        leaves = [{**row, "source": undisplay(row["value"]).hex()} for row in source["leaves"]]
        native_rows = _trim_trace(result["trace"])
        expected = {**result, "leaves": leaves, "comparisons": []}
        if not source["leaves"]:
            # Preserve the archived client schedule. Reissued packets separately require no_work().
            outputs.append(expected)
            continue
        request["comparisons"].append({"global": result["global"], "trace": native_rows})
        expected["comparisons"].append("ok")
        if case.id == "branch-global-separated":
            last = native_rows[-1]
            substitute = {"root": last["outputRoot"], "frontier": last["outputFrontier"], "leafCount": result["global"]["leafCount"]}
            copied = deepcopy(native_rows)
            copied[-1].update({k: v for k, v in native_rows[0].items() if k not in {"txIndex", "joinSplitIndex"}})
            wrong = deepcopy(native_rows)
            wrong[-1]["outputRoot"] = native_rows[0]["outputRoot"]
            wrong_frontier = deepcopy(native_rows)
            wrong_frontier[-1]["outputFrontier"] = native_rows[0]["outputFrontier"]
            wrong_source = deepcopy(native_rows)
            first = result["trace"][0]
            supplied_tree = checked({"root": first["inputRoot"], "frontier": first["inputFrontier"],
                                     "leafCount": first["inputLeafCount"]})
            supplied_second = undisplay(source["transactions"][first["txIndex"]]["splits"][0]["commitments"][1])
            wrong_result = supplied_tree.append((sample(206), supplied_second)).observe()
            wrong_source[0].update(outputRoot=wrong_result["root"], outputFrontier=wrong_result["frontier"])
            request["comparisons"].extend([{"global": substitute, "trace": native_rows},
                *[{"global": result["global"], "trace": rows_} for rows_ in (copied, wrong, wrong_frontier, wrong_source)]])
            expected["comparisons"].extend(["sprout-current-comparison", *["sprout-trace-comparison"] * 4])
        if case.id == "equal-root-different-frontier":
            for policy in ("modern", "zebra"):
                alternative = construct(source, case.current, anchors, selection=policy)
                request["comparisons"].append({"global": alternative["global"], "trace": _trim_trace(alternative["trace"])})
                expected["comparisons"].append("sprout-trace-comparison")
        outputs.append(expected)
    return entries, outputs


def pure(root: Path, suite) -> dict:
    entries, outputs = pure_schedule(suite)
    folder = root / "lean"
    equal(rows(folder / "stdin"), entries, "changed pure client inputs")
    equal((folder / "exit").read_text(), "0\n", "pure client did not execute")
    for case, got, want in zip(entries, rows(folder / "stdout"), outputs, strict=True):
        equal(got, want, case["id"] + ": pure original-source client disagrees")
    return {"cases": [case["id"] for case in entries], "scope": "public pure client and production comparator, not supplied-block acceptance"}


def no_work_schedule(root: Path, suite, profile: str) -> tuple[dict, dict]:
    [case] = [case for case in suite if case.id == "supplied-readable-not-canonical"]
    source = original(case.raw)
    require(not source["leaves"], "no-work comparator fixture has new Sprout leaves")
    target = job(case, source, profile, 4)
    [response] = [response for request, response in zip(rows(root / "zebra/stdin.jsonl"),
                                                        rows(root / "zebra/stdout.jsonl"), strict=True)
                  if request.get("jobs") == [target]]
    equal(response["outcome"], "ok", "real Zebra no-work append did not finish")
    [receipt] = response["receipts"]
    equal(receipt["job"], target, "foreign Zebra no-work append")
    canonical = checked(case.current).observe()
    writer = {"root": receipt["sproutRoot"], "frontier": receipt["sproutFrontier"], "leafCount": canonical["leafCount"]}
    equal(writer, canonical, "real Zebra no-work writer image")
    require(writer != case.current, "no-work fixture no longer distinguishes the installed cache and native writer")
    empty = Frontier().observe()
    variants = [writer, {**writer, "root": empty["root"]}, {**writer, "leafCount": writer["leafCount"] + 1},
                {**writer, "frontier": empty["frontier"]}, case.current]
    return ({"id": case.id, "raw": case.raw.hex(), "current": case.current, "anchors": case.anchors,
             "comparisons": [{"global": value, "trace": []} for value in variants]},
            {"global": case.current, "trace": [], "leaves": [],
             "comparisons": ["ok", *["sprout-current-comparison"] * 4]})


def no_work(root: Path, suite, profile: str, build: dict) -> dict:
    folder = root / "lean-no-work"
    launch = read_json(folder / "launch.json")
    request, expected = no_work_schedule(root, suite, profile)
    equal(launch["exit"], 0, "separate Lean no-work client did not execute")
    equal(launch["compiler"], select(build["compiler"], ("version", "sha256")), "foreign Lean no-work compiler")
    equal(launch["sourceCommit"], build["sourceRevision"], "foreign Lean no-work source revision")
    driver, flag, client = launch["argv"]
    equal([Path(driver).name, flag, Path(client).name], ["lean", "--run", "SproutTreeCases.lean"],
          "foreign Lean no-work invocation")
    equal(launch["environment"]["LEAN_NUM_THREADS"], "1", "unexpected Lean no-work thread count")
    equal(launch["inputs"], {name: identity(folder / name)["sha256"] for name in ("stdin", "SproutTreeCases.lean")},
          "changed Lean no-work client or input")
    equal(launch["outputs"], {name: identity(folder / name)["sha256"] for name in ("stdout", "stderr")},
          "changed Lean no-work output")
    equal(identity(folder / "SproutTreeCases.lean"), identity(root / "lean/SproutTreeCases.lean"), "foreign Lean no-work client")
    equal(rows(folder / "stdin"), [request], "changed real no-work receipt or comparator controls")
    equal(rows(folder / "stdout"), [expected], "Lean no-work writer comparison or exact cache preservation differs")
    equal((folder / "stderr").read_bytes().hex(), "", "unexpected Lean no-work diagnostics")
    return {"case": request["id"], "source": launch["sourceCommit"], "compiler": launch["compiler"],
            "observations": dict(zip(("actual-zebra-writer", "wrong-root", "wrong-count", "wrong-frontier", "noncanonical-echo"),
                                    expected["comparisons"], strict=True))}


def inventory(root: Path) -> dict:
    files = sorted(root.rglob("*"))
    require(not any(path.is_symlink() for path in files), "symbolic link in evidence roles")
    return {str(path.relative_to(root)): identity(path) for path in files
            if path.is_file() and path != root / "manifest.json"}


def current_role(name: str) -> bool:
    return any(name == "history/" + role or name.startswith("history/" + role + "/") for role in HISTORY_CAPTURES)


def reused_role(name: str) -> bool:
    return not current_role(name) and name not in {f"tools/{module}.py" for module in READER_OVERLAYS}


def reused_packet(root: Path, files: dict) -> None:
    origin = root / REUSED_MANIFEST
    equal(identity(origin)["sha256"], ORIGINAL_PACKET, "foreign reuse manifest")
    archived = read_json(origin)["files"]
    for name, binding in archived.items():
        if reused_role(name):
            equal(files.get(name), binding, "changed reused role: " + name)
    equal(files.get(BOUNDARY_DEPLOYMENT), archived["history/deployment.json"], "changed boundary worker deployment")


def assemble(root: Path, base: Path, history: Path, source: str, observation: Path) -> str:
    """Replace only the selected reader and joint/retained captures in a new directory."""
    original_manifest = base / "manifest.json"
    equal(identity(original_manifest)["sha256"], ORIGINAL_PACKET, "foreign archive for packet reuse")
    archived = read_json(original_manifest)["files"]
    build = read_json(history / "actor-build.json")
    require(re.fullmatch(r"[0-9a-f]{40}", source) is not None, "missing history producer source revision")
    equal(build["sourceRevision"], source, "unexpected captured history producer")
    root.mkdir()
    for name in archived:
        if reused_role(name):
            dst = root / name
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(base / name, dst)
    for module in READER_OVERLAYS:
        filename = module + ".py"
        shutil.copyfile(Path(__file__).with_name(filename), root / "tools" / filename)
    shutil.copyfile(original_manifest, root / REUSED_MANIFEST)
    shutil.copyfile(base / "history/deployment.json", root / BOUNDARY_DEPLOYMENT)
    for name in ("actor-build.json", "deployment.json"):
        shutil.copyfile(history / name, root / "history" / name)
    for lane in ("joint", "retained"):
        folder = root / "history" / lane
        folder.mkdir()
        for name in ("stdin", "stdout", "stderr", "calls", "launch.json"):
            shutil.copyfile(history / lane / name, folder / name)
    for record in build["source"]["modules"].values():
        name = Path(record["source"])
        require(not name.is_absolute() and ".." not in name.parts, "non-local measured actor source")
        dst = root / "history/actor-source" / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(history / "actor-source" / name, dst)
    folder = root / "lean-no-work"
    folder.mkdir()
    for name in NO_WORK_FILES:
        shutil.copyfile(observation / name, folder / name)
    manifest = root / "manifest.json"
    files = inventory(root)
    reused_packet(root, files)
    manifest.write_bytes(wire({"schema": "sprout-tree-qualification/2", "lane": "with-history",
                               "historySource": source, "files": files}))
    return identity(manifest)["sha256"]


def readback(root: Path, seal: str) -> dict:
    manifest_path = root / "manifest.json"
    manifest = read_json(manifest_path)
    equal(identity(manifest_path)["sha256"], seal, "stale or foreign outer manifest")
    schema = manifest["schema"]
    require(schema in {"sprout-tree-qualification/1", "sprout-tree-qualification/2"}, "unknown evidence scope")
    equal(inventory(root), manifest["files"], "missing, additional or altered packet role")
    refreshed = schema == "sprout-tree-qualification/2"
    if refreshed:
        equal(manifest["lane"], "with-history", "reissued archive must include the current history lane")
    profile = digest((root / "configured-regtest-nu5-sprout.json").read_bytes())
    suite = cases(root / "corpus", profile)
    report = {"native": native(root, suite, profile), "components": components(root, suite), "pure": pure(root, suite)}
    if manifest["lane"] == "with-history":
        built = read_json(root / "history/actor-build.json")
        for record in built["source"]["modules"].values():
            name = record["source"]
            equal(identity(root / "history/actor-source" / name)["sha256"], record["sha256"],
                  "measured actor source changed: " + name)
        if refreshed:
            source = manifest["historySource"]
            require(re.fullmatch(r"[0-9a-f]{40}", source) is not None, "missing history producer source revision")
            report["history"] = verify(root / "history", source_revision=source, boundary_deployment=root / BOUNDARY_DEPLOYMENT)
            report["historyProvenance"] = {"current": source, "boundary": read_json(root / BOUNDARY_DEPLOYMENT)["source"],
                                           "reusedManifest": ORIGINAL_PACKET}
            report["noWorkComparator"] = no_work(root, suite, profile, built)
            reused_packet(root, manifest["files"])
        else:
            report["history"] = verify(root / "history")
    elif manifest["lane"] != "components-only":
        raise ValueError("unsupported packet lane")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--seal")
    mode.add_argument("--create", choices=("components-only", "with-history"))
    mode.add_argument("--no-work-stdin", action="store_true", help="emit one exact request for the separate Lean observation")
    mode.add_argument("--assemble", type=Path, metavar="ARCHIVED_PACKET", help="assemble a new packet without rerunning producers")
    parser.add_argument("--history", type=Path, help="new history capture with measured build and actor-source")
    parser.add_argument("--history-source", help="expected source revision of both newly captured history actors")
    parser.add_argument("--no-work", type=Path, help="separate Lean no-work observation directory")
    args = parser.parse_args()
    if args.assemble is not None:
        if args.history is None or args.history_source is None or args.no_work is None:
            parser.error("--assemble requires --history, --history-source and --no-work")
        print(assemble(args.root, args.assemble, args.history, args.history_source, args.no_work))
    elif args.no_work_stdin:
        profile = digest((args.root / "configured-regtest-nu5-sprout.json").read_bytes())
        suite = cases(args.root / "corpus", profile)
        request, _ = no_work_schedule(args.root, suite, profile)
        print(wire(request).decode(), end="")
    elif args.create:
        manifest = args.root / "manifest.json"
        with manifest.open("xb") as stream:
            stream.write(wire({"schema": "sprout-tree-qualification/1", "lane": args.create, "files": inventory(args.root)}))
        print(identity(manifest)["sha256"])
    else:
        print(wire(readback(args.root, args.seal)).decode(), end="")


if __name__ == "__main__":
    main()
