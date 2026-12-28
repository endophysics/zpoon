#!/usr/bin/env python3
"""Semantic readback of bounded Sprout evidence; never launches an archived executable."""
from __future__ import annotations

import argparse
from copy import deepcopy
import json
from pathlib import Path

from sprout_tree_cases import RAW_LITERALS, cases, case_expectation, digest, job, requests, require, sample, tree_trials
from sprout_tree_history import equal, identity, read_json, rows, select, wire
from sprout_tree_reference import Refusal, checked, construct, original, undisplay

ZEBRA_PIN = "534549fe6b4c851b4785515fd03380cbea9e1a23"
ZEBRA_EXE = "d35697b13fe9a8830e50a0d3ce4a80868496306c25972a53c4d64da3a347b488"
SDK = ("0512e9eb00f97172346e0fac854625d59771e4f7", "6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d")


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
            equal([select(js, ("anchor", "commitments", "nullifiers")) for js in tx["joinSplits"]], expected["splits"],
                  case.id + ": wrong original JoinSplit fields")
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


def inventory(root: Path) -> dict:
    files = sorted(root.rglob("*"))
    require(not any(path.is_symlink() for path in files), "symbolic link in evidence roles")
    return {str(path.relative_to(root)): identity(path) for path in files
            if path.is_file() and path != root / "manifest.json"}


def readback(root: Path, seal: str) -> dict:
    manifest_path = root / "manifest.json"
    manifest = read_json(manifest_path)
    equal(identity(manifest_path)["sha256"], seal, "stale or foreign outer manifest")
    equal(manifest["schema"], "sprout-tree-qualification/1", "unknown evidence scope")
    equal(inventory(root), manifest["files"], "missing, additional or altered packet role")
    profile = digest((root / "configured-regtest-nu5-sprout.json").read_bytes())
    suite = cases(root / "corpus", profile)
    report = {"native": native(root, suite, profile), "components": components(root, suite), "pure": pure(root, suite)}
    if manifest["lane"] == "with-history":
        from sprout_tree_history import verify
        built = read_json(root / "history/actor-build.json")
        for record in built["source"]["modules"].values():
            name = record["source"]
            equal(identity(root / "history/actor-source" / name)["sha256"], record["sha256"],
                  "measured actor source changed: " + name)
        report["history"] = verify(root / "history")
    elif manifest["lane"] != "components-only":
        raise ValueError("unsupported packet lane")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--seal")
    parser.add_argument("--create", choices=("components-only", "with-history"))
    args = parser.parse_args()
    if args.create:
        manifest = args.root / "manifest.json"
        with manifest.open("xb") as stream:
            stream.write(wire({"schema": "sprout-tree-qualification/1", "lane": args.create, "files": inventory(args.root)}))
        print(identity(manifest)["sha256"])
    else:
        print(wire(readback(args.root, args.seal)).decode(), end="")


if __name__ == "__main__":
    main()
