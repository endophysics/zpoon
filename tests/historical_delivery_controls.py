#!/usr/bin/env python3
"""Exercise the normal role-04 reader on the early historical handoff and resealed contradictions."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


TOOLS = Path(__file__).resolve().parents[1] / "tools"
CONTRACT = "requirements/current-contract.json"


def wire(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def identity(data):
    return dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())


def load(path):
    return json.loads(path.read_bytes())


def controls(base, pin):
    with tempfile.TemporaryDirectory(prefix="historical-delivery-controls-") as temp:
        work = Path(temp).resolve()
        original = work / "expanded-early"
        base_index = load(base)
        capsule = base.with_name("capsule.py")
        cases = []

        def run(program, *args, error=None):
            result = subprocess.run([sys.executable, "-I", "-S", "-B", str(program), *map(str, args)],
                                    cwd=work, env={"PATH": "", "HOME": temp, "LC_ALL": "C.UTF-8"},
                                    capture_output=True, timeout=30)
            if error is None:
                if result.returncode or result.stderr:
                    raise ValueError((args, result.returncode, result.stdout, result.stderr))
            elif (result.returncode != 4 or error.encode() not in result.stderr or result.stdout):
                raise ValueError((args, result.returncode, result.stdout, result.stderr))
            return result

        run(capsule, "compose", base, pin, "04", original)
        gateway = load(original / "DELIVERY.json")
        lane = gateway["checkpoint"]["historical"]
        track = lane["track"]
        packet = lane["packet"]
        provider_track = load(original / packet / "providers/providers.json")["track"]
        if track != "nu8" or provider_track != "main":
            raise ValueError("control requires the original NU8 checkpoint with main-only providers")

        reader = "tools/joinsplit_local.py"
        source_reader = f"source/{track}/{reader}"
        updates = {"read_roles.py": (TOOLS / "delivery_read.py").read_bytes(),
                   lane["reader"]: (TOOLS / "delivery_historical.py").read_bytes(),
                   source_reader: (TOOLS.parent / reader).read_bytes()}
        readers = {name: identity(raw) for name, raw in updates.items()}
        gateway["controlReaderOverlay"] = readers
        ledger_name = f"assurance/{track}/source.json"
        ledger = load(original / ledger_name)
        ledger[reader] = readers[source_reader]
        updates[ledger_name] = wire(ledger)
        gateway["sourceLedgers"][track] = seal = identity(updates[ledger_name])
        updates["DELIVERY.json"] = wire(gateway)
        # Only the readback overlay and its ledger identity change. Actor identities and observations stay original.
        expected = base_index["roles"]["04"]["expect"]["checkpoint"]
        expected["historical"]["source"] = seal

        def readback(label, edits, diagnostic=None):
            stage = work / (label + "-staging")
            stage.mkdir()
            pins = {name: key for name, key in base_index["files"].items()
                    if name != "SHA256SUMS"}
            for name, data in (updates | edits).items():
                if data is None:
                    del pins[name]
                    continue
                target = stage / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                pins[name] = identity(data)["sha256"]
            (stage / "SHA256SUMS").write_text("".join(f"{sha}  {name}\n" for name, sha in sorted(pins.items())))
            rules = dict(required=sorted(pins.keys() | {"SHA256SUMS"}), scope="Historical reader control only",
                         context=gateway["context"], expect={"checkpoint": expected})
            plan = work / (label + ".json")
            plan.write_bytes(wire(dict(roles={"04": rules}, base=dict(indexSha256=pin))))
            bundle = work / "relocated" / label
            bundle.parent.mkdir(exist_ok=True)
            run(capsule, "pack-objects", stage, plan, bundle, "--base", base)
            selection = identity((bundle / "index.json").read_bytes())["sha256"]
            result = run(bundle / "capsule.py", "read", bundle / "index.json", selection, "04", "--base", base,
                         error=diagnostic)
            return label, dict(index=selection, exit=result.returncode, stderr=result.stderr.decode())

        cases.append(("original-observations", {}, None))
        main_contract = "source/main/" + CONTRACT
        nu8_contract = (original / "source/nu8" / CONTRACT).read_bytes()
        cases.append(("substituted-main-contract", {main_contract: nu8_contract},
                      "main: different source identity: " + CONTRACT))
        cases.append(("omitted-main-contract", {main_contract: None}, "main: different selected source membership"))
        main_ledger_file = "assurance/main/source.json"
        main_ledger = load(original / main_ledger_file)
        main_ledger[CONTRACT] = identity(nu8_contract)
        ledger_bytes = wire(main_ledger)
        redeclared = gateway | {"sourceLedgers": gateway["sourceLedgers"] | {"main": identity(ledger_bytes)}}
        cases.append(("substituted-contract-and-ledger", {main_contract: nu8_contract, main_ledger_file: ledger_bytes,
                      "DELIVERY.json": wire(redeclared)}, "main: different selected contract"))

        def stream_edits(folder, replacements):
            occurrence = f"{packet}/{folder}"
            launch_path = f"{occurrence}/launch.json"
            launch = load(original / launch_path)
            edits = {}
            for name, raw in replacements.items():
                edits[f"{occurrence}/{name}"] = raw
                launch["streams"][name] = identity(raw)
            edits[launch_path] = wire(launch)
            if folder == "linux/modern":
                downstream = f"{packet}/modern/launch.json"
                history = load(original / downstream)
                history["dependencies"]["linux"] = identity(edits[launch_path])
                edits[downstream] = wire(history)
            return edits

        launch_file = f"{packet}/modern/launch.json"
        launch = load(original / launch_file)
        launch["argv"][6] = launch["argv"][1]
        cases.append(("wrong-launched-note-tree", {launch_file: wire(launch)}, "modern: wrong historical note provider route"))

        linux = original / packet / "linux/modern"
        h106 = next(row for row in expected["historical"]["observation"]["history"]["modern"]["observed"]
                    if row["id"] == "h106")
        sent, got = [(linux / name).read_bytes().splitlines(keepends=True) for name in ("stdin.jsonl", "stdout.jsonl")]
        h106_project, = (i for i, line in enumerate(sent) if (raw := json.loads(line).get("rawBlock")) and
                         hashlib.sha256(bytes.fromhex(raw)).hexdigest() == h106["source"]["rawSha256"])
        projection = json.loads(got[h106_project])
        block = projection["block"]
        changed = wire(projection | {"block": block | {"hash": block["parentHash"]}})
        cases.append(("h106-contradictory-linux-projection", stream_edits("linux/modern", {
            "stdout.jsonl": b"".join([*got[:h106_project], changed, *got[h106_project + 1:]])}),
            "modern: h106: Linux projected block identity differs from original"))
        h431_project, = (i for i, line in enumerate(got) if
                         json.loads(line).get("code", "").startswith("rawBlock parse failed: Unknown transaction format"))
        for stream in (sent, got):
            stream[h431_project:h431_project + 2] = stream[h106_project:h106_project + 2]
        cases.append(("equal-count-linux-replacement", stream_edits("linux/modern", {
            "stdin.jsonl": b"".join(sent), "stdout.jsonl": b"".join(got)}),
            "modern: Linux comparison inventory: h431 project source"))

        lines = (original / packet / "modern/stdout.jsonl").read_bytes().splitlines(keepends=True)
        ordinal, = (i for i, raw in enumerate(lines) if json.loads(raw).get("request", {}).get("id") == "h106")
        original_line = lines[ordinal]
        row = json.loads(original_line)
        lines[ordinal] = wire(row | {"block": row["block"] | {"hash": row["before"]["tip"]}})
        cases.append(("h106-contradictory-block", stream_edits("modern", {"stdout.jsonl": b"".join(lines)}),
                      "h106: projected block identity differs from original"))
        lines[ordinal] = wire(row | {"sproutCompletion": row["sproutCompletion"] | {"trace": []}})
        cases.append(("h106-omitted-trace", stream_edits("modern", {"stdout.jsonl": b"".join(lines)}),
                      "h106: installed Sprout trace differs from associated kind-8 response"))
        lines[ordinal] = original_line

        ordinal, = (i for i, raw in enumerate(lines) if json.loads(raw).get("request", {}).get("id") == "h107")
        row = json.loads(lines[ordinal])
        lines[ordinal] = wire(row | {"sproutCompletion": row["sproutCompletion"] | {"leafCount": 0}})
        cases.append(("h107-contradictory-installed-count", stream_edits("modern", {"stdout.jsonl": b"".join(lines)}),
                      "h107: installed Sprout current tree differs from original append"))
        jobs = [job | {"blockHash": row["before"]["tip"]} if job["kind"] == 4 else job
                for job in row["preparedJobs"]]
        lines[ordinal] = wire(row | {"preparedJobs": jobs})
        cases.append(("h107-displaced-append", stream_edits("modern", {"stdout.jsonl": b"".join(lines)}),
                      "h107: displaced Sprout append or trace job"))
        with ThreadPoolExecutor(max_workers=3) as executor:
            evidence = dict(executor.map(lambda case: readback(*case), cases))
        return dict(base=pin, readers=readers, controls=evidence)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path, help="original early historical capsule index.json")
    parser.add_argument("pin", help="independently selected SHA-256 of the early index")
    args = parser.parse_args()
    print(json.dumps(controls(args.base.resolve(), args.pin), indent=2, sort_keys=True))
