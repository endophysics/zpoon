#!/usr/bin/env python3
"""Relocatable review bundle builder and standalone offline semantic reader."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
from joinsplit_controls import controls
from joinsplit_qualification import equal, identity, legacy, lines, load, mixed, mutation, primitive, require, wire
from joinsplit_reference import GROTH16_SHA256, PHGR_SHA256

EVIDENCE_PACKETS = ("phgr-primitives", "funded-primitives", "mixed-primitives",
                    "mixed-component", "legacy-installed", "mutation", "provenance")
READER_MODULES = ("joinsplit_reference.py", "joinsplit_fixture.py", "joinsplit_fixture.rs", "joinsplit_qualification.py",
                  "joinsplit_controls.py", "joinsplit_read.py", "sprout_cases.py",
                  "sprout_tree_reference.py", "v3_signature_digest_cases.py", "v4_signature_digest_cases.py",
                  "v3_cases.py", "v4_cases.py", "utxo_provenance_reference.py",
                  "mixed_block_reference.py", "zip229_reference.py", "zip244_reference.py",
                  "observations.py", "source_identity.py", "upgrade_identities.py")


def excluded_executable(path: Path) -> bool:
    # Inspect any name, regardless of permission bits; .bin also contains
    # raw wire data. Mach-O (including fat) and ELF executable/dylib headers
    # are not bundle-local prerequisites of this readback-only capsule.
    with path.open("rb") as stream:
        return stream.read(4) in (b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xca\xfe\xba\xbe",
                                  b"\xca\xfe\xba\xbf", b"\x7fELF")


def _record_excluded(path: Path, rel: str) -> dict:
    return {"path": rel, "status": "excluded-arm64-executable",
            "architecture": subprocess.check_output(["file", "-b", str(path)], text=True).strip(),
            **identity(path)}


def bundle(evidence: Path, tools: Path, archive: Path, *, origin_rev: str, origin_source: str) -> dict:
    archive.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as stage_dir:
        stage = Path(stage_dir)
        reader_dir = stage / "tools"
        reader_dir.mkdir()
        copied_tools = {}
        for name in READER_MODULES:
            src = tools / name
            shutil.copyfile(src, reader_dir / name)
            copied_tools[name] = identity(reader_dir / name)
        packets_dir = stage / "evidence"
        packets_dir.mkdir()
        inventory = {"present": [], "excluded": [], "retainedElsewhere": {
            "sproutProvingParams": {"bytes": 725523612,
                                    "sha256": "b685d700c60328498fbde589c8c7c484c722b788b265b72af448a5bf0ee55b50"},
            "phgrProvingKey": {"bytes": 910173851,
                               "sha256": "8bc20a7f013b2b58970cddd2e7ea028975c88ae7ceb9259a5344a16bc2c0eef7"},
            "phgrVerifyingKey": {"bytes": 1449, "sha256": PHGR_SHA256},
            "groth16VerifyingKeySha256": GROTH16_SHA256,
        }}
        for name in EVIDENCE_PACKETS:
            src_packet = evidence / name
            require(src_packet.is_dir(), f"missing evidence packet: {name}")
            dst_packet = packets_dir / name
            for item in sorted(src_packet.rglob("*")):
                if item.is_dir():
                    continue
                rel = str(Path(name) / item.relative_to(src_packet))
                if excluded_executable(item):
                    inventory["excluded"].append(_record_excluded(item, rel))
                    continue
                target = dst_packet / item.relative_to(src_packet)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(item, target)
                inventory["present"].append({"path": rel, **identity(target)})
        manifest = {
            "schemaVersion": 1,
            "scope": "03-cases independent Sprout/JoinSplit evidence capsule (arm64 executables excluded; hashes retained)",
            "origin": {"checkout": "03-cases", "revision": origin_rev, "source": origin_source},
            "tools": copied_tools,
            "artifacts": inventory,
        }
        (stage / "manifest.json").write_bytes(json.dumps(manifest, sort_keys=True, indent=2).encode() + b"\n")
        # Host tar can synthesize AppleDouble companions outside the sealed inventory.
        with tarfile.open(archive, "x:xz", format=tarfile.USTAR_FORMAT, preset=2) as output:
            for item in sorted(stage.rglob("*")):
                if item.is_file():
                    header = tarfile.TarInfo(item.relative_to(stage).as_posix())
                    header.size = item.stat().st_size
                    with item.open("rb") as stream:
                        output.addfile(header, stream)
    info = identity(archive)
    require(info["bytes"] <= 200_000_000, f"compressed capsule exceeds 200MB limit: {info['bytes']}")
    return {"archive": str(archive), **info}


def read(root: Path, *, skip_manifest: bool = False) -> dict:
    root = root.resolve()
    manifest = load(root / "manifest.json") if not skip_manifest else None
    ev = root / "evidence" if manifest is not None else root
    if manifest is not None:
        tools = root / "tools"
        equal(sorted(manifest["tools"]), sorted(READER_MODULES), "missing or surplus reader helpers")
        for name, expected in manifest["tools"].items():
            equal(identity(tools / name), expected, f"relocated tool mismatch: {name}")
        listed = [entry["path"] for entry in manifest["artifacts"]["present"]]
        actual = sorted(str(path.relative_to(ev)) for path in ev.rglob("*") if path.is_file())
        equal(sorted(listed), actual, "missing, repeated, or foreign packet member")
        for entry in manifest["artifacts"]["present"]:
            path = ev / entry["path"]
            require(path.is_file(), f"missing present artifact: {entry['path']}")
            equal(identity(path), {"bytes": entry["bytes"], "sha256": entry["sha256"]},
                  f"tampered artifact: {entry['path']}")
        for entry in manifest["artifacts"]["excluded"]:
            require(not (ev / entry["path"]).exists(), f"excluded binary leaked into archive: {entry['path']}")
    # Ensure no arm64 binary was ever placed anywhere in the evidence tree during readback.
    for item in ev.rglob("*"):
        if item.is_file() and excluded_executable(item):
            raise ValueError(f"relocated bundle unexpectedly contains executable: {item}")
    phgr = primitive(ev / "phgr-primitives", "phgr")
    funded = primitive(ev / "funded-primitives", "funded")
    mixed_res = mixed(ev / "mixed-primitives")
    legacy_res = legacy(ev / "legacy-installed")
    mutant_res = mutation(ev / "mutation", ev / "legacy-installed")
    ctrl_res = controls(ev)
    # Cross-check negative semantic observation controls (no native execution).
    component = ev / "mixed-component"
    comp = load(component / "component.json")
    equal(comp, load(ev / "mixed-primitives/component.json"), "fixture and executed mixed component differ")
    equal((component / "prover.stdout").read_bytes().hex(),
          "".join(s["observation"]["proof"] for s in comp["statements"]), "pinned prover output does not match proved component")
    equal([line.strip() for line in (component / "prover.stderr").read_text().splitlines()],
          [f"JoinSplit {i}: pinned prover and proof verification completed" for i in range(3)], "missing prover/verifier observations")
    require(len(comp["statements"]) == 3 and comp["exit"] == 0 and comp["architecture"] == "arm64"
            and comp["publicKey"] == (component / "joinsplit-pubkey.bin").read_bytes().hex(), "component mismatch")
    provenance = load(ev / "provenance/prover-build.json")
    equal(provenance["program"], comp["prover"], "proof fixture producer did not use measured executable")
    equal(provenance["source"], identity(Path(__file__).with_name("joinsplit_fixture.rs")), "foreign proof fixture source")
    build = load(ev / "provenance/legacy-build.json")
    equal({k: build["program"][k] for k in ("bytes", "sha256")},
          {k: load(ev / "legacy-installed/legacy-native/launch.json")["executable"][k] for k in ("bytes", "sha256")},
          "legacy install did not use recorded worker build")
    actors = load(ev / "provenance/main-actors.json")["programs"]
    for program, path in (("historical_worker", "historical-worker/launch.json"), ("pedersen_branch", "retained.launch.json")):
        equal({k: actors[program][k] for k in ("bytes", "sha256")},
              {k: load(ev / "legacy-installed" / path)["executable"][k] for k in ("bytes", "sha256")},
              "wrong integrated actor build")
    return {
        "scope": "clean offline readback only (0 native executions during read)",
        "nativeExecutionsDuringRead": 0,
        "phgrPrimitives": phgr,
        "fundedPrimitives": funded,
        "mixedPrimitives": mixed_res,
        "legacyInstalled": legacy_res,
        "mutation": mutant_res,
        "controls": {"witnesses": sorted(ctrl_res["witnesses"]),
                     "observations": ctrl_res["consumedObservationComparisons"],
                     "amounts": ctrl_res["amounts"],
                     "transactionLocal": ctrl_res["transactionLocal"]},
    }


def main() -> None:
    def _timeout(*_):
        raise TimeoutError("portable readback timed out")

    signal.signal(signal.SIGALRM, _timeout)
    signal.alarm(300)
    try:
        _run()
    finally:
        signal.alarm(0)


def _run() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    pack = sub.add_parser("bundle")
    pack.add_argument("evidence", type=Path)
    pack.add_argument("archive", type=Path)
    pack.add_argument("--tools", type=Path, default=Path(__file__).resolve().parent)
    pack.add_argument("--origin-rev", required=True)
    pack.add_argument("--origin-source", required=True)
    check = sub.add_parser("read")
    check.add_argument("root", type=Path)
    check.add_argument("--raw-evidence", action="store_true")
    clean = sub.add_parser("clean-check")
    clean.add_argument("archive", type=Path)
    negative = sub.add_parser("challenge")
    negative.add_argument("archive", type=Path)
    args = parser.parse_args()
    if args.command == "bundle":
        print(json.dumps(bundle(args.evidence.resolve(), args.tools.resolve(), args.archive.resolve(),
                                origin_rev=args.origin_rev, origin_source=args.origin_source), sort_keys=True))
    elif args.command == "clean-check":
        print(json.dumps(clean_check(args.archive), sort_keys=True))
    elif args.command == "challenge":
        print(json.dumps(challenge(args.archive), sort_keys=True))
    else:
        print(json.dumps(read(args.root, skip_manifest=args.raw_evidence), sort_keys=True))


def clean_check(archive: Path) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        subprocess.run(["tar", "-xJf", str(archive.resolve()), "-C", str(stage)], check=True)
        out = subprocess.check_output([sys.executable, str(stage / "tools/joinsplit_read.py"), "read", str(stage)],
                                      cwd=str(stage), env={"PATH": "/usr/bin:/bin", "LC_ALL": "C", "TZ": "UTC",
                                                           "PYTHONDONTWRITEBYTECODE": "1"}, text=True, timeout=300)
        return json.loads(out)


def challenge(archive: Path) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        subprocess.run(["tar", "-xJf", str(archive.resolve()), "-C", str(stage)], check=True)
        manifest_path = stage / "manifest.json"
        base_manifest = manifest_path.read_bytes()
        manifest = load(manifest_path)
        target = stage / "evidence/mixed-primitives"
        responses, launch = (target / "calls" / name for name in ("stdout.jsonl", "launch.json"))
        baseline_responses, baseline_launch = responses.read_bytes(), launch.read_bytes()
        report = {}

        def expect(name: str, message: str):
            try:
                read(stage)
            except ValueError as exc:
                equal(str(exc), message, "reader challenge reached another failure")
                report[name] = message
            else:
                raise ValueError(f"{name}: reader accepted contradictory evidence")

        def seal_change(path: Path):
            key = str(path.relative_to(stage / "evidence"))
            [entry] = [row for row in manifest["artifacts"]["present"] if row["path"] == key]
            entry.update(identity(path))

        # Refresh both stream and outer manifest digests, so the contradiction
        # can only be caught by the independent original-byte comparison.
        observed = lines(baseline_responses)
        observed[2]["receipts"][3]["sproutProof"] = observed[2]["receipts"][1]["sproutProof"]
        responses.write_bytes(b"".join(map(wire, observed)))
        log = load(launch)
        log["streams"]["stdout.jsonl"] = identity(responses)
        launch.write_bytes(wire(log))
        for path in (responses, launch):
            seal_change(path)
        manifest_path.write_bytes(wire(manifest))
        expect("rehashedEqualCountForeignProof", "proof call 1:2 differs from original")
        responses.write_bytes(baseline_responses)
        launch.write_bytes(baseline_launch)
        manifest_path.write_bytes(base_manifest)

        absent = stage / "evidence/phgr-primitives/H102.raw"
        material = absent.read_bytes()
        absent.unlink()
        expect("missingRequiredOriginal", "missing, repeated, or foreign packet member")
        absent.write_bytes(material)

        del manifest["tools"]["sprout_tree_reference.py"]
        manifest_path.write_bytes(wire(manifest))
        expect("missingHelperFromResealedInventory", "missing or surplus reader helpers")
        return report


if __name__ == "__main__":
    main()
