#!/usr/bin/env python3
"""Relocatable review bundle builder and standalone offline semantic reader."""
from __future__ import annotations

import argparse
import json
from pathlib import Path, PurePosixPath
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
from joinsplit_controls import controls
from joinsplit_qualification import digest, equal, identity, legacy, load, mixed, mutation, primitive, require, select, wire
from joinsplit_reference import GROTH16_SHA256, PHGR_SHA256

EVIDENCE_PACKETS = ("phgr-primitives", "funded-primitives", "mixed-primitives",
                    "mixed-component", "legacy-installed", "mutation", "provenance")
READER_MODULES = ("joinsplit_reference.py", "joinsplit_fixture.py", "joinsplit_fixture.rs", "joinsplit_qualification.py",
                  "joinsplit_controls.py", "joinsplit_read.py", "sprout_cases.py",
                  "sprout_tree_reference.py", "v3_signature_digest_cases.py", "v4_signature_digest_cases.py",
                  "v3_cases.py", "v4_cases.py", "utxo_provenance_reference.py",
                  "mixed_block_reference.py", "zip229_reference.py", "zip244_reference.py",
                  "observations.py", "source_identity.py", "upgrade_identities.py",
                  "branch_sessions.py", "historical_reports.py", "report_transport.py", "review_transport.py")

MAX_ARCHIVE_BYTES = 200_000_000
ARM64 = "Mach-O 64-bit executable arm64"
# Original campaign build records and independent identities of the shared
# native providers. An inventory reseal cannot change which actor ran a lane.
BUILD_RECORDS = {
    "provenance/legacy-build.json": "f650b9f3e2bdaa6a17b862fc3052643d40982ab7843e76aeae7045739a40043e",
    "provenance/main-actors.json": "ece1527d4043904910d1d721189c179e8ad4815ebaa73fbad27fa2ef341adc12",
    "provenance/prover-build.json": "f9222319ff382f1d25491ad586b673fe3ed962f069177ab768184a73ecb181ce",
    "mutation/build.json": "5f3c897acc264920b4a2fd12973c6713c2dec41a53dcc77f9b04932eeaa3fd91",
}
MODERN = dict(bytes=78768320, sha256="1e91f709581afded6197ac6e8bf8f43a3290f9e697c6910480da08422f0d2088", type=ARM64)
BRANCH_PROVIDERS = dict(
    note_worker=MODERN,
    sha=dict(bytes=622256, sha256="d99c805afda044758e3eaf5ccc985c2488145f516a22a91dc1776b16833994ea", type=ARM64),
    blake=dict(bytes=642976, sha256="6f12f96cdcb2010d27f041f8ce4f8ef789332e7def2ba29f80651137ac8e8bdf", type=ARM64),
)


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


def _pack(stage: Path, archive: Path) -> dict:
    archive.parent.mkdir(parents=True, exist_ok=True)
    total = 0
    # Host tar can synthesize AppleDouble companions outside the sealed inventory.
    with tarfile.open(archive, "x:xz", format=tarfile.USTAR_FORMAT, preset=2) as output:
        for item in sorted(stage.rglob("*")):
            if item.is_file():
                header = tarfile.TarInfo(item.relative_to(stage).as_posix())
                header.size = item.stat().st_size
                total += header.size
                require(total <= MAX_ARCHIVE_BYTES, "uncompressed capsule exceeds 200MB limit")
                with item.open("rb") as stream:
                    output.addfile(header, stream)
    info = identity(archive)
    require(info["bytes"] <= MAX_ARCHIVE_BYTES, "compressed capsule exceeds 200MB limit")
    return {"archive": str(archive), **info}


def _unpack(archive: Path, stage: Path) -> None:
    require(archive.stat().st_size <= MAX_ARCHIVE_BYTES, "compressed capsule exceeds 200MB limit")
    total = 0
    with tarfile.open(archive, "r|xz") as capsule:
        for member in capsule:
            rel = PurePosixPath(member.name)
            require(member.type in (tarfile.REGTYPE, tarfile.AREGTYPE) and member.size >= 0
                    and rel.parts and not rel.is_absolute() and ".." not in rel.parts
                    and member.name == rel.as_posix() and "\\" not in member.name,
                    f"unsafe capsule member: {member.name}")
            total += member.size
            require(total <= MAX_ARCHIVE_BYTES, "uncompressed capsule exceeds 200MB limit")
            path = stage.joinpath(*rel.parts)
            path.parent.mkdir(parents=True, exist_ok=True)
            with capsule.extractfile(member) as source, path.open("xb") as target:
                shutil.copyfileobj(source, target)


def bundle(evidence: Path, tools: Path, archive: Path, *, origin_rev: str, origin_source: str) -> dict:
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
        return _pack(stage, archive)


def reissue(original: Path, tools: Path, archive: Path, *, reader_rev: str) -> dict:
    """Replace only the maintained reader sources, not campaign data or its origin."""
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        _unpack(original, stage)
        path = stage / "manifest.json"
        manifest = load(path)
        for name in ("joinsplit_read.py", "joinsplit_qualification.py"):
            target = stage / "tools" / name
            shutil.copyfile(tools / name, target)
            manifest["tools"][name] = identity(target)
        manifest["readback"] = {"readerRevision": reader_rev, "originalCapsule": identity(original)}
        path.write_bytes(json.dumps(manifest, sort_keys=True, indent=2).encode() + b"\n")
        return _pack(stage, archive)


def _campaign_builds(ev: Path) -> dict:
    builds = {}
    for rel, pin in BUILD_RECORDS.items():
        path = ev / rel
        equal(identity(path)["sha256"], pin, f"foreign campaign build record: {rel}")
        builds[rel] = load(path)
    return builds


def _check_campaign_launches(ev: Path, builds: dict) -> None:
    def check(rel, actor, args):
        launch = load(ev / rel)
        equal(launch["executable"], actor, f"wrong campaign executable: {rel}")
        equal([PurePosixPath(arg).name for arg in launch["argv"]], args, f"wrong campaign command: {rel}")
        return launch

    legacy = {**builds["provenance/legacy-build.json"]["program"], "type": ARM64}
    actors = builds["provenance/main-actors.json"]["programs"]
    retained_args = ["pedersen_branch", "sha256-batch", "blake2b256-batch", "historical-canopy-reference",
                     "initialize.jsonl", "native", "--local-sprout", "--local-equihash", "0000000000.raw"]
    for lane in ("phgr-primitives/calls", "legacy-installed/legacy-native"):
        check(lane + "/launch.json", legacy,
              ["historical-era-legacy", "primitives", "--profile", "profile.json", "--params", "parameters"])
    for lane in ("funded-primitives", "mixed-primitives"):
        check(f"{lane}/calls/launch.json", MODERN,
              ["historical-canopy-reference", "--primitives", "--profile", "profile.json", "--prefix-index", "prefix.index.jsonl"])
    for program, path, args in (
        ("historical_worker", "historical-worker/launch.json", ["historical_worker"]),
        ("pedersen_branch", "retained.launch.json", retained_args),
    ):
        actor = actors[program]
        launch = check(f"legacy-installed/{path}", {**select(actor, ("bytes", "sha256")), "type": actor["architecture"]}, args)
        if program == "pedersen_branch":
            equal(launch["providers"], BRANCH_PROVIDERS, "wrong retained campaign providers")
    mutant = check("mutation/mutant.launch.json", builds["mutation/build.json"]["executable"], retained_args)
    equal(mutant["providers"], BRANCH_PROVIDERS, "wrong mutant campaign providers")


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
    builds = _campaign_builds(ev)
    _check_campaign_launches(ev, builds)
    equal(identity(ev / "provenance/sprout-verifying.key"), {"bytes": 1449, "sha256": PHGR_SHA256},
          "wrong campaign PHGR verification key")
    phgr = primitive(ev / "phgr-primitives", "phgr")
    funded = primitive(ev / "funded-primitives", "funded")
    mixed_res = mixed(ev / "mixed-primitives")
    legacy_res = legacy(ev / "legacy-installed", legacy_fixture=True)
    mutant_res = mutation(ev / "mutation", ev / "legacy-installed", legacy_fixture=True)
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
    provenance = builds["provenance/prover-build.json"]
    equal(provenance["program"], comp["prover"], "proof fixture producer did not use measured executable")
    equal(provenance["source"], identity(Path(__file__).with_name("joinsplit_fixture.rs")), "foreign proof fixture source")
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
    rev = sub.add_parser("reissue")
    rev.add_argument("original", type=Path)
    rev.add_argument("archive", type=Path)
    rev.add_argument("--tools", type=Path, default=Path(__file__).resolve().parent)
    rev.add_argument("--reader-rev", required=True)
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
    elif args.command == "reissue":
        print(json.dumps(reissue(args.original.resolve(), args.tools.resolve(), args.archive.resolve(),
                                 reader_rev=args.reader_rev), sort_keys=True))
    elif args.command == "clean-check":
        print(json.dumps(clean_check(args.archive), sort_keys=True))
    elif args.command == "challenge":
        print(json.dumps(challenge(args.archive), sort_keys=True))
    else:
        print(json.dumps(read(args.root, skip_manifest=args.raw_evidence), sort_keys=True))


def _relocated_read(stage: Path) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, "-B", str(stage / "tools/joinsplit_read.py"), "read", str(stage)],
                          cwd=stage, env={"PATH": "/usr/bin:/bin", "LC_ALL": "C", "TZ": "UTC"},
                          capture_output=True, text=True, timeout=300)


def clean_check(archive: Path) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        _unpack(archive, stage)
        result = _relocated_read(stage)
        require(result.returncode == 0, f"clean relocated reader failed:\n{result.stderr}")
        return json.loads(result.stdout)


def challenge(archive: Path) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        _unpack(archive, stage)
        manifest_path = stage / "manifest.json"
        base_manifest = manifest_path.read_bytes()
        ev = stage / "evidence"
        mixed_calls = ev / "mixed-primitives/calls"
        report = {}

        def expect(name: str, message: str):
            result = _relocated_read(stage)
            last_line = result.stderr.rstrip().splitlines()[-1:]  # no stderr if the reader wrongly accepted
            equal((result.returncode, result.stdout, last_line),
                  (1, "", ["ValueError: " + message]), f"{name}: reader did not reject for the semantic reason")
            report[name] = message

        def reseal(name, message, edits):
            originals = {path: path.read_bytes() for path in edits}
            manifest = json.loads(base_manifest)
            members = {entry["path"]: entry for entry in manifest["artifacts"]["present"]}
            try:
                for path, content in edits.items():
                    path.write_bytes(content)
                    members[path.relative_to(ev).as_posix()].update(identity(path))
                manifest_path.write_bytes(wire(manifest))
                expect(name, message)
            finally:
                for path, content in originals.items():
                    path.write_bytes(content)
                manifest_path.write_bytes(base_manifest)

        def stream(name, message, rel, row_number, mutate):
            responses = ev / rel
            rows = responses.read_bytes().splitlines(keepends=True)
            row = json.loads(rows[row_number])
            mutate(row)
            rows[row_number] = wire(row)
            raw = b"".join(rows)
            # The launch seal and outer inventory must both agree with the new bytes.
            if responses.name == "stdout.jsonl":
                launch = responses.with_name("launch.json")
                log = load(launch)
                entry = log["streams"]
                field = "stdout.jsonl"
            else:
                launch = responses.with_suffix("").with_suffix(".launch.json")
                entry = log = load(launch)
                field = "stdout"
            entry[field] = {"bytes": len(raw), "sha256": digest(raw)}
            reseal(name, message, {responses: raw, launch: wire(log)})

        mixed_stream = "mixed-primitives/calls/stdout.jsonl"

        def foreign_proof(row):
            row["receipts"][3]["sproutProof"] = row["receipts"][1]["sproutProof"]

        def failed_proof(row):
            row["receipts"][-1]["sproutProof"] = row["receipts"][1]["sproutProof"]

        def authorization_count(row):
            row["receipts"][0]["proofs"] = 1

        def continued_after_failure(row):
            with (ev / mixed_stream).open("rb") as native:
                for _ in range(2):
                    native.readline()
                positive = json.loads(native.readline())
            row["receipts"].append(positive["receipts"][1])

        stream("rehashedEqualCountForeignProof", "proof call 1:2 differs from original", mixed_stream, 2, foreign_proof)
        stream("rehashedFailedProofObservation", "failed native call reported a success-only observation", mixed_stream, 6, failed_proof)
        stream("rehashedAuthorizationProofCount", "transaction authorization performed proof work", mixed_stream, 2, authorization_count)
        stream("rehashedWorkAfterFailure", "missing, surplus or resumed native work after failure", mixed_stream, 4, continued_after_failure)

        launch = mixed_calls / "launch.json"
        record = load(launch)
        record["executable"] = load(ev / "phgr-primitives/calls/launch.json")["executable"]
        reseal("rehashedSwappedExecutable", "wrong campaign executable: mixed-primitives/calls/launch.json",
               {launch: wire(record)})

        def stale_height(row):
            row["height"] -= 1

        def changed_retained_state(row):
            row["state"]["nsmRaw"] += 1

        stream("rehashedRetainedHeight", "retained ok reply differs at generation 105",
               "legacy-installed/retained.stdout.jsonl", -1, stale_height)
        stream("rehashedFailedReplacementPublishedState", "retained state changed after real PHGR failure",
               "legacy-installed/retained.stdout.jsonl", -2, changed_retained_state)

        absent = stage / "evidence/phgr-primitives/H102.raw"
        material = absent.read_bytes()
        absent.unlink()
        expect("missingRequiredOriginal", "missing, repeated, or foreign packet member")
        absent.write_bytes(material)

        manifest = json.loads(base_manifest)
        del manifest["tools"]["sprout_tree_reference.py"]
        manifest_path.write_bytes(wire(manifest))
        expect("missingHelperFromResealedInventory", "missing or surplus reader helpers")
        return report


if __name__ == "__main__":
    main()
