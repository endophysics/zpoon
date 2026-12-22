#!/usr/bin/env python3
"""Build and independently inspect a narrowly selected NU8 review distribution.

The selection is a JSON object with source_files and evidence_files arrays of
relative file names, excluded array entries {path, reason, metadata} (paths
relative to evidence root), external and unavailable arrays of objects, and
test_secrets array of evidence paths. All selected files are explicit; directory
selection, links, native binaries and private-key material are rejected.
"""
import argparse
from functools import cache
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile

LIMIT = 200_000_000
MAX_EXPANDED = 2_000_000_000
REPO = Path(__file__).resolve().parent.parent
REQUIRED = {"tools/nu8_acceptance_capsule.py", "tools/nu8_acceptance_campaign.py", "tools/nu8_acceptance_identity.py"}
EVIDENCE_DIRS = {"Prefix-complete", "LivePrefix", "LiveFixtures", "MixedFixtures", "ShieldedFixtures",
                 "Campaign", "Proofs", "Audits"}
BAD_PARTS = {".git", "target", "__pycache__", ".lake", "node_modules"}
PRIVATE = re.compile(rb"-----BEGIN (?:[A-Z ]*PRIVATE KEY|OPENSSH PRIVATE KEY)-----|\b(?:AKIA[0-9A-Z]{16})\b")
SENSITIVE_NAMES = re.compile(r"(?i)(?:^|[._-])(wallet|credential|password|private[_-]?key|mnemonic|seedphrase|secret)(?:$|[._-])")


def fail(message):
    raise ValueError(message)


def rel(value):
    if not isinstance(value, str) or not value or "\\" in value or "\x00" in value:
        fail("invalid relative path")
    p = PurePosixPath(value)
    if p.is_absolute() or str(p) != value or any(x in (".", "..") for x in p.parts):
        fail("non-canonical or escaping path: " + value)
    if any(x in BAD_PARTS or x.startswith("._") for x in p.parts):
        fail("excluded path: " + value)
    return value


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def regular(root, name):
    name = rel(name)
    root = root.resolve(strict=True)
    p = root
    for part in PurePosixPath(name).parts:
        p = p / part
        mode = p.lstat().st_mode
        if stat.S_ISLNK(mode):
            fail("link not allowed: " + name)
    if not stat.S_ISREG(p.stat().st_mode) or not p.resolve().is_relative_to(root):
        fail("not a contained regular file: " + name)
    return p


@cache
def additional_blocks():
    fixtures = REPO / "fixtures/nu8-acceptance"
    pins = {}
    for manifest in ("alt-spends", "live-suffix", "negatives"):
        data = json.loads((fixtures / (manifest + ".json")).read_bytes())
        for case, row in data.get("cases", data).items():
            pins[case] = row["sha256"]
    return pins


def content_check(name, data, test_secrets, *, binary_inputs=None):
    # Native artifacts are all excluded, including universal/fat Mach-O and archives.
    magics = (b"\x7fELF", b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
              b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe",
              b"\xbe\xba\xfe\xca", b"\xca\xfe\xba\xbf", b"\xbf\xba\xfe\xca",
              b"!<arch>\n", b"MZ", b"\x00asm")
    # Original block buffers are the only binary *data* in this capsule.
    # Require exact source identities, not an exemption based on extension.
    blocks = {
        "h600": "9f19a2f41112f040a6ae4420fffb78b8c5b5af8e45f0394837581074bfd15735",
        "h601": "f6f2124ecd4e811599414650685cef2cdce518b0bf8ad5f24034bfba4eba19cc",
        "h602": "3e8d4f9c5aeed5f01a10b10e3931517aa30db9f12139cbc619f05edd98de69bb",
        "h603": "79bc43f3cffdf8f39abe7361bab7c51c5665cd79511cbaefb2c679bbac647098",
        "h600-competing": "5a11d2dd2e6510fed2a6063f81a585b5198d5d797f297cd63d26ff0cd8777feb",
        "funded-h600": "e371a2eec10dba64317c5b369a35b13dc63f1a4ad3e628336947c7afdbea85b0",
    }
    block = PurePosixPath(name).stem
    raw = name == f"MixedFixtures/{block}.raw" and (blocks.get(block) or additional_blocks().get(block)) == digest(data)
    # Other review consumers may supply a verified upstream tree or a
    # separately checked original-block inventory. Never permit native magic.
    if binary_inputs is not None and name in binary_inputs:
        raw = binary_inputs[name] == digest(data)
    if data.startswith(magics) or (b"\0" in data and not raw):
        fail("binary content forbidden: " + name)
    if (PRIVATE.search(data) or SENSITIVE_NAMES.search(PurePosixPath(name).name)) and name not in test_secrets:
        fail("sensitive-looking content/path requires explicit test-only designation: " + name)
    # Test fixtures are permitted only on explicit nonproduction declaration, not arbitrary PEM keys.
    if PRIVATE.search(data):
        fail("private key/credential material forbidden even in test fixtures: " + name)


def unique_list(obj, key):
    value = obj.get(key)
    if not isinstance(value, list) or not all(isinstance(x, str) for x in value):
        fail(key + " must be an array of paths")
    result = [rel(x) for x in value]
    if len(set(result)) != len(result):
        fail("duplicate path in " + key)
    return result


def metadata_lists(selection):
    for key in ("external", "unavailable"):
        if not isinstance(selection.get(key), list) or any(not isinstance(x, dict) or not x.get("reason") for x in selection[key]):
            fail(key + " must be an array of objects with reasons")
    for x in selection["external"]:
        if not all(x.get(k) is not None for k in ("location", "sha256", "bytes")) or not re.fullmatch(r"[0-9a-f]{64}", str(x["sha256"])) or not isinstance(x["bytes"], int) or x["bytes"] < 0:
            fail("external entries require location, byte count and SHA-256")
    if not isinstance(selection.get("excluded"), list):
        fail("excluded must be an array")


def json_bytes(obj):
    return (json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode()


def tar_add(tar, name, data):
    info = tarfile.TarInfo(name)
    info.size = len(data)
    info.mode = 0o644
    info.mtime = 0
    info.uid = info.gid = 0
    info.uname = info.gname = ""
    tar.addfile(info, io.BytesIO(data))


def build(args):
    selection = json.loads(Path(args.selection).read_text())
    source = unique_list(selection, "source_files")
    evidence = unique_list(selection, "evidence_files")
    secrets = unique_list(selection, "test_secrets")
    if selection.get("sensitivity_review") != "reviewed; no real private keys, credentials, wallet material or sensitive proof-of-exploitation material":
        fail("selection requires explicit sensitivity_review attestation")
    omission = rel(selection.get("omission_control"))
    if omission not in evidence or not omission.startswith("Campaign/") or omission == "Campaign/files.json":
        fail("omission_control must name an inventoried campaign observation")
    if not REQUIRED.issubset(source):
        fail("source selection must include capsule and campaign verifier")
    if not set(secrets).issubset(evidence):
        fail("test_secrets must identify selected evidence files")
    if any(PurePosixPath(x).parts[0] not in EVIDENCE_DIRS for x in evidence):
        fail("evidence file outside allowed directories")
    metadata_lists(selection)
    if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", args.revision):
        fail("revision must be a full lowercase commit object ID")
    resolved = subprocess.check_output(["git", "rev-parse", "--verify", args.revision + "^{commit}"], cwd=REPO, text=True).strip()
    if resolved != args.revision:
        fail("revision is not the exact commit ID")
    with tempfile.TemporaryDirectory(prefix="nu8-capsule-build-") as temp:
        raw = Path(temp) / "source.tar"
        with raw.open("wb") as out:
            subprocess.run(["git", "archive", "--format=tar", args.revision, "--", *source], cwd=REPO, stdout=out, check=True)
        files = {}
        with tarfile.open(raw, "r:") as archive:
            for member in archive:
                name = member.name.rstrip("/")
                rel(name)
                if member.isdir():
                    continue
                if not member.isfile() or name not in source or name in files:
                    fail("unexpected source archive member: " + name)
                data = archive.extractfile(member).read()
                content_check(name, data, set())
                files["source/" + name] = data
        if set(files) != {"source/" + x for x in source}:
            fail("source selection missing from immutable revision")
        evidence_root = Path(args.evidence)
        for name in evidence:
            data = regular(evidence_root, name).read_bytes()
            content_check(name, data, set(secrets))
            files["evidence/" + name] = data
        excluded = []
        for item in selection["excluded"]:
            if not isinstance(item, dict) or not item.get("reason") or not isinstance(item.get("metadata"), dict):
                fail("excluded entry requires path, reason and metadata")
            name = rel(item.get("path"))
            if PurePosixPath(name).parts[0] not in EVIDENCE_DIRS or name in evidence:
                fail("invalid or included excluded path: " + name)
            path = regular(evidence_root, name)
            excluded.append({"path": name, "reason": item["reason"], "metadata": item["metadata"],
                             "bytes": path.stat().st_size, "sha256": file_digest(path)})
        if len({x["path"] for x in excluded}) != len(excluded):
            fail("duplicate exclusion")
        manifest = {"format": "nu8-review-capsule-v1", "source_revision": resolved,
                    "files": {name: {"bytes": len(data), "sha256": digest(data)} for name, data in sorted(files.items())},
                    "excluded": excluded, "external": selection["external"], "unavailable": selection["unavailable"],
                    "omission_control": "evidence/" + omission,
                    "sensitivity_review": selection["sensitivity_review"],
                    "test_secrets": [{"path": "evidence/" + x, "classification": "deterministic test-only; nonproduction"} for x in secrets],
                    "scope": "Only explicitly listed files; original receipts are unmodified. No full build or execution closure is implied.",
                    "commands": ["python3 tools/nu8_acceptance_campaign.py verify --evidence ../evidence"],
                    "limitations": ["Native binaries and external dependencies are not included; original execution is not rerun.", "Secret detection is not exhaustive; selection requires human review."]}
        files["manifest.json"] = json_bytes(manifest)
        content_check("manifest.json", files["manifest.json"], set())
        output = Path(args.output).absolute()
        if not str(output).endswith(".tar.xz"):
            fail("output must end in .tar.xz")
        if output.exists() or Path(str(output) + ".json").exists():
            fail("output or descriptor already exists")
        output.parent.mkdir(parents=True, exist_ok=True)
        try:
            with tarfile.open(output, "x:xz", format=tarfile.PAX_FORMAT) as tar:
                for name, data in sorted(files.items()):
                    tar_add(tar, name, data)
            size = output.stat().st_size
            if size > LIMIT:
                fail("compressed capsule exceeds 200000000 bytes; create independently verifiable focused parts")
            descriptor = {"format": "nu8-review-descriptor-v1", "archive": output.name, "bytes": size,
                          "sha256": file_digest(output), "source_revision": resolved,
                          "scope": manifest["scope"], "authentication": "Hash is integrity only; authenticate descriptor separately."}
            Path(str(output) + ".json").write_bytes(json_bytes(descriptor))
        except BaseException:
            output.unlink(missing_ok=True)
            Path(str(output) + ".json").unlink(missing_ok=True)
            raise
    print("built", output, "and", str(output) + ".json")


def verify(args):
    archive_path = Path(args.archive).resolve(strict=True)
    desc = json.loads(Path(args.descriptor).read_text())
    if desc.get("format") != "nu8-review-descriptor-v1" or desc.get("archive") != archive_path.name:
        fail("wrong descriptor or archive name")
    if archive_path.stat().st_size > LIMIT or desc.get("bytes") != archive_path.stat().st_size or desc.get("sha256") != file_digest(archive_path):
        fail("archive size or digest mismatch")
    report = []
    def say(s):
        report.append(s)
        print(s)
    with tempfile.TemporaryDirectory(prefix="nu8-capsule-relocated-") as temp:
        root = Path(temp)
        found = {}
        total = 0
        with tarfile.open(archive_path, "r:xz") as tar:
            for m in tar:
                name = rel(m.name)
                if not m.isfile() or name in found:
                    fail("links, directories, special or duplicate members forbidden: " + name)
                if name != "manifest.json" and not (name.startswith("source/") or name.startswith("evidence/")):
                    fail("unexpected archive member: " + name)
                total += m.size
                if total > MAX_EXPANDED:
                    fail("expanded archive exceeds safety limit")
                data = tar.extractfile(m).read()
                found[name] = {"bytes": len(data), "sha256": digest(data)}
                p = root / name
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(data)
        if "manifest.json" not in found:
            fail("missing manifest")
        manifest = json.loads((root / "manifest.json").read_text())
        if manifest.get("format") != "nu8-review-capsule-v1" or manifest.get("source_revision") != desc.get("source_revision"):
            fail("invalid manifest identity")
        del found["manifest.json"]
        if found != manifest.get("files"):
            fail("member inventory mismatch")
        secrets = {x["path"] for x in manifest.get("test_secrets", []) if x.get("classification") == "deterministic test-only; nonproduction"}
        for name in found:
            content_check(name.removeprefix("evidence/"), (root / name).read_bytes(), {s.removeprefix("evidence/") for s in secrets})
        for name in REQUIRED:
            if "source/" + name not in found:
                fail("missing required verifier: " + name)
        say("INTEGRITY: archive hash, paths, inventory and native-binary exclusions verified; descriptor is not authenticated by this check.")
        say("TRUST: reconsumption executes the selected source's Python verifier; authenticate and review the descriptor and source before running this command.")
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        identity = subprocess.run([sys.executable, "tools/nu8_acceptance_identity.py", "controls",
                                   "--revision", desc["source_revision"], "--evidence", str(root / "evidence")],
                                  cwd=root / "source", env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        say(identity.stdout)
        if identity.returncode:
            Path(args.log).write_text("\n".join(report) + "\n")
            fail("relocated build and campaign identity controls failed")
        say("RECONSUMPTION: python3 tools/nu8_acceptance_campaign.py verify --evidence ../evidence")
        cmd = [sys.executable, "tools/nu8_acceptance_campaign.py", "verify", "--evidence", str(root / "evidence")]
        result = subprocess.run(cmd, cwd=root / "source", env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        say("RECONSUMPTION EXIT: " + str(result.returncode))
        say(result.stdout)
        if result.returncode == 0:
            # Test a separate relocated copy: an omitted selected evidence item must not pass.
            removed = rel(manifest.get("omission_control"))
            if removed not in found or not removed.startswith("evidence/"):
                fail("invalid omission-control evidence file")
            control = root / "omission-control"
            shutil.copytree(root / "source", control / "source")
            shutil.copytree(root / "evidence", control / "evidence")
            (control / removed).unlink()
            test = subprocess.run([sys.executable, "tools/nu8_acceptance_campaign.py", "verify", "--evidence", str(control / "evidence")], cwd=control / "source", env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            say("OMISSION CONTROL: removed " + removed + "; exit " + str(test.returncode))
            say(test.stdout)
            if test.returncode != 1 or not test.stdout.rstrip().endswith("case omission"):
                say("FAIL: campaign omission did not reach the exact case-inventory check")
                Path(args.log).write_text("\n".join(report) + "\n")
                fail("omission control did not reach the required rejection; see verification log")
        else:
            say("OMISSION CONTROL: unavailable because baseline reconsumption failed; no success or execution closure claimed.")
        say("UNAVAILABLE: original native execution and dependency/build closure unless independently supplied. Reconsumption is not fresh native execution.")
        say("EXCLUDED: " + json.dumps(manifest.get("excluded", []), sort_keys=True))
        say("EXTERNAL: " + json.dumps(manifest.get("external", []), sort_keys=True))
        say("UNAVAILABLE ITEMS: " + json.dumps(manifest.get("unavailable", []), sort_keys=True))
        Path(args.log).write_text("\n".join(report) + "\n")
        if result.returncode:
            fail("relocated campaign reconsumption failed; see verification log")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    b = sub.add_parser("build")
    for arg in ("revision", "evidence", "selection", "output"):
        b.add_argument("--" + arg, required=True)
    v = sub.add_parser("verify")
    for arg in ("archive", "descriptor", "log"):
        v.add_argument("--" + arg, required=True)
    args = parser.parse_args()
    try:
        (build if args.action == "build" else verify)(args)
    except (ValueError, OSError, subprocess.SubprocessError, tarfile.TarError, json.JSONDecodeError) as exc:
        print("capsule error:", exc, file=sys.stderr)
        if args.action == "verify":
            with open(args.log, "a", encoding="utf-8") as log:
                log.write("CAPSULE VERIFICATION FAILED: " + str(exc) + "\n")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
