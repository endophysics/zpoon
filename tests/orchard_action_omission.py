#!/usr/bin/env python3
"""Test omission matrix validation, build provenance, and post-cleanup replay.

Protocol peer and fake-Cargo tests here exercise the real isolation, patch,
lock-graph, capture, cleanup, and replay code paths without making native
cryptographic claims.
"""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import stat
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import historical_native_mutation
import orchard_action_omission as om
import orchard_action_reference as action_ref
from observations import canonical_hash, identity
from orchard_action_prepared import _Candidate
from qualification import QualificationError
from v6_reference import source_block

def _le(value: int) -> bytes:
    return value.to_bytes(32, "little")


_G = bytes.fromhex("6743f93a6ebda72a8c7c5a2b7fa304fe32b29b4f706aa8f7420f3d8e7a59702f")
_TWO_G = bytes.fromhex("2e531e1c54c621a99f89eacdf16cce625469d4b49e076f92ab82c33801315b25")
_Q = action_ref.PALLAS_Q
_PROFILE = (ROOT / "profiles/configured-regtest-nu63.json").read_bytes()
_PROFILE_SHA = sha256(_PROFILE).hexdigest()
_ZEBRA = "noncryptographic-peer-pin"

_PEER_SCRIPT = r"""
import hashlib, json, sys
lane, profile_sha, zebra, mode = sys.argv[1:]
print("noncryptographic omission peer", file=sys.stderr)
candidate_raw = b""
fail_on_execute = int(mode) if mode.isdigit() else 0
exec_count = 0
for raw_line in sys.stdin:
    req = json.loads(raw_line)
    cmd = req["command"]
    if cmd == "hello":
        reply = {"outcome": "ok", "profileId": lane, "profileSha256": profile_sha, "sourcePin": zebra}
    elif cmd == "project":
        candidate_raw = bytes.fromhex(req["rawBlock"])
        # Re-read the block using the independent reader helper passed via env
        import os
        sys.path.insert(0, os.environ["ZPOON_TOOLS"])
        import orchard_action_reference as ref
        from v6_reference import _block
        blk, _ = _block(candidate_raw, 0, len(candidate_raw))
        txs = []
        for rec in blk["transactions"]:
            s, e = rec["location"]
            ver = 5 if rec["classification"] == "v5" else (6 if rec["classification"] == "v6" else 1)
            txs.append({"hash": rec["txid"] if "txid" in rec else "00"*32, "version": ver, "rawSize": e - s})
        # Use canonical block/tx hashes from zip229/zip244 via read_block if action present, else header
        hdr_end = blk["header"]["location"][1]
        bhash = hashlib.sha256(hashlib.sha256(candidate_raw[:hdr_end]).digest()).digest()[::-1].hex()
        phash = candidate_raw[4:36][::-1].hex()
        import zip229_reference, zip244_reference
        txs_real = []
        for rec in blk["transactions"]:
            s, e = rec["location"]
            cls = rec["classification"]
            if cls == "v5":
                h = zip244_reference.txid_tree(zip244_reference.parse(candidate_raw, s, e))["digest"]
                ver = 5
            elif cls == "v6":
                h = zip229_reference.txid_tree(zip229_reference.parse(candidate_raw, s, e))["digest"]
                ver = 6
            else:
                h = "00" * 32
                ver = 1
            txs_real.append({"hash": h, "version": ver, "rawSize": e - s})
        reply = {
            "outcome": "ok",
            "block": {
                "hash": bhash,
                "parentHash": phash,
                "rawSha256": hashlib.sha256(candidate_raw).hexdigest(),
                "rawSize": len(candidate_raw),
                "transactions": txs_real,
            },
        }
    elif cmd == "execute":
        exec_count += 1
        if fail_on_execute and exec_count == fail_on_execute:
            print(json.dumps({"schemaVersion": 2, "outcome": "ok", "receipts": []}, separators=(",", ":")), flush=True)
            continue
        import os
        sys.path.insert(0, os.environ["ZPOON_TOOLS"])
        import orchard_action_reference as ref
        profile = open(os.environ["ZPOON_PROFILE"], "rb").read()
        height = req["jobs"][0]["height"]
        bundles = ref.read_block(candidate_raw, profile_bytes=profile, height=height, previous_outputs={})
        by_key = {(b.job["kind"], b.job["txIndex"]): b for b in bundles}
        receipts = []
        for job in req["jobs"]:
            b = by_key[(job["kind"], job["txIndex"])]
            obs = b.observation
            raw_sha = job["rawSha256"]
            bad_mode = mode == "reject-negative" and raw_sha == os.environ.get("ZPOON_NEG_SHA") and job["kind"] == 11
            omit_mode = mode == "omit-slot-0" and raw_sha == os.environ.get("ZPOON_OMIT_SHA")
            ok = not bad_mode
            if omit_mode:
                ok = True
            receipts.append({
                "job": job,
                "ok": ok,
                "code": "ok" if ok else obs["pool"],
                "proofs": int(ok),
                "spendSignatures": len(obs["actions"]) if ok else 0,
                "bindingSignatures": int(ok),
                "actionAuthorization": obs,
            })
        reply = {"outcome": "ok", "receipts": receipts}
    elif cmd == "close":
        reply = {"outcome": "closed"}
    else:
        raise SystemExit(f"unexpected command: {cmd}")
    print(json.dumps({"schemaVersion": 2, **reply}, separators=(",", ":")), flush=True)
    if cmd == "close":
        break
"""


def _action_wire(cv=_G, nullifier=_le(2), rk=_G, cmx=_le(_Q - 1), epk=_TWO_G, sig_byte=11) -> bytes:
    return cv + nullifier + rk + cmx + epk + bytes(660)


def _component_wire(rows, *, flags=3, balance=0, anchor=_le(2), tag=1) -> bytes:
    size = 2720 + 2272 * len(rows)
    return (bytes((len(rows),)) + b"".join(rows) + bytes((flags,))
            + balance.to_bytes(8, "little", signed=True) + anchor
            + b"\xfd" + size.to_bytes(2, "little")
            + bytes((tag + 1,)) * size
            + b"".join(bytes((tag + 10 + i,)) * 64 for i in range(len(rows)))
            + bytes((tag + 20,)) * 64)


def _tx_wire(version: int, height: int, orchard=b"\0", ironwood=b"\0") -> bytes:
    branch = 0x37A5165B
    front = bytes((version, 0, 0, 128)) + bytes.fromhex("0a27a726" if version == 5 else "98b684d8")
    front += branch.to_bytes(4, "little") + bytes(4) + height.to_bytes(4, "little")
    return front + b"\0\0\0\0" + orchard + (ironwood if version == 6 else b"")


def _make_sample_matrix_rows():
    rows = []
    for operator in om.OPERATORS:
        omitted = 0 if operator == om.FIRST else 1
        # Spend slots 0 and 1 (V6 multi-action)
        for corrupted in (0, 1):
            is_omit = corrupted == omitted
            rows.append({
                "id": f"omission/{operator}/h424/orchard/wrong-spend-signature{'' if corrupted == 0 else '-1'}",
                "families": [om.FAMILY],
                "kind": om.KIND_SPEND,
                "receiptLevel": om.OMITTED_TIER if is_omit else om.RETAINED_TIER,
                "executions": 1,
                "operator": operator,
                "omittedSlot": omitted,
                "corruptedOrdinal": corrupted,
                "pool": "orchard",
                "format": 6,
                "height": 424,
                "transactionIndex": 1,
                "multiAction": True,
                "multiPool": True,
                "programSha256": {om.BASELINE: "base-sha", f"mutant-{operator}": f"mut-{operator}"},
                "negativeBlockSha256": f"{corrupted:064x}",
                "submittedJobSha256": f"{corrupted + 10:064x}",
                "baselineRouteSha256": "b" * 64,
                "mutantRouteSha256": "m" * 64,
                "baselineOutcome": {"ok": False, "code": "orchard"},
                "mutantOutcome": {"ok": is_omit, "code": "ok" if is_omit else "orchard"},
                "mutantActionInputSha256": "a" * 64,
                "siblingPools": {"ok": [True], "codes": ["ironwood"], "pools": ["ironwood"]},
                "independentSignatures": {"proofVerified": True, "bindingVerified": True, "sighashUnchanged": True},
            })
        # Proof, binding, and positive across V5 and V6
        for fmt, pool in ((5, "orchard"), (6, "ironwood")):
            rows.append({
                "id": f"omission/{operator}/v{fmt}/wrong-proof",
                "families": [om.FAMILY], "kind": om.KIND_PROOF, "receiptLevel": om.PROOF_TIER,
                "executions": 1, "operator": operator, "omittedSlot": 0, "corruptedOrdinal": None,
                "pool": pool, "format": fmt, "height": 422, "transactionIndex": 1,
                "multiAction": True, "multiPool": False,
                "programSha256": {om.BASELINE: "base-sha", f"mutant-{operator}": f"mut-{operator}"},
                "negativeBlockSha256": "1" * 64, "submittedJobSha256": "2" * 64,
                "baselineRouteSha256": "b" * 64, "mutantRouteSha256": "m" * 64,
                "baselineOutcome": {"ok": False, "code": pool},
                "mutantOutcome": {"ok": False, "code": pool},
                "mutantActionInputSha256": "a" * 64, "siblingPools": None,
                "independentSignatures": {"proofVerified": False, "bindingVerified": True, "sighashUnchanged": True},
            })
            rows.append({
                "id": f"omission/{operator}/v{fmt}/wrong-binding-signature",
                "families": [om.FAMILY], "kind": om.KIND_BINDING, "receiptLevel": om.BINDING_TIER,
                "executions": 1, "operator": operator, "omittedSlot": 0, "corruptedOrdinal": None,
                "pool": pool, "format": fmt, "height": 422, "transactionIndex": 1,
                "multiAction": True, "multiPool": False,
                "programSha256": {om.BASELINE: "base-sha", f"mutant-{operator}": f"mut-{operator}"},
                "negativeBlockSha256": "3" * 64, "submittedJobSha256": "4" * 64,
                "baselineRouteSha256": "b" * 64, "mutantRouteSha256": "m" * 64,
                "baselineOutcome": {"ok": False, "code": pool},
                "mutantOutcome": {"ok": False, "code": pool},
                "mutantActionInputSha256": "a" * 64, "siblingPools": None,
                "independentSignatures": {"proofVerified": True, "bindingVerified": False, "sighashUnchanged": True},
            })
            rows.append({
                "id": f"omission/{operator}/v{fmt}/original",
                "families": [om.FAMILY], "kind": om.KIND_POSITIVE, "receiptLevel": om.POSITIVE_TIER,
                "executions": 1, "operator": operator, "omittedSlot": 0, "corruptedOrdinal": None,
                "pool": pool, "format": fmt, "height": 422, "transactionIndex": 1,
                "multiAction": True, "multiPool": False,
                "programSha256": {om.BASELINE: "base-sha", f"mutant-{operator}": f"mut-{operator}"},
                "negativeBlockSha256": "5" * 64, "submittedJobSha256": "6" * 64,
                "baselineRouteSha256": "b" * 64, "mutantRouteSha256": "m" * 64,
                "baselineOutcome": {"ok": True, "code": "ok"},
                "mutantOutcome": {"ok": True, "code": "ok"},
                "mutantActionInputSha256": "a" * 64, "siblingPools": None,
                "independentSignatures": {"proofVerified": True, "bindingVerified": True, "sighashUnchanged": True},
            })
    return rows


def _toy_rust_workspace(work: Path) -> tuple[Path, Path, Path]:
    """Create a real minimal workspace and fake registry checkout of orchard 0.16.0."""
    root = work / "repo"
    cargo_home = work / "cargo-home"
    reg_orchard = cargo_home / "registry/src/index.crates.io-test/orchard-0.16.0"
    (reg_orchard / "src/bundle").mkdir(parents=True)
    (reg_orchard / "Cargo.toml").write_text('[package]\nname = "orchard"\nversion = "0.16.0"\n', encoding="utf-8")
    (reg_orchard / "src/lib.rs").write_text("pub mod bundle;\n", encoding="utf-8")
    (reg_orchard / "src/bundle/batch.rs").write_text(
        "pub struct BundleSignature;\n"
        "impl BatchValidator {\n"
        "    pub fn add_bundle<V: Copy + Into<i64>>(&mut self, bundle: &Bundle) {\n"
        "        for action in bundle.actions().iter() {\n"
        "            self.signatures.push(BundleSignature {\n"
        "                signature: action,\n"
        "            });\n"
        "        }\n"
        "    }\n"
        "}\n",
        encoding="utf-8",
    )

    (root / "Cargo.toml").parent.mkdir(parents=True, exist_ok=True)
    (root / "Cargo.toml").write_text('[workspace]\nmembers = []\n', encoding="utf-8")
    (root / "Cargo.lock").write_text("version = 3\n", encoding="utf-8")
    (root / "xtask").mkdir()
    (root / "profiles").mkdir()
    (root / "vendor/zebra").mkdir(parents=True)
    (root / "requirements").mkdir()
    (root / "requirements/vendor-zebra.json").write_text("{}\n", encoding="utf-8")
    pkg = root / "crates/offline-native"
    (pkg / "src/historical").mkdir(parents=True)
    (pkg / "Cargo.toml").write_text('[package]\nname = "offline-native"\nversion = "0.1.0"\n', encoding="utf-8")
    (pkg / "src/historical/main.rs").write_text("fn main() {}\n", encoding="utf-8")
    (pkg / "Cargo.lock").write_text(
        'version = 3\n\n'
        '[[package]]\n'
        'name = "orchard"\n'
        'version = "0.16.0"\n'
        'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
        'checksum = "4ae7ceb7b5387bd76cf3c0712f57708795c925cecf097036cedb60b5c3706e8f"\n'
        'dependencies = ["serde"]\n\n'
        '[[package]]\n'
        'name = "serde"\n'
        'version = "1.0.200"\n'
        'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
        'checksum = "deadbeef"\n',
        encoding="utf-8",
    )
    return root, cargo_home, reg_orchard


def _write_fake_cargo(path: Path, mode: str = "ok") -> None:
    path.write_text(
        f"""#!/usr/bin/env python3
import json, os, pathlib, re, sys
pkg = pathlib.Path.cwd()
target = pathlib.Path(os.environ["CARGO_TARGET_DIR"]) / "release"
target.mkdir(parents=True, exist_ok=True)
overlay = (pkg / ".cargo/config.toml").read_text()
override = pathlib.Path(re.search(r"path = '([^']+)'", overlay).group(1))
mode = {mode!r}
if mode.startswith("parallel"):
    import time
    rendezvous = pathlib.Path(os.environ["OMISSION_RENDEZVOUS"])
    source = (override / "src/bundle/batch.rs").read_text()
    operator = "first" if "if index == 0" in source else "final"
    (rendezvous / operator).write_text("entered")
    deadline = time.monotonic() + 15
    while not (rendezvous / ("final" if operator == "first" else "first")).exists():
        if time.monotonic() >= deadline:
            print("parallel builds did not overlap", file=sys.stderr)
            sys.exit(1)
        time.sleep(0.01)
    if mode == "parallel-fail" and operator == "first":
        (rendezvous / "failed").write_text("failed")
        print("synthetic first failure", file=sys.stderr)
        sys.exit(1)
    if mode == "parallel-fail":
        while not (rendezvous / "failed").exists():
            if time.monotonic() >= deadline:
                sys.exit(1)
            time.sleep(0.01)
        time.sleep(0.2)
        (rendezvous / "final-finished").write_text("finished")
    print("operator=" + operator, file=sys.stderr)
if mode == "fail-build":
    print("synthetic cargo build error", file=sys.stderr)
    sys.exit(1)
if mode == "drift-consumed":
    (override / "src/lib.rs").write_text("pub mod bundle;\\n// injected post-seal drift\\n")
lock_path = pkg / "Cargo.lock"
lock_text = lock_path.read_text()
# Remove source and checksum from orchard 0.16.0 like real cargo [patch.crates-io].
lines = lock_text.splitlines(keepends=True)
out = []
in_orchard = False
in_serde = False
for line in lines:
    if line.strip() == "[[package]]":
        in_orchard = in_serde = False
    if line.strip() == 'name = "orchard"':
        in_orchard = True
    if line.strip() == 'name = "serde"':
        in_serde = True
    if in_orchard and (line.startswith("source = ") or line.startswith("checksum = ")):
        continue
    if mode == "drift-lock" and in_serde and line.startswith('version = "1.0.200"'):
        line = 'version = "1.0.201"\\n'
    if mode == "drift-lock-checksum" and in_serde and line.startswith('checksum = "deadbeef"'):
        line = 'checksum = "cafebabe"\\n'
    out.append(line)
lock_path.write_text("".join(out))
exe = target / "historical-canopy-reference"
exe.write_text("#!/bin/sh\\nexit 0\\n")
exe.chmod(0o755)
print(json.dumps({{"reason": "compiler-artifact", "fresh": False, "manifest_path": str(override / "Cargo.toml"), "target": {{"src_path": str(override / "src/lib.rs")}}}}))
print(json.dumps({{"reason": "compiler-artifact", "fresh": False, "manifest_path": str(pkg / "Cargo.toml"), "executable": str(exe), "target": {{"src_path": str(pkg / "src/historical/main.rs")}}}}))
""",
        encoding="utf-8",
    )
    path.chmod(0o755)


class OrchardActionOmissionTests(unittest.TestCase):
    def test_matrix_validation_requires_proof_binding_positive_and_final_multi_action(self):
        complete = _make_sample_matrix_rows()
        om._validate_matrix(complete)
        controls = om._matrix_controls(complete)
        self.assertEqual(len(controls), 7)
        self.assertTrue(all(row["rejected"] for row in controls))

        # Classifier must reject unrefused proof/binding or refused positive.
        with self.assertRaisesRegex(QualificationError, "proof-invalid negative was accepted"):
            om._classify(om.MUTANT, True, "ok", "orchard", None, 0, kind=om.KIND_PROOF)
        with self.assertRaisesRegex(QualificationError, "binding-invalid negative was accepted"):
            om._classify(om.MUTANT, True, "ok", "ironwood", None, 0, kind=om.KIND_BINDING)
        with self.assertRaisesRegex(QualificationError, "valid counterpart was refused"):
            om._classify(om.MUTANT, False, "orchard", "orchard", None, 0, kind=om.KIND_POSITIVE)
        self.assertEqual(om._classify(om.MUTANT, False, "orchard", "orchard", None, 0, kind=om.KIND_PROOF), om.PROOF_TIER)
        self.assertEqual(om._classify(om.MUTANT, False, "ironwood", "ironwood", None, 0, kind=om.KIND_BINDING), om.BINDING_TIER)
        self.assertEqual(om._classify(om.MUTANT, True, "ok", "orchard", None, 0, kind=om.KIND_POSITIVE), om.POSITIVE_TIER)

        # Removing final multi-Action later-slot omission fails.
        no_final_later = [r for r in complete if not (r["operator"] == om.FINAL and r["receiptLevel"] == om.OMITTED_TIER)]
        with self.assertRaisesRegex(QualificationError, "zero omitted-check-incorrect-acceptance"):
            om._validate_matrix(no_final_later)

    def test_same_count_semantic_controls_and_weak_checker_detector(self):
        complete = _make_sample_matrix_rows()
        controls = om._misattribution_controls(complete, {"omission-baseline": "b", "mutant": "m"})
        self.assertEqual(len(controls), 9)
        self.assertEqual({row["case"] for row in controls[:7]}, set(om.SEMANTIC_CONTROLS))
        self.assertEqual({row["case"] for row in controls[7:]}, set(om.INVENTORY_CONTROLS))
        weak = om._weak_checker_detector(complete)
        self.assertEqual(len(weak), 7)
        self.assertTrue(all(row["mutationPassedWeakChecker"] for row in weak))

    def test_real_mutant_provenance_patch_reconstruction_and_cleanup(self):
        with TemporaryDirectory() as work_str:
            work = Path(work_str)
            root, cargo_home, _ = _toy_rust_workspace(work)
            fake_cargo = work / "fake-cargo"
            _write_fake_cargo(fake_cargo, "ok")
            output = work / "output"
            output.mkdir()
            commands, artifacts = [], []
            with patch.dict(os.environ, {"CARGO_HOME": str(cargo_home), "ZPOON_CARGO": str(fake_cargo)}), \
                 TemporaryDirectory(prefix="omission-exec-", dir=output) as exec_dir:
                ev = om._mutant(root, output, om.FIRST, commands, artifacts, exec_dir=Path(exec_dir))
                self.assertEqual(ev["status"], "built")
                self.assertTrue(Path(ev["mutantExecutable"]["path"]).is_file())
            # Transient executable and temp build dir are gone after context exit.
            self.assertEqual(list(output.glob("omission-*")), [])
            self.assertEqual(list(output.glob("omission-mutant-*")), [])

            prov = output / "provenance" / om.FIRST
            required_files = ("dependency.patch", "cargo-overlay.toml", "Cargo.lock.private",
                              "build-omission-mutant.stdout.log", "build-omission-mutant.stderr.log", "changes.json")
            for name in required_files:
                self.assertTrue((prov / name).is_file(), name)
            changes_doc = json.loads((prov / "changes.json").read_bytes())
            serialized_changes = json.dumps(changes_doc)
            for marker in ("/tmp/", "/var/", "/home/", "/nix/store/", "/Users/"):
                self.assertNotIn(marker, serialized_changes)
            self.assertTrue(changes_doc["privateLock"]["otherPackagesUnchanged"])
            self.assertFalse(changes_doc["mutantExecutable"]["retainedOnDisk"])
            for key in ("patchRetained", "cargoOverlayRetained", "privateLockRetained",
                        "buildLog_stdout", "buildLog_stderr"):
                rel = changes_doc[key]["path"]
                self.assertTrue(rel.startswith(f"provenance/{om.FIRST}/"), (key, rel))
                self.assertEqual(identity(output / rel)["sha256"], changes_doc[key]["sha256"])

    def test_parallel_builds_overlap_and_preserve_ordered_provenance(self):
        with TemporaryDirectory() as work_str:
            work = Path(work_str)
            root, cargo_home, _ = _toy_rust_workspace(work)
            cargo = work / "cargo"
            _write_fake_cargo(cargo, "parallel")
            output = (work / "out").resolve()
            output.mkdir()
            commands, artifacts = [], []
            env = {"CARGO_HOME": str(cargo_home), "ZPOON_CARGO": str(cargo),
                   "ZPOON_QUALIFICATION_JOBS": "2", "OMISSION_RENDEZVOUS": str(work)}
            with patch.dict(os.environ, env), TemporaryDirectory(prefix="omission-exec-", dir=output) as exec_dir:
                mutants = om._build_mutants(root, output, Path(exec_dir), commands, artifacts)
                self.assertEqual(list(mutants), list(om.OPERATORS))
                for operator in om.OPERATORS:
                    self.assertTrue(Path(mutants[operator]["mutantExecutable"]["path"]).is_file())
                    provenance = output / "provenance" / operator
                    manifest = json.loads((provenance / "changes.json").read_bytes())
                    self.assertEqual(manifest["operator"], operator)
                    self.assertIn("operator=" + operator, (provenance / "build-omission-mutant.stderr.log").read_text())
                self.assertEqual(len(commands), 2)
                artifact_operators = [Path(item["path"]).relative_to(output).parts[1] for item in artifacts]
                self.assertEqual(set(artifact_operators), set(om.OPERATORS))
                self.assertEqual(artifact_operators, sorted(artifact_operators, key=om.OPERATORS.index))
            self.assertEqual(list(output.glob("omission-*")), [])

    def test_parallel_failure_joins_other_build_before_cleanup(self):
        with TemporaryDirectory() as work_str:
            work = Path(work_str)
            root, cargo_home, _ = _toy_rust_workspace(work)
            cargo = work / "cargo"
            _write_fake_cargo(cargo, "parallel-fail")
            output = (work / "out").resolve()
            output.mkdir()
            commands, artifacts = [], []
            env = {"CARGO_HOME": str(cargo_home), "ZPOON_CARGO": str(cargo),
                   "ZPOON_QUALIFICATION_JOBS": "2", "OMISSION_RENDEZVOUS": str(work)}
            with patch.dict(os.environ, env):
                with self.assertRaisesRegex(QualificationError, "synthetic first failure"):
                    with TemporaryDirectory(prefix="omission-exec-", dir=output) as exec_dir:
                        try:
                            om._build_mutants(root, output, Path(exec_dir), commands, artifacts)
                        finally:
                            self.assertTrue((work / "final-finished").is_file())
                            self.assertTrue((Path(exec_dir) / "omission-mutant-final").is_file())
            self.assertEqual(list(output.glob("omission-*")), [])
            self.assertEqual(len(commands), 2)
            artifact_operators = [Path(item["path"]).relative_to(output).parts[1] for item in artifacts]
            self.assertEqual(set(artifact_operators), set(om.OPERATORS))
            self.assertEqual(artifact_operators, sorted(artifact_operators, key=om.OPERATORS.index))
            for operator, status in ((om.FIRST, "failed"), (om.FINAL, "built")):
                manifest = json.loads((output / "provenance" / operator / "changes.json").read_bytes())
                self.assertEqual(manifest["status"], status)

    def test_rejects_consumed_copy_drift_unrelated_lock_drift_and_missing_patch(self):
        with TemporaryDirectory() as work_str:
            work = Path(work_str)
            root, cargo_home, reg_orchard = _toy_rust_workspace(work)
            for mode, err_pat in (
                ("drift-consumed", "consumed build copy changed during compilation"),
                ("drift-lock", "private lock added, removed, or reordered packages"),
                ("drift-lock-checksum", "private lock dependency serde 1.0.200 drifted"),
                ("fail-build", "isolated omission mutant did not build"),
            ):
                with self.subTest(mode=mode):
                    fake_cargo = work / f"cargo-{mode}"
                    _write_fake_cargo(fake_cargo, mode)
                    output = work / f"out-{mode}"
                    output.mkdir()
                    commands, artifacts = [], []
                    with patch.dict(os.environ, {"CARGO_HOME": str(cargo_home), "ZPOON_CARGO": str(fake_cargo)}), \
                         TemporaryDirectory(prefix="omission-exec-", dir=output) as exec_dir, \
                         self.assertRaisesRegex(QualificationError, err_pat):
                        om._mutant(root, output, om.FINAL, commands, artifacts, exec_dir=Path(exec_dir))
                    # Temp build directories cleaned up; provenance artifacts retained and registered.
                    self.assertEqual(list(output.glob("omission-*")), [])
                    prov = output / "provenance" / om.FINAL
                    self.assertTrue((prov / "dependency.patch").is_file())
                    self.assertTrue((prov / "cargo-overlay.toml").is_file())
                    self.assertTrue((prov / "build-omission-mutant.stdout.log").is_file())
                    self.assertTrue((prov / "build-omission-mutant.stderr.log").is_file())
                    self.assertTrue((prov / "changes.json").is_file())
                    self.assertEqual(json.loads((prov / "changes.json").read_bytes())["status"], "failed")
                    for item in artifacts:
                        self.assertEqual(identity(Path(item["path"])), item)

            # Corrupted / missing retained patch rejected by reconstruction verifier.
            fake_ok = work / "cargo-ok"
            _write_fake_cargo(fake_ok, "ok")
            out_ok = work / "out-patch"
            out_ok.mkdir()
            with patch.dict(os.environ, {"CARGO_HOME": str(cargo_home), "ZPOON_CARGO": str(fake_ok)}):
                ev = om._mutant(root, out_ok, om.FIRST, [], [])
            patch_path = out_ok / "provenance" / om.FIRST / "dependency.patch"
            patch_path.write_text("corrupted patch\n", encoding="utf-8")
            with self.assertRaisesRegex(QualificationError, "malformed patch header"):
                om._verify_patch_reconstruction(reg_orchard, patch_path, reg_orchard, ev["changes"], ev["mutantDependencySha256"])
            patch_path.unlink()
            with self.assertRaisesRegex(QualificationError, "missing retained patch"):
                om._verify_patch_reconstruction(reg_orchard, patch_path, reg_orchard, ev["changes"], ev["mutantDependencySha256"])

    def _peer_trials(self):
        v6_mixed = _tx_wire(6, 424, _component_wire([_action_wire(), _action_wire(cv=_TWO_G, nullifier=_le(3))]),
                            _component_wire([_action_wire(nullifier=_le(4))], flags=7, balance=-1, tag=7))
        raw = source_block([_tx_wire(6, 424), v6_mixed])
        bundles = action_ref.read_block(raw, profile_bytes=_PROFILE, height=424, previous_outputs={})
        jobs = [{**b.job, "history": None, "saplingFrontier": "", "sproutAnchorTrees": [], "sproutFrontier": ""}
                for b in bundles]
        cand = _Candidate(raw, bundles, jobs)
        facts_pos = {"id": "prepared/h424/original", "kind": om.KIND_POSITIVE, "ordinal": None,
                     "pool": "orchard", "format": 6, "height": 424, "transactionIndex": 1,
                     "source": {"txid": bundles[0].observation["sighash"] * 0 + __import__("zip229_reference").txid_tree(
                         __import__("zip229_reference").parse(raw, *bundles[0].source_spans["transaction"]))["digest"],
                                "transactionSpan": bundles[0].source_spans["transaction"],
                                "negativeBlockSha256": cand.jobs[0]["rawSha256"]},
                     "independent": {"proofVerified": True, "bindingVerified": True, "sighashUnchanged": True}}
        # Build negative block (flip 1 byte in bindingSig of orchard)
        off = bundles[0].source_spans["bindingSignature"][0] + 32
        neg_raw = raw[:off] + bytes([raw[off] ^ 1]) + raw[off + 1:]
        neg_bundles = action_ref.read_block(neg_raw, profile_bytes=_PROFILE, height=424, previous_outputs={})
        neg_jobs = [{**b.job, "history": None, "saplingFrontier": "", "sproutAnchorTrees": [], "sproutFrontier": ""}
                    for b in neg_bundles]
        neg_cand = _Candidate(neg_raw, neg_bundles, neg_jobs)
        facts_neg = {**facts_pos, "id": "prepared/h424/wrong-binding-signature",
                     "kind": om.KIND_BINDING,
                     "source": {**facts_pos["source"], "negativeBlockSha256": neg_cand.jobs[0]["rawSha256"]},
                     "independent": {"proofVerified": True, "bindingVerified": False, "sighashUnchanged": True}}
        return [
            om._Trial(facts_pos, cand, cand, 0),
            om._Trial(facts_neg, cand, neg_cand, 0),
        ]

    def _run_peer_route(self, work: Path, plan, *, label: str, role: str, operator: str | None,
                        mode: str, program_tag: bytes, provider_tag: bytes, artifacts: list):
        prog = work / f"prog-{label}.bin"
        prog.write_bytes(program_tag)
        prog.chmod(0o755)
        prov = work / "shipping-provider.bin"
        prov.write_bytes(provider_tag)
        prov.chmod(0o755)
        prog_id = identity(prog, executable=True)
        prov_id = identity(prov, executable=True)
        auth = {"profileId": "configured-regtest-nu63", "profileSha256": _PROFILE_SHA,
                "prefixSha256": "p" * 64, "contractSha256": "c" * 64, "sourceSha256": "s" * 64,
                "zebraRevision": _ZEBRA, "cargoLockSha256": "l" * 64, "witnessSourceSha256": "w" * 64}
        authorities = {"profile": {"sha256": _PROFILE_SHA}, "zebraRevision": _ZEBRA}
        argv = [sys.executable, "-B", "-c", _PEER_SCRIPT, "configured-regtest-nu63", _PROFILE_SHA, _ZEBRA, mode]
        neg_sha = plan[1].negative.jobs[0]["rawSha256"] if len(plan) > 1 else ""
        env = {**os.environ, "ZPOON_TOOLS": str(ROOT / "tools"),
               "ZPOON_PROFILE": str(ROOT / "profiles/configured-regtest-nu63.json"),
               "ZPOON_NEG_SHA": neg_sha}
        captured = SimpleNamespace(report={})
        out = work / "runtime"
        out.mkdir(parents=True, exist_ok=True)
        with patch.object(historical_native_mutation, "_provider_argv", lambda *_: argv), \
             patch.dict(os.environ, env):
            sealer = om._OperatorRoutes(
                om.BASELINE if role == "baseline" else f"MUTANT:{operator}",
                operator, label, role, prog_id, prov_id, auth, plan,
                captured, ROOT, out, ROOT / "profiles/configured-regtest-nu63.json",
                work / "prefix", authorities, artifacts,
            )
        return sealer, prog_id, prov_id, auth, out

    def test_failure_safe_capture_retains_incomplete_streams(self):
        with TemporaryDirectory() as work_str:
            work = Path(work_str)
            plan = self._peer_trials()
            artifacts = []
            with self.assertRaises(QualificationError):
                self._run_peer_route(work, plan, label="omission-mutant-first", role="mutant", operator=om.FIRST,
                                     mode="3", program_tag=b"MUTANT-BIN", provider_tag=b"BASE-BIN",
                                     artifacts=artifacts)
            sdir = work / "runtime" / om.FAMILY / "omission-mutant-first"
            manifest_path = sdir / om._MANIFEST
            self.assertTrue(manifest_path.is_file())
            manifest = json.loads(manifest_path.read_bytes())
            self.assertEqual(manifest["captureStatus"], "incomplete")
            self.assertEqual(manifest["operator"], om.FIRST)
            self.assertEqual(manifest["executedProgram"]["sha256"], sha256(b"MUTANT-BIN").hexdigest())
            self.assertEqual(manifest["shippingProvider"]["sha256"], sha256(b"BASE-BIN").hexdigest())
            by_name = {Path(item["path"]).name: item for item in artifacts}
            self.assertEqual(set(by_name), {
                "session.json", "omission-mutant-first.stdin.raw", "omission-mutant-first.stdout.raw",
                "omission-mutant-first.stderr.raw", "omission-mutant-first.frames.jsonl",
            })
            self.assertGreater((sdir / "omission-mutant-first.stdin.raw").stat().st_size, 0)
            for item in artifacts:
                self.assertEqual(identity(Path(item["path"])), item)

    def test_post_cleanup_replay_manifest_accounting_and_mixed_sibling(self):
        with TemporaryDirectory() as work_str:
            work = Path(work_str)
            plan = self._peer_trials()
            artifacts = []
            sealer, prog_id, prov_id, auth, out = self._run_peer_route(
                work, plan, label="omission-mutant-first", role="mutant", operator=om.FIRST,
                mode="reject-negative", program_tag=b"MUTANT-BIN", provider_tag=b"BASE-BIN",
                artifacts=artifacts,
            )
            # Delete executed binary before replay to prove zero runtime dependency.
            Path(prog_id["path"]).unlink()
            manifest = sealer.manifest
            self.assertEqual(manifest["captureStatus"], "closed")
            self.assertEqual(manifest["caseWalks"], 2)
            self.assertEqual(manifest["providerStarts"], 1)
            self.assertNotEqual(manifest["executedProgram"]["sha256"], manifest["shippingProvider"]["sha256"])

            replayed_manifest, replayed_routes = om._replay_session(
                sealer.session_dir, sealer.manifest_seal,
                label="omission-mutant-first", program_name="MUTANT:first",
                expected_role="mutant", expected_operator=om.FIRST,
                expected_program=prog_id, shipping_provider=prov_id,
                expected_authority=auth, plan=plan, captured_routes=sealer.routes,
            )
            self.assertEqual(replayed_manifest["caseWalks"], 2)
            neg_route = replayed_routes[plan[1].id]
            self.assertIsNotNone(neg_route["sibling"])
            self.assertEqual(neg_route["sibling"]["codes"], ["ok"])
            self.assertEqual(neg_route["sibling"]["pools"], ["ironwood"])
            self.assertIsNotNone(neg_route["route"]["negative"]["otherPools"])

            # Donor session with different program/verdicts for substitution controls.
            # Donor session with different program for same-count manifest/stream substitution controls.
            donor_work = work / "donor"
            donor_work.mkdir()
            donor_sealer, donor_prog, _, _, _ = self._run_peer_route(
                donor_work, plan, label="omission-mutant-first", role="mutant", operator=om.FIRST,
                mode="reject-negative", program_tag=b"DONOR-BIN", provider_tag=b"BASE-BIN",
                artifacts=[],
            )
            # Second donor with spend-slot-0 accepted verdict on a slot-0 spend trial (same-shape verdict mismatch).
            spend_trial = om._Trial(
                {**plan[1].facts, "id": "prepared/h424/wrong-spend-signature", "kind": om.KIND_SPEND, "ordinal": 0},
                plan[1].original, plan[1].negative, 0,
            )
            donor_accept_work = work / "donor-accept"
            donor_accept_work.mkdir()
            orig_neg_env = plan[1].negative.jobs[0]["rawSha256"]
            with patch.dict(os.environ, {"ZPOON_OMIT_SHA": orig_neg_env}):
                accept_sealer, accept_prog, _, _, _ = self._run_peer_route(
                    donor_accept_work, [plan[0], spend_trial], label="omission-mutant-first", role="mutant",
                    operator=om.FIRST, mode="omit-slot-0", program_tag=b"DONOR-ACCEPT", provider_tag=b"BASE-BIN",
                    artifacts=[],
                )

            # 1. Missing stream
            t_miss = work / "ctrl-missing"
            shutil.copytree(sealer.session_dir, t_miss)
            (t_miss / "omission-mutant-first.stdin.raw").unlink()
            with self.assertRaisesRegex(QualificationError, "missing regular file"):
                om._replay_session(t_miss, sealer.manifest_seal, label="omission-mutant-first", program_name="MUTANT:first",
                                   expected_role="mutant", expected_operator=om.FIRST, expected_program=prog_id,
                                   shipping_provider=prov_id, expected_authority=auth, plan=plan)

            # 2. Truncated stream (both unresealed and resealed)
            t_trunc = work / "ctrl-trunc"
            shutil.copytree(sealer.session_dir, t_trunc)
            stdout_p = t_trunc / "omission-mutant-first.stdout.raw"
            stdout_p.write_bytes(stdout_p.read_bytes()[:-1])
            with self.assertRaisesRegex(QualificationError, "capture file.*stdout.*bytes"):
                om._replay_session(t_trunc, sealer.manifest_seal, label="omission-mutant-first", program_name="MUTANT:first",
                                   expected_role="mutant", expected_operator=om.FIRST, expected_program=prog_id,
                                   shipping_provider=prov_id, expected_authority=auth, plan=plan)
            m_trunc = json.loads((t_trunc / om._MANIFEST).read_bytes())
            m_trunc["streams"]["stdout"].update(om._file_fields(identity(stdout_p)))
            (t_trunc / om._MANIFEST).write_text(json.dumps(m_trunc), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "complete protocol streams"):
                om._replay_session(t_trunc, om._file_fields(identity(t_trunc / om._MANIFEST)),
                                   label="omission-mutant-first", program_name="MUTANT:first",
                                   expected_role="mutant", expected_operator=om.FIRST, expected_program=prog_id,
                                   shipping_provider=prov_id, expected_authority=auth, plan=plan)

            # 3. Altered response bytes (mutated verdict on negative)
            t_alt = work / "ctrl-altered"
            shutil.copytree(sealer.session_dir, t_alt)
            sp = t_alt / "omission-mutant-first.stdout.raw"
            data = sp.read_bytes()
            replaced = data.replace(b'"ok":false,"code":"orchard"', b'"ok":true,"code":"invalid1"', 1)
            self.assertEqual(len(data), len(replaced))
            sp.write_bytes(replaced)
            with self.assertRaisesRegex(QualificationError, "capture file.*stdout.*sha256"):
                om._replay_session(t_alt, sealer.manifest_seal, label="omission-mutant-first", program_name="MUTANT:first",
                                   expected_role="mutant", expected_operator=om.FIRST, expected_program=prog_id,
                                   shipping_provider=prov_id, expected_authority=auth, plan=plan)

            # 4. Foreign session swap (raw streams replaced by accept_sealer)
            t_for = work / "ctrl-foreign"
            shutil.copytree(sealer.session_dir, t_for)
            for fname in om._session_files("omission-mutant-first").values():
                shutil.copyfile(accept_sealer.session_dir / fname, t_for / fname)
            with self.assertRaisesRegex(QualificationError, r"capture file.*stdout\.raw\.(bytes|sha256)"):
                om._replay_session(t_for, sealer.manifest_seal, label="omission-mutant-first", program_name="MUTANT:first",
                                   expected_role="mutant", expected_operator=om.FIRST, expected_program=prog_id,
                                   shipping_provider=prov_id, expected_authority=auth, plan=plan)

            # 5. Same-count resealed donor session (program sha mismatch and semantic verdict mismatch)
            with self.assertRaisesRegex(QualificationError, "manifest executedProgram"):
                om._replay_session(donor_sealer.session_dir, donor_sealer.manifest_seal,
                                   label="omission-mutant-first", program_name="MUTANT:first",
                                   expected_role="mutant", expected_operator=om.FIRST, expected_program=prog_id,
                                   shipping_provider=prov_id, expected_authority=auth, plan=plan)
            with self.assertRaisesRegex(action_ref.ReferenceError, "actionReceipts\\[0\\]\\.ok"):
                om._replay_session(accept_sealer.session_dir, accept_sealer.manifest_seal,
                                   label="omission-mutant-first", program_name="MUTANT:first",
                                   expected_role="mutant", expected_operator=om.FIRST, expected_program=accept_prog,
                                   shipping_provider=prov_id, expected_authority=auth, plan=plan)

if __name__ == "__main__":
    unittest.main()
