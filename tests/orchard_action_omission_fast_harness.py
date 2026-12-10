#!/usr/bin/env python3
"""Exercise omission execution and replay in-process with simulated builds and verdicts."""
from __future__ import annotations

from contextlib import ExitStack, contextmanager
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import orchard_action_omission as om
import orchard_action_reference as action_ref
from observations import canonical_hash, identity
from orchard_action_context import _encoded
from orchard_action_prepared import DIRECT_IDS, _Candidate, _candidate
from v6_reference import source_block
import zip229_reference
import zip244_reference

_PROFILE = (ROOT / "profiles/configured-regtest-nu63.json").read_bytes()
_PROFILE_SHA = sha256(_PROFILE).hexdigest()
_G = bytes.fromhex("6743f93a6ebda72a8c7c5a2b7fa304fe32b29b4f706aa8f7420f3d8e7a59702f")
_TWO_G = bytes.fromhex("2e531e1c54c621a99f89eacdf16cce625469d4b49e076f92ab82c33801315b25")
_Q = action_ref.PALLAS_Q


def _le(val: int) -> bytes:
    return val.to_bytes(32, "little")


def _action_wire(nullifier_val: int, sig_byte: int, cv=_G) -> bytes:
    return cv + _le(nullifier_val) + _G + _le(_Q - 1) + _TWO_G + bytes(660)


def _component_wire(rows, *, flags=3, balance=0, anchor=_le(2), tag=1) -> bytes:
    size = 2720 + 2272 * len(rows)
    return (bytes((len(rows),)) + b"".join(rows) + bytes((flags,))
            + balance.to_bytes(8, "little", signed=True) + anchor
            + b"\xfd" + size.to_bytes(2, "little")
            + bytes((tag + 1,)) * size
            + b"".join(bytes((tag + 10 + i,)) * 64 for i in range(len(rows)))
            + bytes((tag + 20,)) * 64)


def _tx_wire(version: int, height: int, orchard=b"\0", ironwood=b"\0") -> bytes:
    front = bytes((version, 0, 0, 128)) + bytes.fromhex("0a27a726" if version == 5 else "98b684d8")
    front += (0x37A5165B).to_bytes(4, "little") + bytes(4) + height.to_bytes(4, "little")
    return front + b"\0\0\0\0" + orchard + (ironwood if version == 6 else b"")


def _build_synthetic_trials():
    """Construct minimal valid-framed blocks matching all 10 DIRECT_IDS slots."""
    v5_tx = _tx_wire(5, 422, _component_wire([_action_wire(2, 11), _action_wire(3, 12, cv=_TWO_G)], tag=1))
    v6_tx = _tx_wire(6, 422, ironwood=_component_wire([_action_wire(4, 13), _action_wire(5, 14, cv=_TWO_G)], flags=7, tag=2))
    v6_out_tx = _tx_wire(6, 422, ironwood=_component_wire([_action_wire(6, 15), _action_wire(7, 16, cv=_TWO_G)], flags=6, balance=-18, tag=3))
    h420_tx = _tx_wire(6, 420, ironwood=_component_wire([_action_wire(8, 17)], flags=6, balance=-10, tag=4))
    h424_tx = _tx_wire(6, 424,
                       orchard=_component_wire([_action_wire(9, 18), _action_wire(10, 19, cv=_TWO_G)], tag=5),
                       ironwood=_component_wire([_action_wire(11, 20)], flags=7, balance=-1, tag=6))

    groups = {
        "orchard-v5": (source_block([_tx_wire(5, 422), v5_tx]), 422, 1, "orchard", 0),
        "ironwood-v6": (source_block([_tx_wire(6, 422), v6_tx]), 422, 1, "ironwood", 0),
        "ironwood-output-only": (source_block([_tx_wire(6, 422), v6_out_tx]), 422, 1, "ironwood", 0),
        "retained/nu63-h420-tx0/ironwood": (source_block([h420_tx]), 420, 0, "ironwood", 0),
        "retained/nu63-h424-tx1/orchard": (source_block([_tx_wire(6, 424), h424_tx]), 424, 1, "orchard", 0),
        "retained/nu63-h424-tx1/ironwood": (source_block([_tx_wire(6, 424), h424_tx]), 424, 1, "ironwood", 1),
    }

    originals = {}
    for gname, (raw, height, tx_idx, pool, target) in groups.items():
        bundles = action_ref.read_block(raw, profile_bytes=_PROFILE, height=height, previous_outputs={})
        jobs = [{**b.job, "history": None, "saplingFrontier": "", "sproutAnchorTrees": [], "sproutFrontier": ""}
                for b in bundles]
        originals[gname] = (_Candidate(raw, bundles, jobs), height, tx_idx, pool, target)

    trials = []
    report_cases = []
    for name in DIRECT_IDS:
        gname, suffix = name.rsplit("/", 1)
        ordinal = 1 if suffix.endswith("-1") else 0
        orig, height, tx_idx, pool, target = originals[gname]
        b = orig.bundles[target]
        obs = b.observation
        spans = b.source_spans
        tx_start, tx_stop = spans["transaction"]
        sig_start, _ = spans["actions"][ordinal]["signature"]
        offset = sig_start + 32
        neg_raw = orig.raw[:offset] + bytes([orig.raw[offset] ^ 1]) + orig.raw[offset + 1:]
        neg_bundles = action_ref.read_block(neg_raw, profile_bytes=_PROFILE, height=height, previous_outputs={})
        neg_jobs = [{**nb.job, "history": None, "saplingFrontier": "", "sproutAnchorTrees": [], "sproutFrontier": ""}
                    for nb in neg_bundles]
        neg = _Candidate(neg_raw, neg_bundles, neg_jobs)
        txid = (zip244_reference if obs["format"] == 5 else zip229_reference).txid_tree(
            (zip244_reference if obs["format"] == 5 else zip229_reference).parse(orig.raw, tx_start, tx_stop)
        )["digest"]
        facts = {
            "id": f"prepared/{name}",
            "directCase": name,
            "pool": pool,
            "ordinal": ordinal,
            "height": height,
            "format": obs["format"],
            "transactionIndex": tx_idx,
            "source": {
                "originalBlockSha256": orig.jobs[target]["rawSha256"],
                "negativeBlockSha256": neg.jobs[target]["rawSha256"],
                "originalTransactionSha256": sha256(orig.raw[tx_start:tx_stop]).hexdigest(),
                "negativeTransactionSha256": sha256(neg_raw[tx_start:tx_stop]).hexdigest(),
                "transactionSpan": [tx_start, tx_stop],
                "txid": txid,
            },
            "independent": {
                "proofVerified": True,
                "bindingVerified": True,
                "witnessExecutableSha256": "w" * 64,
                "negativeSignature": neg.bundles[target].observation["actions"][ordinal]["signature"],
                "message": obs["sighash"],
            },
        }
        trials.append((facts, orig, neg, target))
        report_cases.append({"case": name, "ordinal": ordinal, "pool": pool, "version": obs["format"]})

    # Add direct report metadata for generated wrong-binding-signature and V6 wrong-anchor
    for gname in ("orchard-v5", "ironwood-v6", "ironwood-output-only"):
        orig, height, _, pool, target = originals[gname]
        b = orig.bundles[target]
        spans = b.source_spans
        tx_start, tx_stop = spans["transaction"]
        bs_off = spans["bindingSignature"][0] + 32
        bs_raw = orig.raw[:bs_off] + bytes([orig.raw[bs_off] ^ 1]) + orig.raw[bs_off + 1:]
        report_cases.append({
            "case": f"{gname}/wrong-binding-signature",
            "rawSha256": sha256(bs_raw[tx_start:tx_stop]).hexdigest(),
            "offset": bs_off - tx_start,
            "directRejected": "binding-authorization",
            "itemAccepted": False,
            "digest": b.observation["sighash"],
        })
        if b.observation["format"] == 6:
            a_off = spans["anchor"][0]
            a_raw = orig.raw[:a_off] + bytes([orig.raw[a_off] ^ 1]) + orig.raw[a_off + 1:]
            report_cases.append({
                "case": f"{gname}/wrong-anchor",
                "rawSha256": sha256(a_raw[tx_start:tx_stop]).hexdigest(),
                "offset": a_off - tx_start,
                "directRejected": "aggregate-proof",
                "itemAccepted": False,
                "digest": b.observation["sighash"],
            })

    return trials, report_cases


def _redirects(trials, unchanged_trials, output: Path):
    """Stub registry/authority/mutant/session; capture real JSONL files so real _replay_session runs."""
    log = {"execute": [], "session_starts": []}
    bad_map: dict[str, tuple[str, int | None]] = {}
    for t in [*trials, *unchanged_trials]:
        t_facts, orig, neg, target = (t if isinstance(t, tuple) else (t.facts, t.original, t.negative, t.target))
        kind = t_facts.get("kind", om.KIND_SPEND)
        if kind != om.KIND_POSITIVE:
            bad_map[neg.jobs[target]["rawSha256"]] = (kind, t_facts.get("ordinal"))

    original_signatures = set()
    for _, orig, _, target in trials:
        obs = orig.bundles[target].observation
        original_signatures.add(obs["bindingSignature"])
        for a in obs["actions"]:
            original_signatures.add(a["signature"])

    def fake_redpallas(key, base, message, signature):
        return signature in original_signatures

    def fake_authority(stage, profile_path):
        prefix = stage.runtime / "inputs/corpus/prefix.index.jsonl"
        prov_bin = output / "provider-bin"
        prov_bin.write_bytes(b"PROVIDER")
        prov_bin.chmod(0o755)
        return (
            {"profile": {"sha256": _PROFILE_SHA}, "zebraRevision": "z",
             "executables": {"canopy": identity(prov_bin, executable=True)}},
            prefix,
            identity(prefix),
        )

    def fake_mutant(root, out_dir, operator, commands, artifacts, exec_dir=None):
        prov_dir = out_dir / "provenance" / operator
        prov_dir.mkdir(parents=True, exist_ok=True)
        arts = {}
        for key, fname in (("patchRetained", "dependency.patch"),
                           ("cargoOverlayRetained", "cargo-overlay.toml"),
                           ("privateLockRetained", "Cargo.lock.private"),
                           ("buildLog_stdout", "build-omission-mutant.stdout.log"),
                           ("buildLog_stderr", "build-omission-mutant.stderr.log")):
            p = prov_dir / fname
            p.write_bytes(b"stub-provenance\n")
            art = identity(p)
            artifacts.append(art)
            arts[key] = art
        changes_p = prov_dir / "changes.json"
        changes_p.write_text("{}\n", encoding="utf-8")
        changes_art = identity(changes_p)
        artifacts.append(changes_art)
        tdir = exec_dir if exec_dir is not None else out_dir
        exe = tdir / f"omission-mutant-{operator}"
        exe.write_bytes(f"MUTANT-{operator}".encode())
        exe.chmod(0o755)
        exe_id = identity(exe, executable=True)
        return {
            "declaration": "orchard::bundle::BatchValidator::add_bundle",
            "semanticFault": "f",
            "operator": operator,
            "resolvedDependency": "reg",
            "changes": [{"path": "src/bundle/batch.rs", "before": "0" * 64, "after": "1" * 64}],
            "baselineDependencySha256": "0" * 64,
            "mutantDependencySha256": "1" * 64,
            "consumedCopySha256": "1" * 64,
            "consumedCopyPostBuildSha256": "1" * 64,
            "baselineLock": {"path": "crates/offline-native/Cargo.lock", "bytes": 1, "sha256": "2" * 64},
            "privateLock": {"orchard": {"version": "0.16.0"}, "pathResolvedWithoutRegistry": True,
                            "otherPackagesUnchanged": True, "packageCount": 1},
            "buildCommand": {"binary": "cargo", "packageDir": "crates/offline-native", "flags": []},
            "buildCommandRecord": {"label": "build-omission-mutant", "exitCode": 0, "timedOut": False},
            "compilerArtifacts": {"binary": {"fresh": False}, "dependency": {"fresh": False}},
            "provenanceManifest": changes_art,
            "mutantExecutable": {"name": exe.name, "path": str(exe), "bytes": exe_id["bytes"],
                                 "sha256": exe_id["sha256"], "retainedOnDisk": False},
            **arts,
        }

    # Pre-index all bundles by (rawSha256, kind, txIndex) for quick lookup in fake session.
    bundle_by_key = {}
    block_by_raw = {}
    for _, orig, _, _ in trials:
        block_by_raw[orig.raw] = orig
        for b in orig.bundles:
            bundle_by_key[(b.job["rawSha256"], b.job["kind"], b.job["txIndex"])] = b
    for t in unchanged_trials:
        block_by_raw[t.negative.raw] = t.negative
        for b in t.negative.bundles:
            bundle_by_key[(b.job["rawSha256"], b.job["kind"], b.job["txIndex"])] = b
    for _, _, neg, _ in trials:
        block_by_raw[neg.raw] = neg
        for b in neg.bundles:
            bundle_by_key[(b.job["rawSha256"], b.job["kind"], b.job["txIndex"])] = b

    class _StreamSession:
        def __init__(self, label, argv, req_f, res_f, idx_f, operator_rule):
            self.label = label
            self.argv = argv
            self.req_f = req_f
            self.res_f = res_f
            self.idx_f = idx_f
            self.operator_rule = operator_rule
            self.seq = 0
            self.calls = {}
            self.replies = {}
            self.jobs_submitted = 0
            self.receipts_observed = 0

        def call(self, request):
            cmd = request["command"]
            wire = _encoded(request)
            req_off = self.req_f.tell()
            self.req_f.write(wire)
            self.seq += 1
            self.idx_f.write(_encoded({"direction": "request", "sequence": self.seq, "offset": req_off,
                                       "bytes": len(wire) - 1, "sha256": sha256(wire[:-1]).hexdigest()}))
            if cmd == "hello":
                reply_obj = {"schemaVersion": 2, "outcome": "ok", "profileId": "configured-regtest-nu63",
                             "profileSha256": _PROFILE_SHA, "sourcePin": "z"}
            elif cmd == "project":
                raw = bytes.fromhex(request["rawBlock"])
                cand = block_by_raw[raw]
                job = cand.jobs[0]
                from v6_reference import _block
                blk, _ = _block(raw, 0, len(raw))
                txs = []
                for rec in blk["transactions"]:
                    s, e = rec["location"]
                    cls = rec["classification"]
                    if cls == "v5":
                        h = zip244_reference.txid_tree(zip244_reference.parse(raw, s, e))["digest"]
                        ver = 5
                    elif cls == "v6":
                        h = zip229_reference.txid_tree(zip229_reference.parse(raw, s, e))["digest"]
                        ver = 6
                    else:
                        h, ver = "00" * 32, 1
                    txs.append({"hash": h, "version": ver, "rawSize": e - s})
                reply_obj = {"schemaVersion": 2, "outcome": "ok",
                             "block": {"hash": job["blockHash"], "parentHash": job["parentHash"],
                                       "rawSha256": job["rawSha256"], "rawSize": len(raw), "transactions": txs}}
            elif cmd == "execute":
                receipts = []
                for job in request["jobs"]:
                    b = bundle_by_key[(job["rawSha256"], job["kind"], job["txIndex"])]
                    obs = b.observation
                    info = bad_map.get(job["rawSha256"])
                    is_target = info is not None and (
                        # Target pool matches the bundle that was mutated
                        (info[0] == om.KIND_SPEND and any(
                            a["signature"] not in original_signatures for a in obs["actions"]))
                        or (info[0] == om.KIND_BINDING and obs["bindingSignature"] not in original_signatures)
                        or (info[0] == om.KIND_PROOF and any(
                            job["rawSha256"] == t.negative.jobs[t.target]["rawSha256"]
                            and job["kind"] == t.negative.jobs[t.target]["kind"]
                            for t in unchanged_trials if t.kind == om.KIND_PROOF))
                    )
                    if not is_target:
                        ok = True
                    elif info[0] == om.KIND_SPEND and self.operator_rule is not None:
                        omitted = om._omitted_for(self.operator_rule, len(obs["actions"]))
                        ok = info[1] == omitted
                    else:
                        ok = False
                    receipts.append({
                        "job": job, "ok": ok, "code": "ok" if ok else obs["pool"],
                        "proofs": int(ok), "spendSignatures": len(obs["actions"]) if ok else 0,
                        "bindingSignatures": int(ok), "actionAuthorization": obs,
                    })
                log["execute"].append((len(request["jobs"]), any(not r["ok"] for r in receipts)))
                reply_obj = {"schemaVersion": 2, "outcome": "ok", "receipts": receipts}
            elif cmd == "close":
                reply_obj = {"schemaVersion": 2, "outcome": "closed"}
            else:
                raise AssertionError(cmd)

            res_wire = _encoded(reply_obj)
            res_off = self.res_f.tell()
            self.res_f.write(res_wire)
            self.seq += 1
            self.idx_f.write(_encoded({"direction": "response", "sequence": self.seq, "offset": res_off,
                                       "bytes": len(res_wire) - 1, "sha256": sha256(res_wire[:-1]).hexdigest()}))
            self.calls[cmd] = self.calls.get(cmd, 0) + 1
            self.replies[cmd] = self.replies.get(cmd, 0) + 1
            return reply_obj, {
                "session": self.label, "call": sum(self.calls.values()), "responseFrames": 1,
                "request": {"offset": req_off, "bytes": len(wire), "sha256": sha256(wire).hexdigest()},
                "response": {"offset": res_off, "bytes": len(res_wire), "sha256": sha256(res_wire).hexdigest()},
            }

    @contextmanager
    def fake_session(root, out_dir, label, argv, launches, *, env=None, index=None):
        out_dir.mkdir(parents=True, exist_ok=True)
        log["session_starts"].append(label)
        rule = om.FIRST if "first" in label else (om.FINAL if "final" in label else None)
        paths = {s: out_dir / f"{label}.{s}.raw" for s in ("stdin", "stdout", "stderr")}
        with paths["stdin"].open("xb") as req_f, paths["stdout"].open("xb") as res_f, \
             paths["stderr"].open("xb") as err_f, index.open("xb") as idx_f:
            sess = _StreamSession(label, argv, req_f, res_f, idx_f, rule)
            yield sess
            sess.call({"schemaVersion": 2, "command": "close"})
        launches.append({
            "label": label, "command": argv, "pid": 12345,
            "calls": dict(sess.calls), "replies": dict(sess.replies),
            "jobsSubmitted": sess.jobs_submitted, "receiptsObserved": sess.receipts_observed,
            **{s: identity(p) for s, p in paths.items()},
        })

    stack = ExitStack()
    stack.enter_context(patch.dict("os.environ", {"ZPOON_QUALIFICATION_JOBS": "1"}))
    stack.enter_context(patch.object(om, "_redpallas", fake_redpallas))
    stack.enter_context(patch.object(om, "_authority", fake_authority))
    stack.enter_context(patch.object(om, "_mutant", fake_mutant))
    stack.enter_context(patch.object(om, "_session", fake_session))
    return stack, log


def main() -> int:
    assert om._classify(om.MUTANT, True, "ok", "orchard", 0, 0) == om.OMITTED_TIER
    assert om._classify(om.MUTANT, False, "orchard", "orchard", 1, 0) == om.RETAINED_TIER
    assert om._classify(om.MUTANT, True, "ok", "orchard", 1, 1) == om.OMITTED_TIER
    assert om._classify(om.MUTANT, False, "ironwood", "ironwood", 0, 1) == om.RETAINED_TIER
    assert om._classify(om.MUTANT, False, "orchard", "orchard", None, 0, kind=om.KIND_PROOF) == om.PROOF_TIER
    assert om._classify(om.MUTANT, False, "ironwood", "ironwood", None, 0, kind=om.KIND_BINDING) == om.BINDING_TIER
    assert om._classify(om.MUTANT, True, "ok", "orchard", None, 0, kind=om.KIND_POSITIVE) == om.POSITIVE_TIER
    print("classifier OK")

    trials, report_cases = _build_synthetic_trials()
    report = {"cases": report_cases, "retainedCases": [], "omissionControls": [{"case": "stub"}], "generatorSha256": "g"}

    with tempfile.TemporaryDirectory() as work:
        output = Path(work)
        stage = SimpleNamespace(runtime=output / "stage", corpus=output / "corpus",
                                observation={"toolchains": {"cargo": "stub"}})
        (stage.runtime / "inputs/corpus").mkdir(parents=True)
        (stage.runtime / "inputs/corpus/prefix.index.jsonl").write_text("pf\n", encoding="utf-8")
        profile_path = output / "profile.json"
        profile_path.write_bytes(_PROFILE)

        # Build the full trial catalog once using fake_redpallas so _redirects knows every negative block.
        orig_sigs = set()
        for _, orig, _, target in trials:
            obs = orig.bundles[target].observation
            orig_sigs.add(obs["bindingSignature"])
            for a in obs["actions"]:
                orig_sigs.add(a["signature"])

        with patch.object(om, "_redpallas", lambda k, b, m, sig: sig in orig_sigs):
            captured = SimpleNamespace(
                output=output / "prepared",
                invocation={
                    "provider": {"sha256": sha256(b"PROVIDER").hexdigest(), "bytes": 8},
                    "profileId": "configured-regtest-nu63", "profileSha256": _PROFILE_SHA,
                    "prefixSha256": "pf", "contractSha256": "c", "sourceSha256": "s",
                    "zebraRevision": "z", "cargoLockSha256": "l", "witnessSourceSha256": "w",
                },
                report=report,
                trials=trials,
            )
            _, unchanged_trials = om._build_trial_catalog(captured, _PROFILE)

        stack, log = _redirects(trials, unchanged_trials, output)
        with stack:
            families, cases, artifacts_out = om.run(
                output, output, captured, stage, profile_path, [])
        rows = cases[0]["cases"]
        accounting = cases[0]["executionAccounting"]

    assert accounting["nativeProviderStarts"] == 3, accounting
    assert accounting["logicalCases"] == len(rows)
    assert all(accounting["tiers"][t] > 0 for t in om.TIERS), accounting["tiers"]
    mixed_rows = [r for r in rows if r["multiPool"]]
    assert mixed_rows and all(r["siblingPools"] is not None for r in mixed_rows)
    print(json.dumps({"families": families, "tiers": accounting["tiers"],
                      "sessions": accounting["nativeProviderStarts"],
                      "executes": accounting["nativeExecuteRequests"]}, sort_keys=True))
    print("LOCAL HARNESS PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
