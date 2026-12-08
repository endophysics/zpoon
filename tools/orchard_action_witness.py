#!/usr/bin/env python3
"""Check the opt-in orchard_action_witness output without importing native code.

The native report attests to the PCZT inputs before proving and to real Halo2 Item
verification afterwards. This checker independently reads original bytes, computes
sighashes, instances, commitments and RedPallas equations, and binds specific native
controls to those bytes. It neither extracts witnesses nor implements Halo2, Poseidon,
Sinsemilla, GroupHash or full address derivation. Never record the private input JSON.
"""

from __future__ import annotations

import argparse
import json
from hashlib import blake2b, sha256
from pathlib import Path

import orchard_action_reference as action
import zip229_reference
import zip244_reference
from offline_config import strict_json
from v5_cases import parse_v5
from v6_reference import _block, parse_v6

_ROOT = Path(__file__).resolve().parents[1]
_CRATE = _ROOT / "crates/offline-native"
_BRANCH = 0x37A5165B
_SDK = {"version": "0.16.0", "crateChecksum": "4ae7ceb7b5387bd76cf3c0712f57708795c925cecf097036cedb60b5c3706e8f"}
_SCOPE = ("Zebra raw transaction parsing, shielded sighash and NU6.3 Halo2 Item "
          "(aggregate proof, all spend signatures and binding signature); not block acceptance or historical provider qualification")
_OPERATION = "build_for_pczt/finalize_io/sign/create_proof/extract/apply_binding_signature"
# Compressed value-commitment randomness and spend-authorizing generators,
# respectively. The affine literals are published in Orchard 0.16.0's
# constants/fixed_bases/{value_commit_r,spend_auth_g}.rs.
_R = action._point(bytes.fromhex("915a3c8868c6c30e2f8090ee45d76e4048208dea5b23664fbb09a40f5544f407"), "R")
_G = action._point(bytes.fromhex("63c975b884721a8d0ca1707be30c7f0c5f445f3e7c188d3b06d6f128b32355b7"), "G")
# Canonical JSON SHA-256 of {bindingScalar, orderedWitnesses} pins even the
# auxiliary fields for which this checker does not implement the primitive.
_FIXTURES = (
    ("orchard-v5", "orchard", 5, 3, 0x58, 0, 1,
     "d1ccb067f892693d77746251cb59a04c56ba57bd60422881f23e6549d2f45160",
     "04cb0cfd053e639990dcbf73d053bbc207826287adf68c197bf207ce16d39688"),
    ("ironwood-v6", "ironwood", 6, 7, 0x59, 1, 0,
     "0d9d43468d9bfe8d5320e0a0fbfba3015a5c040a4eec6ba94ce741e0105ef49a",
     "7ee5da68733c7b76bfc04f7ddb7ea114b46fccbf123d684084d5d2c46fab7833"),
    ("ironwood-output-only", "ironwood", 6, 6, 0x59, None, 1,
     "09ffedff1394fa8c637349f91f581b94cc29ba4200b39d29f87f1ed16690924b",
     "1bb06778a2b4e5da279abc7e3f9b95159d2730d8ba4d23ee26199874d70399bf"),
)
_SPEND_CASES = ("wrong-spend-signature", "wrong-spend-signature-1")
_CONTROLS = ("original", *_SPEND_CASES, "wrong-binding-signature", "wrong-anchor", "wrong-message")
REQUIRED_CASES = tuple(f"{fixture[0]}/{control}" for fixture in _FIXTURES for control in _CONTROLS)
REQUIRED_FIXTURES = tuple(fixture[0] for fixture in _FIXTURES)
REQUIRED_OMISSION_CASES = (
    "first-only", "last-omitted", "deduplicate-shared-message", "duplicate-ordinal",
    "dummy-filtered", "spend-disabled-filtered",
)
_RETAINED = (
    (420, 0, "33b3f6e8ea20de9817c8eb839060be17e2a8d8bd52421e06b4db04dbe631c9ff", True, (("ironwood", 1),)),
    (424, 1, "2a620505b86d0f805c9a51d3688c31b0fa9b9e6d11b43d7eaf17e1996da957dc", False,
     (("orchard", 2), ("ironwood", 1))),
)
REQUIRED_RETAINED_CASES = tuple(
    f"retained/nu63-h{height}-tx{index}/{pool}/{label}"
    for height, index, _, _, pools in _RETAINED for pool, count in pools for label in _SPEND_CASES[:count])
_SIGNING = {"target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": []}


def _require(condition, label: str) -> None:
    if not condition:
        raise ValueError(f"known Action witness: {label}")


def _bytes(encoded, size: int, role: str) -> bytes:
    _require(type(encoded) is str and len(encoded) == 2 * size, role)
    raw = bytes.fromhex(encoded)
    _require(raw.hex() == encoded, role)
    return raw


def _int(raw: bytes) -> int:
    return int.from_bytes(raw, "little")


def _scalar(encoded: str, role: str) -> int:
    scalar = _int(_bytes(encoded, 32, role))
    _require(scalar < action.PALLAS_R, role)
    return scalar


def _prf(key: bytes, tag: int, *fields: bytes) -> int:
    return _int(blake2b(key + bytes([tag]) + b"".join(fields), person=b"Zcash_ExpandSeed").digest())


def _fixture_fvk(seed: int) -> str:
    sk = bytes([seed + 1]) * 32
    ak = action._scale(_G, _prf(sk, 6) % action.PALLAS_R)
    return (action._field_hex(ak[0]) + action._field_hex(_prf(sk, 7) % action.PALLAS_Q)
            + action._field_hex(_prf(sk, 8) % action.PALLAS_R))


def _redpallas(key: str, base: action.Point, message: str, signature: str) -> bool:
    vk = _bytes(key, 32, "RedPallas key")
    sig = _bytes(signature, 64, "RedPallas signature")
    point = action._point(vk, "RedPallas key", identity=True)
    nonce = action._point(sig[:32], "RedPallas R", identity=True)
    s = _scalar(sig[32:].hex(), "RedPallas S")
    challenge = _int(blake2b(sig[:32] + vk + bytes.fromhex(message), person=b"Zcash_RedPallasH").digest()) % action.PALLAS_R
    return action._scale(base, s) == action._addition(nonce, action._scale(point, challenge))


def _source(raw: bytes, version: int, pool: str):
    parser, digest = (parse_v5, zip244_reference) if version == 5 else (parse_v6, zip229_reference)
    view = parser(raw, 0, len(raw))
    _require(view["stop"] == len(raw) and view["branchId"]["value"] == _BRANCH,
             f"{pool} original source extent and branch")
    _require(not (view["transparent"]["inputs"] or view["transparent"]["outputs"]
                  or view["sapling"]["spends"] or view["sapling"]["outputs"]), "unexpected effects")
    if version == 6:
        _require(not view["orchard"]["actions"], "fixture's unselected pool must be absent")
    tx = digest.parse(raw, 0, len(raw))
    message = digest.signature_tree(tx, _SIGNING)["digest"]
    component = view[pool]
    expected = action._component(component, {"txIndex": 0}, pool, version,
                                 action._Policy(_BRANCH, "postNu63", False, 21_000_000 * 10**8),
                                 message, False, [0, len(raw)])
    return component, expected


def _note(note: dict, version: str) -> tuple[int, bytes, bytes]:
    _require(set(note) == {"version", "recipient", "value", "rho", "rseed", "derived"}, "note fields")
    value = note["value"]
    _require(type(value) is int and 0 <= value < 2**64 and note["version"] == version, "note value/version")
    rho = _bytes(note["rho"], 32, "rho")
    action._base(rho, "rho")
    seed = _bytes(note["rseed"], 32, "rseed")
    derived = note["derived"]
    _require(set(derived) == {"gd", "pkd", "psi", "rcm", "cm"}, "derived note fields")
    gd = _bytes(derived["gd"], 32, "gd")
    pkd = _bytes(derived["pkd"], 32, "pkd")
    action._point(gd, "gd")
    action._point(pkd, "pkd")
    _require(_bytes(note["recipient"], 43, "recipient")[11:] == pkd, "recipient pkd")
    psi = (_prf(seed, 9, rho) % action.PALLAS_Q).to_bytes(32, "little")
    _require(derived["psi"] == psi.hex(), "note psi")
    rcm = _prf(seed, 5, rho) if version == "V2" else _prf(seed, 11, gd, pkd, value.to_bytes(8, "little"), rho, psi)
    _require(_scalar(derived["rcm"], "rcm") == rcm % action.PALLAS_R, "note rcm")
    action._point(_bytes(derived["cm"], 32, "cm"), "cm", identity=True)
    return value, gd, pkd


def _witness(w: dict, public: dict, seed: int, version: int, real: bool, output_value: int) -> tuple[int, int]:
    _require(set(w) == {"ak", "alpha", "fvk", "newNote", "nk", "oldNote", "path", "position", "rcv", "rivk", "scope"}, "Action witness fields")
    path, pos = w["path"], w["position"]
    _require(type(path) is list and len(path) == 32 and type(pos) is int and 0 <= pos < 2**32, "path shape")
    for value in path:
        action._base(_bytes(value, 32, "path row"), "path row")
    fvk = _bytes(w["fvk"], 96, "FVK")
    ak, nk, rivk = fvk[:32], fvk[32:64], fvk[64:]
    _require(w["ak"] == ak.hex() and w["nk"] == nk.hex(), "FVK fields")
    action._base(nk, "nk")
    _require(_int(rivk) < action.PALLAS_R and w["scope"] in {"External", "Internal"}, "FVK scope/randomness")
    scoped = _int(rivk) if w["scope"] == "External" else _prf(rivk, 0x83, ak, nk) % action.PALLAS_R
    _require(_scalar(w["rivk"], "rivk") == scoped, "scoped FVK randomness")
    if real or (version == 5 and output_value):
        _require(w["fvk"] == _fixture_fvk(seed) and w["scope"] == "External", "deterministic wallet-owned spend")
    reflected = action._addition(action._point(ak, "ak"), action._scale(_G, _scalar(w["alpha"], "alpha")))
    _require(action._point_hex(reflected) == public["rk"], "rk = ak + [alpha]G")
    note_version = "V2" if version == 5 else "V3"
    old = _note(w["oldNote"], note_version)
    new = _note(w["newNote"], note_version)
    _require(old[0] == (71_000 if real else 0) and new[0] == output_value, "fixture hidden flows")
    if real:
        _require(pos == 0 and w["oldNote"]["rho"] == action._field_hex(19)
                 and w["oldNote"]["rseed"] == (bytes([seed + 2]) * 32).hex(), "seeded real leaf")
    if version == 5:
        _require(old[1:] == new[1:], "restricted receivers (including zero-valued halves)")
    _require(w["newNote"]["rho"] == public["nullifier"], "new rho = old nullifier")
    cm = action._point(bytes.fromhex(w["newNote"]["derived"]["cm"]), "new cm", identity=True)
    _require(action._field_hex(0 if cm is None else cm[0]) == public["cmx"], "output commitment extraction")
    rcv = _scalar(w["rcv"], "rcv")
    net = old[0] - new[0]
    cv = action._addition(action._scale(action.VALUE_BASE, net), action._scale(_R, rcv))
    _require(action._point_hex(cv) == public["cv"], "value commitment opening")
    return net, rcv


def _spend_controls(raw, component, observation, version, read_candidate):
    digest = observation["sighash"]
    _require(_redpallas(observation["bindingKey"], _R, digest, observation["bindingSignature"]),
             "original binding signature")
    controls = []
    rows = observation["actions"]
    _require(len({row["rk"] for row in rows}) == len(rows)
             and len({row["signature"] for row in rows}) == len(rows), "distinct ordered keys and signatures")
    reference = zip244_reference if version == 5 else zip229_reference
    txid = reference.txid_tree(reference.parse(raw, 0, len(raw)))["digest"]
    for ordinal, row in enumerate(rows):
        label = _SPEND_CASES[ordinal]
        _require(_redpallas(row["rk"], _G, digest, row["signature"]), "original spend signature")
        start, stop = component["actions"][ordinal]["spendAuthSig"]["location"]
        _require(stop - start == 64 and raw[start:stop].hex() == row["signature"], f"{label} source slot")
        offset = start + 32
        changed = bytearray(raw)
        changed[offset] ^= 1
        changed = bytes(changed)
        candidate = read_candidate(changed)
        changed_signature = changed[start:stop].hex()
        # Exact observation equality, not just digest equality: the proof, binding data,
        # all public instances, keys, and every other source signature stay unchanged.
        changed_rows = list(rows)
        changed_rows[ordinal] = {**row, "signature": changed_signature}
        action._strict(candidate, {**observation, "actions": changed_rows}, label, "single-slot-source")
        _require(reference.txid_tree(reference.parse(changed, 0, len(changed)))["digest"] == txid, f"{label} txid")
        verified_spends = [item["ordinal"] for item in changed_rows
                           if _redpallas(item["rk"], _G, digest, item["signature"])]
        _require(verified_spends == [item["ordinal"] for item in rows if item["ordinal"] != ordinal], label)
        controls.append({
            "case": label, "rawSha256": sha256(changed).hexdigest(), "digest": digest,
            "offset": offset, "xor": 1, "itemAccepted": False, "directRejected": "spend-authorization",
            "ordinal": ordinal, "txid": txid, "rk": row["rk"], "originalSignature": row["signature"],
            "changedSignature": changed_signature, "proofVerified": True, "bindingVerified": True,
            "verifiedSpends": verified_spends, "healthyRetry": True,
        })
    return controls


def _expected_controls(raw, component, expected, version, pool):
    observation = expected.observation
    raw_hash = sha256(raw).hexdigest()
    digest = observation["sighash"]
    controls = [{"case": "original", "rawSha256": raw_hash, "digest": digest, "itemAccepted": True}]
    controls.extend(_spend_controls(raw, component, observation, version,
                                    lambda changed: _source(changed, version, pool)[1].observation))
    for label, field, within, stage in (
        ("wrong-binding-signature", component["bindingSig"], 32, "binding-authorization"),
        ("wrong-anchor", component["anchor"], 0, "aggregate-proof"),
    ):
        offset = field["location"][0] + within
        changed = bytearray(raw)
        changed[offset] ^= 1
        changed = bytes(changed)
        _, other = _source(changed, version, pool)
        changed_observation = other.observation
        new_digest = changed_observation["sighash"]
        _require(changed_observation["proof"] == observation["proof"], f"{label} original proof")
        if label == "wrong-anchor":
            _require((new_digest != digest) == (version == 5), "V5/V6 anchor digest policy")
            _require(all(a["instance"][0] != b["instance"][0] and a["instance"][1:] == b["instance"][1:]
                         for a, b in zip(observation["actions"], changed_observation["actions"], strict=True)),
                     "reanchoring changes only the anchor instance row")
        else:
            _require(new_digest == digest and not _redpallas(observation["bindingKey"], _R, digest,
                                                           changed_observation["bindingSignature"]), label)
        controls.append({"case": label, "rawSha256": sha256(changed).hexdigest(), "digest": new_digest,
                         "offset": offset, "xor": 1, "itemAccepted": False, "directRejected": stage})
    wrong_message = bytearray.fromhex(digest)
    wrong_message[0] ^= 1
    _require(not _redpallas(observation["bindingKey"], _R, wrong_message.hex(), observation["bindingSignature"]),
             "binding signature distinguished wrong message")
    controls.append({"case": "wrong-message", "rawSha256": raw_hash, "digest": wrong_message.hex(),
                     "itemAccepted": False, "directRejected": "binding-authorization"})
    return controls


def _retained_source(raw, index, coinbase, pools):
    view = parse_v6(raw, 0, len(raw))
    _require(view["stop"] == len(raw) and view["branchId"]["value"] == _BRANCH, "retained source branch and framing")
    tx = zip229_reference.parse(raw, 0, len(raw))
    _require((zip229_reference.classification(tx) == "coinbase") == coinbase, "retained coinbase classification")
    _require(tuple((pool, len(view[pool]["actions"])) for pool in ("orchard", "ironwood") if view[pool]["actions"])
             == pools, "retained exact pool layout")
    message = zip229_reference.signature_tree(tx, _SIGNING)["digest"]
    policy = action._Policy(_BRANCH, "postNu63", False, 21_000_000 * 10**8)
    return view, {pool: action._component(view[pool], {"txIndex": index}, pool, 6, policy, message,
                                          coinbase, [0, len(raw)]).observation for pool, _ in pools}


def _retained_cases(root, corpus):
    """Direct Zebra Item evidence for selected immutable NU6.3 corpus transactions."""
    groups, cases = [], []
    for height, index, block_hash, coinbase, pools in _RETAINED:
        block_bytes = (Path(corpus) / f"blocks/{height:010}.raw").read_bytes()
        _require(sha256(block_bytes).hexdigest() == block_hash, f"retained original block h{height}")
        block, end = _block(block_bytes, 0, len(block_bytes))
        _require(end == len(block_bytes), f"retained original block extent h{height}")
        record = block["transactions"][index]
        _require(record["index"] == index and record["classification"] == "v6", "retained V6 occurrence")
        start, stop = record["location"]
        raw = block_bytes[start:stop]
        view, observations = _retained_source(raw, index, coinbase, pools)
        for pool, _ in pools:
            baseline = observations[pool]

            def candidate(changed):
                _, altered = _retained_source(changed, index, coinbase, pools)
                for other in observations.keys() - {pool}:
                    action._strict(altered[other], observations[other], other, "single-slot-sibling")
                return altered[pool]

            group = {"height": height, "transactionIndex": index, "pool": pool, "blockSha256": block_hash,
                     "transactionSha256": sha256(raw).hexdigest(), "flags": baseline["flags"],
                     "balance": baseline["balance"], "baselineAccepted": True,
                     "controls": _spend_controls(raw, view[pool], baseline, 6, candidate)}
            groups.append(group)
            for control in group["controls"]:
                cases.append({**control, "case": f"retained/nu63-h{height}-tx{index}/{pool}/{control['case']}",
                              **{k: v for k, v in group.items() if k != "controls"},
                              "coinbase": coinbase, "tier": "retained-direct-zebra-item",
                              "otherPools": [other for other in observations if other != pool]})
    received = strict_json((root / "retained-controls.json").read_bytes(), "retained-controls")
    action._strict(received, groups, "retained-controls", "witness-native-controls")
    _require(tuple(c["case"] for c in cases) == REQUIRED_RETAINED_CASES, "retained case inventory")
    return cases


def _check_controls(received, expected, name):
    action._strict(received, expected, f"{name}.nativeControls", "witness-native-controls")


def _omission_controls(inventory):
    """Challenge the evidence consumer only; no altered verifier or acceptance path."""
    first, last = _SPEND_CASES
    challenges = (
        ("first-only", "orchard-v5", lambda rows: [r for r in rows if r["case"] not in _SPEND_CASES[1:]]),
        ("last-omitted", "ironwood-v6", lambda rows: [r for r in rows if r["case"] != last]),
        ("deduplicate-shared-message", "orchard-v5",
         lambda rows: list({(r["digest"], "spend" if "ordinal" in r else r["case"]): r for r in rows}.values())),
        ("duplicate-ordinal", "orchard-v5", lambda rows: [rows[1] if r["case"] == last else r for r in rows]),
        ("dummy-filtered", "ironwood-v6", lambda rows: [r for r in rows if r["case"] != first]),
        ("spend-disabled-filtered", "ironwood-output-only",
         lambda rows: [r for r in rows if r["case"] not in _SPEND_CASES]),
    )
    observed = []
    for case, name, mutate in challenges:
        rows = inventory[name]
        try:
            _check_controls(mutate(rows), rows, name)
        except action.ReferenceError:
            observed.append({"case": case, "fixture": name, "tier": "evidence-consumer", "rejected": True})
        else:
            raise ValueError(f"omission control accepted: {case}")
    _require(tuple(r["case"] for r in observed) == REQUIRED_OMISSION_CASES, "omission inventory")
    return observed

def run(directory: Path | str, retained_corpus: Path | str | None = None) -> dict:
    """Check one complete freshly generated fixture directory and return public evidence only."""
    root = Path(directory)
    _require(root.stat().st_mode & 0o077 == 0, "private fixture directory permissions")
    cases = []
    inventory = {}
    lock_hash = sha256((_CRATE / "Cargo.lock").read_bytes()).hexdigest()
    generator_hash = sha256((_CRATE / "examples/orchard_action_witness.rs").read_bytes()).hexdigest()
    for name, pool, version, flags, seed, real, change, pinned_raw, pinned_witness in _FIXTURES:
        raw = (root / f"{name}.bin").read_bytes()
        witness_file = root / f"{name}.witness.json"
        _require(witness_file.stat().st_mode & 0o077 == 0, f"{name} private witness permissions")
        report = strict_json(witness_file.read_bytes(), name)
        raw_hash = sha256(raw).hexdigest()
        _require(raw_hash == pinned_raw, f"{name} deterministic original")
        output_only = real is None
        balance = -18 if output_only else 0
        component, expected = _source(raw, version, pool)
        public = expected.observation
        _require(public["flags"] == flags and public["balance"] == balance and len(public["actions"]) == 2, name)
        provenance = {
            "format": "orchard-action-known-generation-v1", "operation": _OPERATION, "verificationScope": _SCOPE,
            "orchard": _SDK, "cargoLockSha256": lock_hash, "generatorSha256": generator_hash,
            "circuit": "PostNu6_3", "instanceArity": 10, "pool": pool, "transactionVersion": version,
            "branchId": _BRANCH, "transactionFile": f"{name}.bin", "transactionSha256": raw_hash,
            "previousOutputs": [], "shieldedDigest": public["sighash"], "anchor": public["anchor"],
            "flags": flags, "valueBalance": balance, "proof": public["proof"],
            "bindingSignature": public["bindingSignature"], "bindingValidatingKey": public["bindingKey"],
            "realSpendOrdinal": real, "changeOutputOrdinal": change,
        }
        _require(set(report) == set(provenance) | {"bindingScalar", "orderedActions", "nativeControls"}, f"{name} exact report fields")
        action._strict({key: report[key] for key in provenance}, provenance, name, "witness-provenance")
        net = randomness = 0
        for row, fields, received in zip(public["actions"], component["actions"], report["orderedActions"], strict=True):
            ordinal = row["ordinal"]
            projected = {key: row[key] for key in ("ordinal", "cv", "nullifier", "rk", "cmx")}
            projected.update(epk=row["ephemeralKey"], spendAuthSig=row["signature"],
                             encCiphertext=fields["encryptedCiphertext"]["wireHex"],
                             outCiphertext=fields["outCiphertext"]["wireHex"])
            _require(set(received) == set(projected) | {"witness"}, "ordered Action fields")
            action._strict({key: received[key] for key in projected}, projected, name, "witness-action-source")
            output_value = (7 if ordinal == change else 11) if output_only else (71_000 if ordinal == change else 0)
            delta, rcv = _witness(received["witness"], row, seed, version, ordinal == real, output_value)
            net += delta
            randomness += rcv
        randomness %= action.PALLAS_R
        _require(net == public["balance"] and randomness == _scalar(report["bindingScalar"], "binding scalar")
                 and action._point_hex(action._scale(_R, randomness)) == public["bindingKey"], "binding scalar/key linkage")
        retained = {"bindingScalar": report["bindingScalar"],
                    "orderedWitnesses": [row["witness"] for row in report["orderedActions"]]}
        retained_hash = sha256(json.dumps(retained, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        _require(retained_hash == pinned_witness, f"{name} exact retained witness identity")
        native = _expected_controls(raw, component, expected, version, pool)
        _check_controls(report["nativeControls"], native, name)
        inventory[name] = native
        for control in native:
            cases.append({**control, "case": f"{name}/{control['case']}", "pool": pool, "version": version})
            if "ordinal" in control:
                cases[-1].update(dummy=control["ordinal"] != real, spendEnabled=bool(flags & 1))
        cases[-len(native)].update(
            instanceRows=[row["instance"] for row in public["actions"]],
            bindingKey=public["bindingKey"],
            proofSha256=sha256(bytes.fromhex(public["proof"])).hexdigest(),
            retainedWitnessSha256=retained_hash,
        )
    _require(tuple(case["case"] for case in cases) == REQUIRED_CASES, "required case inventory")
    return {"scope": _SCOPE, "operation": _OPERATION, "cargoLockSha256": lock_hash,
            "generatorSha256": generator_hash, "orchard": _SDK, "cases": cases,
            "omissionControls": _omission_controls(inventory),
            "retainedCases": _retained_cases(root, retained_corpus) if retained_corpus is not None else []}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture_directory", type=Path)
    parser.add_argument("--retained", type=Path, help="original provisioned NU6.3 corpus directory")
    args = parser.parse_args()
    print(json.dumps(run(args.fixture_directory, args.retained), indent=2))


if __name__ == "__main__":
    main()
