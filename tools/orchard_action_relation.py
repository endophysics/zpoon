"""Finite authentic ActionRelation qualification, not a proof-system verifier.

Request construction follows the pinned protocol (actionstatement, merklepath,
orchardmerklecrh, concreteorchardnotecommit, orchardkeycomponents and concreteprfs).
The pinned native example evaluates only GroupHash, Sinsemilla and Poseidon;
source instances and the Pallas group equations are independently evaluated in
Python. A refusal of a selected canonical Merkle walk does not rule out other
representations allowed by the proposition. No replay or witness data is retained.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterable
from copy import deepcopy
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import subprocess

import orchard_action_reference as reference
import orchard_action_witness as fixture
from observations import canonical_hash, identity
from offline_config import strict_json

POSITIVE_IDS = ("orchard-v5", "ironwood-v6", "ironwood-output-only")
AUTHENTIC = "action-replay-authentic"
MUTATION_ID = "action-replay-nullifier-domain-mutation"
_CLAUSES = {
    "action-replay-old-note": "oldNoteCommitmentIntegrity",
    "action-replay-merkle-path": "merklePathValidity",
    "action-replay-value-commitment": "valueCommitmentIntegrity",
    "action-replay-nullifier": "nullifierIntegrity",
    "action-replay-spend-authority": "spendAuthority",
    "action-replay-receiver": "diversifiedAddressIntegrity",
    "action-replay-new-note": "newNoteCommitmentIntegrity",
    "action-replay-enable-spend": "enableSpendCondition",
    "action-replay-enable-output": "enableOutputCondition",
    "action-replay-cross-address": "crossAddressCondition",
}
_CONTROLS = tuple(f"action-replay-{name}" for name in (
    "missing", "duplicate", "inconsistent", "unexpected", "exception-substitution",
))
CASE_IDS = (*POSITIVE_IDS, *_CLAUSES, *_CONTROLS)
FAMILIES = frozenset((AUTHENTIC, *_CLAUSES, *_CONTROLS))

Key = tuple[str, ...]
Q, R = reference.PALLAS_Q, reference.PALLAS_R
_LE32 = re.compile(r"[0-9a-f]{64}")
_BASE_KEYS = (("groupHash", "z.cash:Orchard-cv", "v"), ("groupHash", "z.cash:Orchard-cv", "r"),
              ("groupHash", "z.cash:Orchard", "G"))
_NULLIFIER_BASE = ("groupHash", "z.cash:Orchard", "K")
_MUTANT_BASE = ("groupHash", "z.cash:Orchard-mutation", "K")
_NATIVE_OPS = frozenset(("groupHash", "sinsemillaCommit", "sinsemillaHashToPoint", "poseidon"))
_GROUP_OPS = frozenset(("add", "scale", "neg"))
_TRACE = b"action-replay-request:"
_STATEMENT = "lean/Zcash/Pools/Orchard/Statement"
_REPLAY_FILE = "Tests/OrchardActionReplay.lean"
_PROTOCOL = "atlas/source/zcash-zips-source/protocol/protocol.tex"
_CRATE = "crates/offline-native"


class ReplayError(ValueError):
    """Only fixed categories and hashes may leave the private process boundary."""


def _require(condition, label: str) -> None:
    if not condition:
        raise ReplayError(label)


def _digest(raw: bytes) -> str:
    return sha256(raw).hexdigest()


def _parse(data: bytes, role: str):
    try:
        return strict_json(data, role)
    except (ValueError, RecursionError):
        raise ReplayError(f"{role}: malformed JSON ({_digest(data)})") from None


def _le_bytes(encoded: str) -> bytes:
    _require(type(encoded) is str and _LE32.fullmatch(encoded), "noncanonical LE32 string")
    return bytes.fromhex(encoded)


def _le(encoded: str, limit: int = 2**256) -> int:
    value = int.from_bytes(_le_bytes(encoded), "little")
    _require(value < limit, "noncanonical LE32 value")
    return value


def _point(encoded: str, *, identity: bool = True) -> reference.Point:
    return reference._point(_le_bytes(encoded), "Action replay point", identity=identity)


def _affine(point: reference.Point) -> list[str]:
    return [reference._field_hex(x) for x in (point or (0, 0))]


def _coordinates(affine: list[str]) -> reference.Point:
    # These are internal normalized coordinates from the checked source, not a
    # second decoder for arbitrary witness or replay JSON.
    x, y = affine
    coords = _le(x, Q), _le(y, Q)
    return coords if coords != (0, 0) else None


def _compressed(affine: list[str]) -> str:
    return reference._point_hex(_coordinates(affine))


def _extract(encoded: str) -> int:
    return _le(encoded) % 2**255


def _bits(value: int, width: int) -> str:
    return f"{value:0{width}b}"[::-1]


def _no_core() -> None:
    # Lean is deliberately run with abort-on-panic; never write a core containing
    # the fixture. The single-threaded qualification caller uses private pipes.
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def _process(command: list[str], payload: list, *, cwd: Path, role: str) -> subprocess.CompletedProcess:
    try:
        return subprocess.run(command, cwd=cwd, input=json.dumps(payload, separators=(",", ":")).encode(),
                              capture_output=True, timeout=60, check=False, preexec_fn=_no_core,
                              env={**os.environ, "LEAN_ABORT_ON_PANIC": "1"})
    except (OSError, subprocess.SubprocessError):
        raise ReplayError(f"{role}: could not start or complete private process") from None


@dataclass(frozen=True)
class _NativeAnswer:
    encoded: str | None
    replay: list[str] | str | None
    point: reference.Point = None


def _native_responses(keys: list[Key], data: bytes) -> dict[Key, _NativeAnswer]:
    rows = _parse(data, "primitive response")
    _require(type(rows) is list and len(rows) == len(keys), "primitive response cardinality")
    output = {}
    for key, row in zip(keys, rows, strict=True):
        _require(type(row) is dict and row.keys() == {"key", "result"} and row["key"] == list(key)
                 and key not in output, "primitive response key or order")
        result = row["result"]
        if result is None:
            _require(key[0] in {"sinsemillaCommit", "sinsemillaHashToPoint"}, "primitive response null")
            output[key] = _NativeAnswer(None, None)
        elif key[0] == "poseidon":
            _le(result, Q)
            output[key] = _NativeAnswer(result, result)
        else:
            point = _point(result, identity=key[0] != "sinsemillaHashToPoint")
            output[key] = _NativeAnswer(result, _affine(point), point)
    return output


class _Oracle:
    def __init__(self, executable: Path):
        self.executable = executable
        self.native: dict[Key, _NativeAnswer] = {}
        self.group: dict[Key, reference.Point] = {}
        self.native_starts = 0

    def fill(self, keys: list[Key]) -> None:
        result = _process([str(self.executable)], keys, cwd=self.executable.parent, role="primitives")
        self.native_starts += 1
        _require(result.returncode == 0 and not result.stderr,
                 f"primitive process failed (exit {result.returncode}, stdout {_digest(result.stdout)}, "
                 f"stderr {_digest(result.stderr)})")
        self.native.update(_native_responses(keys, result.stdout))


class _Replay:
    def __init__(self, oracle: _Oracle):
        self.oracle = oracle
        self.entries: dict[Key, list[str] | str | None] = {}
        self.value_base, self.randomness_base, self.spend_base = (self.group_hash(key) for key in _BASE_KEYS)

    def native(self, key: Key) -> _NativeAnswer:
        oracle = self.oracle
        if key not in oracle.native:
            oracle.fill([key])
        result = oracle.native[key]
        self.entries[key] = result.replay
        return result

    def group_hash(self, key: Key) -> reference.Point:
        point = self.native(key).point
        _require(point is not None, "identity in fixed GroupHash base")
        return point

    def record_group(self, key: Key, operation, *args) -> reference.Point:
        if key not in self.oracle.group:
            self.oracle.group[key] = operation(*args)
        result = self.oracle.group[key]
        if key not in self.entries:
            self.entries[key] = _affine(result)
        return result

    def add(self, left: reference.Point, right: reference.Point) -> reference.Point:
        return self.record_group(("add", reference._point_hex(left), reference._point_hex(right)),
                                 reference._addition, left, right)

    def scale(self, scalar: int, point: reference.Point) -> reference.Point:
        scalar %= R
        return self.record_group(("scale", reference._field_hex(scalar), reference._point_hex(point)),
                                 reference._scale, point, scalar)

    def neg(self, point: reference.Point) -> reference.Point:
        return self.record_group(("neg", reference._point_hex(point)), reference._scale, point, -1)

    def value_commitment(self, value: int, randomness: int) -> reference.Point:
        return self.add(self.scale(value, self.value_base), self.scale(randomness, self.randomness_base))

    def rows(self) -> list[dict]:
        return [{"key": list(key), "result": result} for key, result in self.entries.items()]


def _note_commit(replay: _Replay, w: dict, side: str, rho: str) -> str | None:
    # repr_P(g_d) || repr_P(pk_d) || LE64(v) || LE255(rho) || LE255(psi).
    scalar = reference._field_hex(_le(w[f"rcm{side}"], 2**255) % R)
    bits = _bits(_le(_compressed(w[f"{side.lower()}Base"])), 256)
    bits += _bits(_le(_compressed(w[f"{side.lower()}Transmission"])), 256)
    bits += _bits(w[f"{side.lower()}Value"], 64)
    bits += _bits(_le(rho, Q), 255) + _bits(_le(w[f"psi{side}"], Q), 255)
    return replay.native(("sinsemillaCommit", "z.cash:Orchard-NoteCommit", scalar, bits)).encoded


def _path(replay: _Replay, w: dict) -> int | None:
    # The protocol layer numbering is from the root; the domain prefix
    # (depth-1-layer) and the position bits are read bottom-up.
    node = _le(w["cmOld"][0], Q)
    for level, sibling in enumerate(w["siblings"]):
        other = _le(sibling, Q)
        left, right = (other, node) if w["position"] >> level & 1 else (node, other)
        bits = _bits(level, 10) + _bits(left, 255) + _bits(right, 255)
        point = replay.native(("sinsemillaHashToPoint", "z.cash:Orchard-MerkleCRH", bits)).encoded
        if point is None:
            return None
        node = _extract(point)
    return node


def _action(replay: _Replay, action: dict) -> tuple[str | None, dict]:
    i, w = action["inputs"], action["witness"]
    _require(type(i["disableCrossAddress"]) is bool and any(_le(x, Q) for x in i["rk"]),
             "Action outside the post-NU6.3 admitted domain")
    ordinary = {}
    commitment = _note_commit(replay, w, "Old", w["rhoOld"])
    ordinary["oldNote"] = commitment is not None
    if commitment is not None and commitment != _compressed(w["cmOld"]):
        return "oldNoteCommitmentIntegrity", ordinary

    ordinary["path"] = None
    if w["oldValue"]:
        root = _path(replay, w)
        ordinary["path"] = root is not None
        if root is not None and root != _le(i["anchor"], Q):
            return "merklePathValidity", ordinary

    value = replay.value_commitment(w["oldValue"] - w["newValue"], _le(w["rcv"], 2**255))
    if _affine(value) != i["cv"]:
        return "valueCommitmentIntegrity", ordinary

    hash_nf = replay.native(("poseidon", w["nk"], w["rhoOld"])).encoded
    lifted = (_le(hash_nf, Q) + _le(w["psiOld"], Q)) % Q
    nullifier = replay.add(replay.scale(lifted, replay.group_hash(_NULLIFIER_BASE)), _coordinates(w["cmOld"]))
    if _affine(nullifier)[0] != i["nullifier"]:
        return "nullifierIntegrity", ordinary

    rk = replay.add(_coordinates(w["ak"]), replay.scale(_le(w["alpha"], 2**255), replay.spend_base))
    if _affine(rk) != i["rk"]:
        return "spendAuthority", ordinary

    ivk_bits = _bits(_le(w["ak"][0], Q), 255) + _bits(_le(w["nk"], Q), 255)
    randomness = reference._field_hex(_le(w["rivk"], 2**255) % R)
    ivk = replay.native(("sinsemillaCommit", "z.cash:Orchard-CommitIvk", randomness, ivk_bits)).encoded
    ordinary["receiver"] = ivk is not None
    if ivk is not None and _affine(replay.scale(_extract(ivk), _coordinates(w["oldBase"]))) != w["oldTransmission"]:
        return "diversifiedAddressIntegrity", ordinary

    commitment = _note_commit(replay, w, "New", i["nullifier"])
    ordinary["newNote"] = commitment is not None
    if commitment is not None and _extract(commitment) != _le(i["cmx"], Q):
        return "newNoteCommitmentIntegrity", ordinary

    if w["oldValue"] and not i["enableSpends"]:
        return "enableSpendCondition", ordinary
    if w["newValue"] and not i["enableOutputs"]:
        return "enableOutputCondition", ordinary
    if i["disableCrossAddress"] and any(w[f"old{part}"] != w[f"new{part}"] for part in ("Base", "Transmission")):
        return "crossAddressCondition", ordinary
    return None, ordinary


@dataclass(frozen=True)
class _Trial:
    packet: dict
    expected: dict
    source: dict


def _trial(oracle: _Oracle, case: str, actions: list[dict], balance: int, source: dict,
           *, public: dict | None = None) -> _Trial:
    replay = _Replay(oracle)
    expected = {"id": case}
    ordinary = []
    for item in actions:
        refusal, nonexceptional = _action(replay, item)
        if refusal:
            _require(refusal == _CLAUSES.get(case), f"independent evaluator: wrong first clause for {case} ({refusal})")
            # The separating fixture is ordinary up to the failing clause.
            _require(all(v is not False for v in nonexceptional.values()), f"exceptional separator: {case}")
            expected.update(outcome="refused", clause=refusal)
            break
        ordinary.append(nonexceptional)
    else:
        _require(public is not None and case in POSITIVE_IDS, f"independent evaluator: unexpectedly accepted {case}")
        _require(ordinary == [{"oldNote": True, "newNote": True, "receiver": True,
                               "path": True if a["witness"]["oldValue"] else None} for a in actions],
                 f"independent evaluator: exceptional authentic trial {case}")
        cv_sum = None
        for item in reversed(actions):
            cv_sum = replay.add(_coordinates(item["inputs"]["cv"]), cv_sum)
        binding_key = reference._point_hex(replay.add(cv_sum, replay.neg(replay.value_commitment(balance, 0))))
        net = sum(a["witness"]["oldValue"] - a["witness"]["newValue"] for a in actions)
        _require(net == balance and binding_key == public["bindingKey"], f"wrong hidden/public accounting: {case}")
        expected.update(outcome="accepted", rows=[row["instance"] for row in public["actions"]],
                        net=net, balance=balance, residual=net - balance, bindingKey=binding_key, ordinary=ordinary)
    packet = {"id": case, "balance": balance, "actions": actions, "replay": replay.rows()}
    return _Trial(packet, expected, source)


def _encode_witness(w: dict) -> dict:
    old_note, new_note = w["oldNote"], w["newNote"]
    old, new = old_note["derived"], new_note["derived"]
    result = {"position": w["position"], "siblings": w["path"],
              "cmOld": _affine(_point(old["cm"])), "ak": _affine(_point(w["ak"], identity=False)),
              "oldBase": _affine(_point(old["gd"], identity=False)),
              "oldTransmission": _affine(_point(old["pkd"], identity=False)),
              "newBase": _affine(_point(new["gd"], identity=False)),
              "newTransmission": _affine(_point(new["pkd"], identity=False)),
              "oldValue": old_note["value"], "newValue": new_note["value"], "rhoOld": old_note["rho"],
              "psiOld": old["psi"], "psiNew": new["psi"], "rcmOld": old["rcm"], "rcmNew": new["rcm"],
              "alpha": w["alpha"], "nk": w["nk"], "rivk": w["rivk"], "rcv": w["rcv"]}
    return result


def _load(root: Path, directory: Path) -> list[tuple[str, list[dict], dict, dict]]:
    # Use the existing independent raw projection and PCZT field checks. Those
    # also establish that the redundant derived fields and report row really
    # belong to this transaction; do not use the report's copy of primary inputs.
    lock = _digest((root / _CRATE / "Cargo.lock").read_bytes())
    generator = _digest((root / _CRATE / "examples/orchard_action_witness.rs").read_bytes())
    sources = []
    for name, pool, version, flags, seed, real, change, pinned_raw, _ in fixture._FIXTURES:
        try:
            raw = (directory / f"{name}.bin").read_bytes()
            report_bytes = (directory / f"{name}.witness.json").read_bytes()
            report = _parse(report_bytes, "fixture report")
            raw_digest = _digest(raw)
            component, expected = fixture._source(raw, version, pool)
            public = expected.observation
            output_only = name == "ironwood-output-only"
            if output_only:
                change = report["changeOutputOrdinal"]
                _require(type(change) is int and change in (0, 1), "output-only first output position")
            _require((pinned_raw is None or raw_digest == pinned_raw) and public["flags"] == flags
                     and public["balance"] == (-18 if output_only else 0) and len(public["actions"]) == 2,
                     "fixture shape")
            provenance = {"format": "orchard-action-known-generation-v1", "operation": fixture._OPERATION,
                          "verificationScope": fixture._SCOPE, "orchard": fixture._SDK, "cargoLockSha256": lock,
                          "generatorSha256": generator, "circuit": "PostNu6_3", "instanceArity": 10,
                          "pool": pool, "transactionVersion": version, "branchId": fixture._BRANCH,
                          "transactionFile": f"{name}.bin", "transactionSha256": raw_digest,
                          "previousOutputs": [], "shieldedDigest": public["sighash"], "anchor": public["anchor"],
                          "flags": flags, "valueBalance": public["balance"], "proof": public["proof"],
                          "bindingSignature": public["bindingSignature"], "bindingValidatingKey": public["bindingKey"],
                          "realSpendOrdinal": real, "changeOutputOrdinal": change}
            _require(report.keys() == provenance.keys() | {"bindingScalar", "orderedActions", "nativeControls"},
                     "fixture report fields")
            reference._strict({key: report[key] for key in provenance}, provenance, name, "witness-provenance")
            actions = []
            for row, fields, received in zip(public["actions"], component["actions"], report["orderedActions"], strict=True):
                ordinal = row["ordinal"]
                projected = {key: row[key] for key in ("ordinal", "cv", "nullifier", "rk", "cmx")}
                projected.update(epk=row["ephemeralKey"], spendAuthSig=row["signature"],
                                 encCiphertext=fields["encryptedCiphertext"]["wireHex"],
                                 outCiphertext=fields["outCiphertext"]["wireHex"])
                _require(received.keys() == projected.keys() | {"witness"}, "fixture Action fields")
                reference._strict({key: received[key] for key in projected}, projected, name, "witness-action-source")
                new_value = (7 if ordinal == change else 11) if output_only else (71_000 if ordinal == change else 0)
                w = received["witness"]
                fixture._witness(w, row, seed, version, ordinal == real, new_value)
                actions.append({"inputs": {"anchor": public["anchor"], "cv": _affine(_point(row["cv"])),
                                            "nullifier": row["nullifier"], "rk": _affine(_point(row["rk"], identity=False)),
                                            "cmx": row["cmx"], "enableSpends": bool(flags & 1),
                                            "enableOutputs": bool(flags & 2), "disableCrossAddress": not bool(flags & 4)},
                                "witness": _encode_witness(w)})
            source = {"fixture": name, "transactionSha256": raw_digest, "reportSha256": _digest(report_bytes),
                      "reportFormat": provenance["format"], "transactionOrdinal": 0, "bundleOccurrence": 0,
                      "transactionVersion": version, "branchId": fixture._BRANCH, "era": "NU6.3", "pool": pool,
                      "transaction": expected.source_spans["transaction"], "bundle": expected.source_spans["bundle"],
                      "actions": expected.source_spans["actions"], "selectedOrdinals": [row["ordinal"] for row in public["actions"]],
                      "flags": flags, "balance": public["balance"], "inputsSha256": canonical_hash([a["inputs"] for a in actions]),
                      "witnessSha256": canonical_hash([a["witness"] for a in actions])}
        except (ValueError, TypeError, AttributeError, LookupError, OSError):
            raise ReplayError(f"{name}: invalid private source or witness provenance") from None
        sources.append((name, actions, public, source))
    _require(tuple(source[0] for source in sources) == POSITIVE_IDS, "authentic fixture order")
    return sources


def _increment(value: str, modulus: int) -> str:
    return reference._field_hex((_le(value, modulus) + 1) % modulus)


def _separators(authentic: list[_Trial]):
    orchard, ironwood, output_only = authentic
    real = next(n for n, a in enumerate(orchard.packet["actions"]) if a["witness"]["oldValue"])
    change = next(n for n, a in enumerate(orchard.packet["actions"]) if a["witness"]["newValue"])
    cross = next(n for n, a in enumerate(ironwood.packet["actions"]) if any(
        a["witness"][f"old{part}"] != a["witness"][f"new{part}"] for part in ("Base", "Transmission")))
    # These are relation controls, not mutated source transactions. Each edits
    # one public/witness field and retains the original occurrence provenance.
    for family, trial, ordinal, kind, field, modulus in (
        ("old-note", orchard, real, "witness", "psiOld", Q),
        ("merkle-path", orchard, real, "witness", "siblings", Q),
        ("value-commitment", orchard, real, "witness", "rcv", R),
        ("nullifier", orchard, real, "witness", "nk", Q),
        ("spend-authority", orchard, real, "witness", "alpha", R),
        ("receiver", orchard, real, "witness", "rivk", R),
        ("new-note", orchard, change, "witness", "psiNew", Q),
        ("enable-spend", orchard, real, "inputs", "enableSpends", None),
        ("enable-output", output_only, 0, "inputs", "enableOutputs", None),
        ("cross-address", ironwood, cross, "inputs", "disableCrossAddress", None),
    ):
        action = deepcopy(trial.packet["actions"][ordinal])
        row = action[kind]
        if field == "siblings":
            row[field][0] = _increment(row[field][0], modulus)
        else:
            row[field] = not row[field] if modulus is None else _increment(row[field], modulus)
        site = f"{kind}.{field}{'[0]' if field == 'siblings' else ''}"
        yield f"action-replay-{family}", action, {**trial.source, "selectedOrdinals": [ordinal], "changed": site}


def _keys_of(packet: dict) -> set[Key]:
    return {tuple(row["key"]) for row in packet["replay"]}


def _ops(keys: Iterable[Key]) -> dict[str, int]:
    return dict(sorted(Counter(key[0] for key in keys).items()))


def _traces(data: bytes, ids: list[str]) -> tuple[dict[str, set[Key]], list[bytes]]:
    observed: dict[str, set[Key]] = {case: set() for case in ids}
    diagnostics = []
    for line in data.splitlines():
        if not line.startswith(_TRACE):
            if line:
                diagnostics.append(line)
            continue
        label, delimiter, raw_key = line[len(_TRACE):].partition(b":")
        case = label.decode("ascii", errors="replace")
        _require(delimiter and case in observed, "unexpected trace case")
        key = _parse(raw_key, "Lean trace key")
        _require(type(key) is list and bool(key) and all(type(part) is str for part in key)
                 and key[0] in (_NATIVE_OPS | _GROUP_OPS), "invalid trace key")
        observed[case].add(tuple(key))
    return observed, diagnostics


def _lean(root: Path, packets: list[dict]) -> tuple[subprocess.CompletedProcess, dict[str, set[Key]], list[bytes], dict]:
    ids = [packet["id"] for packet in packets]
    process = _process([os.environ.get("ZPOON_LAKE", "lake"), "env", "lean", "--run", _REPLAY_FILE],
                       packets, cwd=root / "lean", role="Lean Action replay")
    trace, diagnostic = _traces(process.stderr, ids)
    process_receipt = {"caseIds": ids, "inputSha256": canonical_hash(packets), "exitCode": process.returncode,
                       "stdoutSha256": _digest(process.stdout), "stderrSha256": _digest(process.stderr)}
    return process, trace, diagnostic, process_receipt


def _healthy(process, diagnostic, launch):
    _require(process.returncode == 0 and not diagnostic,
             f"Lean replay failed (exit {process.returncode}, stdout {launch['stdoutSha256']}, "
             f"stderr {launch['stderrSha256']})")
    return _parse(process.stdout, "Lean replay result")


def _exact_result(observed: object, expected: object, label: str) -> None:
    try:
        reference._strict(observed, expected, label, "Lean-relation-result")
    except reference.ReferenceError:
        raise ReplayError(f"Lean relation result mismatch: {label} (observed {canonical_hash(observed)}, "
                          f"expected {canonical_hash(expected)})") from None


def _exact_inventory(case: str, expected: set[Key], observed: set[Key]) -> None:
    _require(expected == observed, f"Lean primitive inventory mismatch: {case} "
             f"({len(expected - observed)} missing, {len(observed - expected)} unexpected)")


def _case_receipt(trial: _Trial, observed: dict, keys: set[Key]) -> dict:
    case = trial.packet["id"]
    return {"id": case, "family": AUTHENTIC if case in POSITIVE_IDS else case, "source": trial.source,
            "inputSha256": canonical_hash(trial.packet), "replaySha256": canonical_hash(trial.packet["replay"]),
            "requestsSha256": canonical_hash(sorted(keys)), "requestsByOp": _ops(keys), "requests": len(keys),
            "expectedSha256": canonical_hash(trial.expected), "observedSha256": canonical_hash(observed),
            "outcome": observed["outcome"], "executions": 1,
            **({key: observed[key] for key in ("net", "balance", "residual", "ordinary")} if case in POSITIVE_IDS
               else {"clause": observed["clause"]})}


def _check_baseline(root: Path, trials: list[_Trial]) -> tuple[list[dict], dict]:
    packets = [t.packet for t in trials]
    process, trace, diagnostic, launch = _lean(root, packets)
    results = _healthy(process, diagnostic, launch)
    _exact_result(results, [t.expected for t in trials], "authentic and clause-separating batch")
    receipts = []
    for t, observed in zip(trials, results, strict=True):
        case = t.packet["id"]
        keys = trace[case]
        _exact_inventory(case, _keys_of(t.packet), keys)
        receipts.append(_case_receipt(t, observed, keys))
    return receipts, launch


def _check_controls(root: Path, trial: _Trial, donor: _Trial) -> tuple[list[dict], list[dict]]:
    rows = trial.packet["replay"]
    # The first non-basis request is the first Action's old-note commitment.
    index = len(_BASE_KEYS)
    row = rows[index]
    key = tuple(row["key"])
    _require(key[:2] == ("sinsemillaCommit", "z.cash:Orchard-NoteCommit") and row["result"] is not None,
             "replay controls need a successful old-note request")
    replacement = {"key": row["key"], "result": None}
    original_keys = _keys_of(trial.packet)
    extra_row = next(candidate for candidate in donor.packet["replay"] if tuple(candidate["key"]) not in original_keys)
    extra_key = tuple(extra_row["key"])
    controls = (rows[:index] + rows[index + 1:], [*rows, row], [*rows, replacement],
                [*rows, extra_row], [*rows[:index], replacement, *rows[index + 1:]])
    receipts, launches = [], []
    for case, replay in zip(_CONTROLS, controls, strict=True):
        packet = {**trial.packet, "id": case, "replay": replay}
        process, trace, diagnostic, launch = _lean(root, [packet])
        launches.append(launch)
        observed = trace[case]
        stderr = b"\n".join(diagnostic)
        if case == "action-replay-missing":
            _require(process.returncode != 0 and b"Action replay missing request" in stderr,
                     f"missing replay was not fatal ({launch['stderrSha256']})")
            _exact_inventory(case, {*_BASE_KEYS, key}, observed)
            tier = "missing-lookup"
        elif case in ("action-replay-duplicate", "action-replay-inconsistent"):
            _require(process.returncode != 0 and b"Action replay duplicate request" in stderr and not observed,
                     f"duplicate replay was not rejected before evaluation ({launch['stderrSha256']})")
            tier = "duplicate-table-key"
        elif case == "action-replay-unexpected":
            result = _healthy(process, diagnostic, launch)
            _exact_result(result, [{**trial.expected, "id": case}], case)
            _exact_inventory(case, original_keys, observed)
            _require(_keys_of(packet) - observed == {extra_key}, "unexpected replay control did not introduce unused key")
            # Qualification compares the supplied table to the traced use set,
            # even if the Lean relation itself has finished successfully.
            try:
                _exact_inventory(case, _keys_of(packet), observed)
            except ReplayError:
                tier = "unused-table-key"
            else:
                raise ReplayError("unused replay row not refused")
        else:
            result = _healthy(process, diagnostic, launch)
            _exact_inventory(case, original_keys, observed)
            ordinary = deepcopy(trial.expected["ordinary"])
            ordinary[0]["oldNote"] = False
            _exact_result(result, [{**trial.expected, "id": case, "ordinary": ordinary}], case)
            # Synthetic exception only, not a native Sinsemilla answer. The
            # exact successful key is looked up, which is not the missing case.
            _require(canonical_hash(result[0]) != canonical_hash({**trial.expected, "id": case}),
                     "substituted exception did not separate the authentic result")
            tier = "exception-distinct-from-success-and-missing"
        receipts.append({"id": case, "family": case, "tier": tier, "source": trial.source,
                         "inputSha256": launch["inputSha256"], "requestsSha256": canonical_hash(sorted(observed)),
                         "requestsByOp": _ops(observed), "requests": len(observed), "executions": 1})
    return receipts, launches


def _check_mutant(root: Path, mutant: Path, authentic: list[_Trial]) -> tuple[dict, dict]:
    # Do not regenerate expectations or provide the mutant's extra request.
    spec = f"{_STATEMENT}/Spec.lean"
    baseline_sha, mutant_sha = (_digest((tree / spec).read_bytes()) for tree in (root, mutant))
    _require(baseline_sha != mutant_sha, "nullifier-domain mutant must use distinct source")
    original = authentic[0]
    process, trace, diagnostic, launch = _lean(mutant, [trial.packet for trial in authentic])
    keys = trace[original.packet["id"]]
    _require(process.returncode != 0 and b"Action replay missing request" in b"\n".join(diagnostic)
             and keys - _keys_of(original.packet) == {_MUTANT_BASE} and _NULLIFIER_BASE not in keys
             and not any(trace[t.packet["id"]] for t in authentic[1:]),
             f"nullifier-domain mutant was not separated by its actual request ({launch['stderrSha256']})")
    return {"id": MUTATION_ID, "family": MUTATION_ID, "tier": "unexpected-primitive-request",
            "declaration": "Primitives.deriveNullifier", "observedUnexpectedDomain": _MUTANT_BASE[1],
            "source": original.source, "inputSha256": launch["inputSha256"],
            "baselineSourceSha256": baseline_sha, "mutantSourceSha256": mutant_sha,
            "requestsSha256": canonical_hash(sorted(keys)), "requestsByOp": _ops(keys),
            "requests": len(keys), "executions": 1}, launch


def run(root: Path, output: Path, fixture_directory: Path, primitive_executable: Path, *,
        mutant_root: Path | None = None) -> tuple[dict, list[dict], list[dict]]:
    """Check and discard private trials; retain only bounded, hash-bound receipts."""
    native = identity(primitive_executable, executable=True)
    oracle = _Oracle(Path(native["path"]))
    oracle.fill(list(_BASE_KEYS))
    authentic = [_trial(oracle, case, actions, public["balance"], source, public=public)
                 for case, actions, public, source in _load(root, fixture_directory)]
    controls = [_trial(oracle, case, [action], source["balance"], source)
                for case, action, source in _separators(authentic)]
    trials = authentic + controls
    cases, baseline = _check_baseline(root, trials)
    checks, launches = _check_controls(root, authentic[0], authentic[1])
    cases.extend(checks)
    _require(tuple(row["id"] for row in cases) == CASE_IDS, "Action relation case inventory")
    families = Counter(row["family"] for row in cases)
    _require(families == {family: len(POSITIVE_IDS) if family == AUTHENTIC else 1 for family in FAMILIES},
             "Action relation family inventory")
    if mutant_root is not None:
        mutation, launch = _check_mutant(root, mutant_root, authentic)
        launches.append(launch)
        cases.append(mutation)
        families[MUTATION_ID] = 1
    _require(identity(primitive_executable, executable=True) == native, "primitive executable changed")
    path = output / "orchard-action-relation.json"
    report = {"format": "orchard-action-relation-replay-v1", "scope": __doc__.split("\n\n")[0],
              "sources": {source: _digest((root / source).read_bytes()) for source in (
                  _PROTOCOL, f"{_CRATE}/Cargo.lock", f"{_CRATE}/examples/orchard_action_witness.rs",
                  f"{_CRATE}/examples/orchard_action_primitives.rs", f"lean/{_REPLAY_FILE}",
                  f"{_STATEMENT}/Spec.lean", f"{_STATEMENT}/Balance.lean",
                  "tools/orchard_action_relation.py", "tools/orchard_action_reference.py",
                  "tools/orchard_action_witness.py")},
              "primitiveExecutable": native, "nativeProcessStarts": oracle.native_starts,
              "nativeSubmissions": len(oracle.native), "nativeReplies": len(oracle.native),
              "nativeKeysByOp": _ops(oracle.native.keys()),
              "nativeReplaySha256": canonical_hash([(key, value.encoded) for key, value in oracle.native.items()]),
              "leanProcessStarts": 1 + len(launches), "leanLaunches": [baseline, *launches],
              "leanUniqueRequestsAcrossCaseExecutions": sum(row["requests"] for row in cases),
              "families": dict(families), "cases": cases}
    path.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return dict(families), cases, [identity(path)]
