"""Independent original-source expectations for Orchard-protocol authorization.

This qualification reference checks inputs, not Halo2 proofs or RedPallas
signatures. The caller supplies the original, profile and parent-selected
height from the retained case, and the ordered previous outputs from an
independently bound resolution (never from the receipts being compared).
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from typing import Any, Iterable

import v6_reference
import zip229_reference
import zip244_reference
from offline_config import strict_json
from v5_cases import parse_v5

Json = dict[str, Any]
Point = tuple[int, int] | None

# Pinned protocol.tex, pallasandvesta and concreteextractorpallas.
PALLAS_Q = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
PALLAS_R = 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001
_Y_SIGN = 1 << 255
_ODD = (PALLAS_Q - 1) >> 32
_NONRESIDUE_POWER = pow(5, _ODD, PALLAS_Q)

# Independently evaluated from protocol.tex (concretegrouphashpallasandvesta):
# BLAKE2b XMD on ASCII "v", DST "z.cash:Orchard-cv-pallas_XMD:BLAKE2b_SSWU_RO_",
# SWU on each field element, add in Iso-Pallas, then apply the Pallas isogeny.
# Retain the LE affine literal rather than another implementation of GroupHash.
VALUE_BASE = tuple(int.from_bytes(bytes.fromhex(coordinate), "little") for coordinate in (
    "6743f93a6ebda72a8c7c5a2b7fa304fe32b29b4f706aa8f7420f3d8e7a59702f",
    "8ef25aaf7ec413a4dbe3ffa766a79e1d426c6d13637f911eaf19193169510e2d",
))

# ZIP 224 and the successive branch IDs; activation heights come from the profile.
_BRANCHES = (
    ("nu5", 0xC2D6D0B4), ("nu6", 0xC8E71055), ("nu6_1", 0x4DEC4DF0),
    ("nu6_2", 0x5437F330), ("nu6_3", 0x37A5165B), ("nu7", 0x77190AD9),
)
_KINDS = {"orchard": 11, "ironwood": 15}
_ACTION_FIELDS = ("cv", "nullifier", "rk", "cmx", "ephemeralKey")


class ReferenceError(ValueError):
    def __init__(self, tier: str, code: str, role: str):
        self.tier, self.code, self.role = tier, code, role
        super().__init__(f"{tier}:{code}:{role}")


def _base(raw: bytes, role: str) -> int:
    value = int.from_bytes(raw, "little")
    if len(raw) != 32 or value >= PALLAS_Q:
        raise ReferenceError("encoding", "noncanonical-base", role)
    return value


def _sqrt(value: int) -> int | None:
    """Tonelli–Shanks for q - 1 = odd * 2^32; 5 is a fixed nonsquare."""
    if value == 0:
        return 0
    if pow(value, (PALLAS_Q - 1) // 2, PALLAS_Q) != 1:
        return None
    root = pow(value, (_ODD + 1) // 2, PALLAS_Q)
    residue = pow(value, _ODD, PALLAS_Q)
    c, order = _NONRESIDUE_POWER, 32
    while residue != 1:
        i, power = 0, residue
        while power != 1:
            i += 1
            power = power * power % PALLAS_Q
        factor = pow(c, 1 << (order - i - 1), PALLAS_Q)
        c, order = factor * factor % PALLAS_Q, i
        residue = residue * c % PALLAS_Q
        root = root * factor % PALLAS_Q
    return root


def _point(raw: bytes, role: str, *, identity: bool = False) -> Point:
    encoded = int.from_bytes(raw, "little")
    x, sign = encoded & (_Y_SIGN - 1), encoded >> 255
    if len(raw) != 32 or x >= PALLAS_Q:
        raise ReferenceError("encoding", "noncanonical-point", role)
    if encoded == 0:
        if identity:
            return None
        raise ReferenceError("encoding", "identity", role)
    root = _sqrt((x**3 + 5) % PALLAS_Q)
    if root is None:
        raise ReferenceError("encoding", "off-curve", role)
    return x, root if root % 2 == sign else PALLAS_Q - root


def _addition(left: Point, right: Point) -> Point:
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if y != v:
            return None
        rise, run = 3 * x * x, 2 * y
    else:
        rise, run = v - y, u - x
    slope = rise * pow(run % PALLAS_Q, -1, PALLAS_Q) % PALLAS_Q
    x_sum = (slope * slope - x - u) % PALLAS_Q
    return x_sum, (slope * (x - x_sum) - y) % PALLAS_Q


def _scale(point: Point, scalar: int) -> Point:
    if scalar < 0 and point is not None:
        point = point[0], (-point[1]) % PALLAS_Q
    result: Point = None
    remaining = abs(scalar)
    while remaining:
        if remaining & 1:
            result = _addition(result, point)
        remaining >>= 1
        if remaining:
            point = _addition(point, point)
    return result


def _field_hex(value: int) -> str:
    return value.to_bytes(32, "little").hex()


def _point_hex(point: Point) -> str:
    return _field_hex(0 if point is None else point[0] + _Y_SIGN * (point[1] % 2))


def binding_key(commitments: Iterable[Point], balance: int) -> str:
    """Return the compressed sum(cv) − [balance]V, with signed balance."""
    result = _scale(VALUE_BASE, -balance)
    for commitment in commitments:
        result = _addition(result, commitment)
    return _point_hex(result)


@dataclass(frozen=True)
class _Policy:
    branch: int | None
    revision: str | None
    orchard_restricted: bool
    max_money: int


def _policy(consensus: Json, height: int) -> _Policy:
    activations = consensus["activations"]
    active = [(era, branch) for era, branch in _BRANCHES
              if activations.get(era) is not None and activations[era] <= height]
    era, branch = active[-1] if active else (None, None)
    if era == "nu7" and consensus.get("nu7") is None:
        raise ReferenceError("policy", "unsupported-era", "nu7")
    if era in ("nu6_3", "nu7"):
        revision = "postNu63"
    elif era == "nu6_2":
        revision = "fixedPostNu62"
    else:
        revision = "insecurePreNu62" if active else None
    restriction = consensus.get("orchardRestrictionStart")
    fixed_height = activations.get("nu6_2")
    restricted = (restriction is not None and height >= restriction
                  and (fixed_height is None or height < fixed_height))
    return _Policy(branch, revision, restricted, consensus["subsidy"]["maxMoney"])


@dataclass(frozen=True)
class BundleExpectation:
    job: Json
    observation: Json
    source_spans: Json

    @property
    def padded_instances(self) -> list[list[str]]:
        """Expected SDK layout, not a claim that private SDK arrays were logged."""
        padding = [_field_hex(0)] if self.observation["revision"] != "postNu63" else []
        return [action["instance"] + padding for action in self.observation["actions"]]


def _component(component: Json, job: Json, pool: str, version: int, policy: _Policy,
               sighash: str, coinbase: bool, interval: list[int]) -> BundleExpectation:
    revision = policy.revision
    post_nu63 = revision == "postNu63"
    role = f"tx[{job['txIndex']}].{pool}"
    flags = component["flags"]["value"]
    balance = component["valueBalance"]["value"]
    proof = component["proof"]["wireHex"]
    actions = component["actions"]
    if pool == "orchard" and (policy.orchard_restricted or (post_nu63 and balance < 0)):
        raise ReferenceError("policy", "orchard-restricted", role)
    if not flags & 3 or flags & ~(3 if pool == "orchard" else 7):
        raise ReferenceError("policy", "flags", role)
    if coinbase and (flags & 1 or (pool == "orchard" and post_nu63)):
        raise ReferenceError("policy", "coinbase-bundle", role)
    if len(actions) >= 65536 or abs(balance) > policy.max_money:
        raise ReferenceError("policy", "bundle-domain", role)
    if revision != "insecurePreNu62" and len(proof) != 2 * (2720 + 2272 * len(actions)):
        raise ReferenceError("policy", "proof-length", role)
    anchor = component["anchor"]["wireHex"]
    anchor_value = _base(bytes.fromhex(anchor), f"{role}.anchor")
    suffix = [flags & 1, (flags >> 1) & 1]
    if post_nu63:
        suffix.append(1 - ((flags >> 2) & 1))
    encoded_suffix = [_field_hex(value) for value in suffix]
    observations, commitments, locations = [], [], []
    for index, action in enumerate(actions):
        fields = {key: action[key]["wireHex"] for key in _ACTION_FIELDS}
        at = f"{role}.actions[{index}]"
        cv = _point(bytes.fromhex(fields["cv"]), f"{at}.cv", identity=True)
        nullifier = _base(bytes.fromhex(fields["nullifier"]), f"{at}.nullifier")
        rk = _point(bytes.fromhex(fields["rk"]), f"{at}.rk")
        cmx = _base(bytes.fromhex(fields["cmx"]), f"{at}.cmx")
        _point(bytes.fromhex(fields["ephemeralKey"]), f"{at}.ephemeralKey")
        commitments.append(cv)
        observations.append({
            "ordinal": index, **fields, "signature": action["spendAuthSig"]["wireHex"],
            "instance": [_field_hex(value) for value in (anchor_value, *(cv or (0, 0)), nullifier, *rk, cmx)]
                        + encoded_suffix,
        })
        locations.append({"ordinal": index, "action": action["location"],
                          **{key: action[key]["location"] for key in _ACTION_FIELDS},
                          "signature": action["spendAuthSig"]["location"]})
    return BundleExpectation(
        {**job, "kind": _KINDS[pool]},
        {"source": "zebra-halo2-item-input", "pool": pool, "format": version, "revision": revision,
         "flags": flags, "balance": balance, "anchor": anchor, "sighash": sighash, "proof": proof,
         "bindingKey": binding_key(commitments, balance),
         "bindingSignature": component["bindingSig"]["wireHex"], "actions": observations},
        {"transaction": interval,
         "bundle": [component["actionCount"]["location"][0], component["bindingSig"]["location"][1]],
         "actions": locations,
         **{target: component[field]["location"] for target, field in (
             ("flags", "flags"), ("balance", "valueBalance"), ("anchor", "anchor"),
             ("proofLength", "proofLength"), ("proof", "proof"), ("bindingSignature", "bindingSig"))}},
    )


def read_block(raw: bytes, *, profile_bytes: bytes, height: int,
               previous_outputs: dict[int, list[Json]]) -> list[BundleExpectation]:
    """Read an exact original block; return each present bundle in native job order.

    Pass the exact validated profile document bytes. For each present Action
    transaction with transparent prevouts, supply the whole ordered vector
    ``[{"value": int, "scriptPubKey": lowercase_hex}, ...]``. Supply ``[]``
    or omit the entry for transactions with no previous outputs, including
    coinbase. Entries for transactions without Action bundles are not used.
    This reader does not establish block admission, previous-output provenance,
    or verifier success. Source parse/typed encoding/policy/context errors are
    distinguished; a noncanonical encoding is not a failed proof comparison.
    """
    if type(height) is not int or not 0 <= height <= 0xFFFFFFFF:
        raise ReferenceError("context", "height", "block")
    if type(previous_outputs) is not dict or any(type(index) is not int or index < 0 for index in previous_outputs):
        raise ReferenceError("context", "previous-outputs", "block")
    consensus = strict_json(profile_bytes, "Action reference profile")["consensus"]
    policy = _policy(consensus, height)
    try:
        block, _ = v6_reference._block(raw, 0, len(raw))
    except (v6_reference.ReferenceError, ValueError) as error:
        raise ReferenceError("source", "block-framing", str(error)) from error
    header_end = block["header"]["location"][1]
    bound = {"height": height, "rawSha256": sha256(raw).hexdigest(),
             "blockHash": sha256(sha256(raw[:header_end]).digest()).digest()[::-1].hex(),
             "parentHash": raw[4:36][::-1].hex(), "profileSha256": sha256(profile_bytes).hexdigest(),
             "joinSplitIndex": 0}
    expected = []
    for record in block["transactions"]:
        classification = record["classification"]
        if classification not in ("v5", "v6"):
            continue
        index = record["index"]
        start, stop = record["location"]
        v5 = classification == "v5"
        view = parse_v5(raw, start, stop) if v5 else record["v6"]
        pools = ("orchard",) if v5 else ("orchard", "ironwood")
        present = [pool for pool in pools if view[pool]["actions"]]
        if policy.revision is None or (not v5 and policy.revision != "postNu63"):
            raise ReferenceError("policy", "format", f"tx[{index}]")
        if view["branchId"]["value"] != policy.branch:
            raise ReferenceError("policy", "branch", f"tx[{index}]")
        if not present:
            continue
        reference = zip244_reference if v5 else zip229_reference
        tx = reference.parse(raw, start, stop)
        previous = previous_outputs.get(index, [])
        signing = {"target": "shielded", "inputIndex": None, "hashType": None, "previousOutputs": previous}
        try:
            sighash = reference.signature_tree(tx, signing)["digest"]
        except reference.ContextError as error:
            raise ReferenceError("context", error.code, f"tx[{index}]") from error
        # Snapshot inputs so mutation of the caller's resolution objects
        # cannot change the job after its digest was computed.
        bound_previous = [item.copy() for item in previous]
        coinbase = reference.classification(tx) == "coinbase"
        for pool in present:
            expected.append(_component(view[pool], {**bound, "txIndex": index, "previousOutputs": bound_previous},
                                       pool, 5 if v5 else 6, policy, sighash, coinbase, record["location"]))
    return expected


def _strict(actual: object, expected: object, role: str, code: str) -> None:
    if type(actual) is not type(expected):
        raise ReferenceError("observation", "type", role)
    if isinstance(expected, dict):
        if set(actual) != set(expected):
            raise ReferenceError("observation", "shape", role)
        for name, value in expected.items():
            _strict(actual[name], value, f"{role}.{name}", code)
    elif isinstance(expected, list):
        if len(actual) != len(expected):
            raise ReferenceError("observation", "cardinality", role)
        for index, (got, want) in enumerate(zip(actual, expected, strict=True)):
            _strict(got, want, f"{role}[{index}]", code)
    elif actual != expected:
        raise ReferenceError("observation", code, role)


def match_receipts(expected: list[BundleExpectation], receipts: list[Json], *,
                   invalid_action: tuple[int, str] | None = None) -> None:
    """Require exact ordered Action receipts for one original block.

    All Action jobs must succeed unless ``invalid_action=(txIndex, pool)``
    selects one expected genuine verifier rejection. That call must still
    observe its exact inputs and the other Action jobs must still succeed.

    Other native job kinds are not compared, but must not carry this observation.
    Deserialize source evidence with a duplicate-key-refusing JSON reader such as
    ``offline_config.strict_json`` before calling. The enclosing gate still owns
    verifier provenance, the identity of the selected cases, and other job kinds.
    """
    if type(receipts) is not list:
        raise ReferenceError("observation", "shape", "receipts")
    if invalid_action is not None and not any(
        (bundle.job["txIndex"], bundle.observation["pool"]) == invalid_action for bundle in expected
    ):
        raise ReferenceError("observation", "missing-invalid-target", "receipts")
    action_receipts = []
    seen = set()
    for index, receipt in enumerate(receipts):
        if type(receipt) is not dict or type(receipt.get("job")) is not dict:
            raise ReferenceError("observation", "shape", f"receipts[{index}]")
        job = receipt["job"]
        kind = job.get("kind")
        if type(kind) is not int:
            raise ReferenceError("observation", "type", f"receipts[{index}].job.kind")
        if kind not in _KINDS.values():
            if "actionAuthorization" in receipt:
                raise ReferenceError("observation", "foreign-pool", f"receipts[{index}]")
            continue
        ordinal = job.get("txIndex")
        if type(ordinal) is not int or ordinal < 0:
            raise ReferenceError("observation", "type", f"receipts[{index}].job.txIndex")
        identity = kind, ordinal
        if identity in seen:
            raise ReferenceError("observation", "duplicate", f"receipts[{index}]")
        seen.add(identity)
        action_receipts.append(receipt)
    if len(action_receipts) != len(expected):
        raise ReferenceError("observation", "bundle-inventory", "receipts")
    for index, (receipt, bundle) in enumerate(zip(action_receipts, expected, strict=True)):
        role = f"actionReceipts[{index}]"
        job = receipt["job"]
        for key, value in bundle.job.items():
            if key not in job:
                raise ReferenceError("observation", "shape", f"{role}.job.{key}")
            _strict(job[key], value, f"{role}.job.{key}", "context")
        pool = bundle.observation["pool"]
        valid = (bundle.job["txIndex"], pool) != invalid_action
        required = {"ok": valid, "code": "ok" if valid else pool, "proofs": int(valid),
                    "spendSignatures": len(bundle.observation["actions"]) if valid else 0,
                    "bindingSignatures": int(valid), "actionAuthorization": bundle.observation}
        for key, value in required.items():
            if key not in receipt:
                raise ReferenceError("observation", "omitted", f"{role}.{key}")
            _strict(receipt[key], value, f"{role}.{key}", "content")
