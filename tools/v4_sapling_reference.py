"""Original V4 source expectations. This is not a verifier or a plan producer."""
from dataclasses import dataclass
from hashlib import blake2b

from sapling_reference import (Q, R, ReferenceError, SPEND_KEY_SHA256, OUTPUT_KEY_SHA256,
                               binding_key, output_inputs, point, spend_inputs)
from utxo_provenance_reference import read_original
from v4_cases import _parse_v4_transaction
from v4_signature_digest_cases import reference, no_input

UPGRADES = (("sapling", 0x76B809BB), ("blossom", 0x2BB40E60), ("heartwood", 0xF5B9230B),
            ("canopy", 0xE9FF75A6), ("nu5", 0xC2D6D0B4), ("nu6", 0xC8E71055),
            ("nu6_1", 0x4DEC4DF0), ("nu6_2", 0x5437F330), ("nu6_3", 0x37A5165B))
FIELD = "saplingV4Authorization"
SOURCE = "sapling-v4-batch-validator-v1"


class Mismatch(ValueError):
    def __init__(self, stage, field):
        self.stage, self.field = stage, field
        super().__init__(f"{stage}: {field}")


def need(ok, stage, field):
    if not ok:
        raise Mismatch(stage, field)


def exact(got, expected, stage, field):
    # Python otherwise treats JSON bools and numbers as interchangeable.
    if type(got) is not type(expected):
        raise Mismatch(stage, field)
    if isinstance(expected, dict):
        need(got.keys() == expected.keys(), stage, field + ".fields")
        for name, value in expected.items():
            exact(got[name], value, stage, field + "." + name)
    elif isinstance(expected, list):
        need(len(got) == len(expected), stage, field + ".count")
        for i, (actual, value) in enumerate(zip(got, expected, strict=True)):
            exact(actual, value, stage, f"{field}[{i}]")
    else:
        need(got == expected, stage, field)


def active(consensus, height):
    activations = consensus["activations"]
    need(type(height) is int and height >= 1, "context", "height")
    need(not any(activations.get(era) is not None and height >= activations[era] for era in ("nu7", "nu8")),
         "context", "v4-retired")
    eligible = [(era, branch) for era, branch in UPGRADES if activations.get(era) is not None
                and height >= activations[era]]
    need(bool(eligible), "context", "v4-not-active")
    return eligible[-1]


def signature_encoding(signature, *, canonical_r):
    """Encoding, not equation/validity. Legacy accepts the extra sign of zero."""
    if len(signature) != 64 or int.from_bytes(signature[32:], "little") >= R:
        return False
    encoded = signature[:32]
    if not canonical_r and int.from_bytes(encoded, "little") in (2**255 + 1, 2**255 + Q - 1):
        encoded = encoded[:31] + bytes([encoded[31] & 127])
    try:
        point(encoded)
    except ReferenceError:
        return False
    return True


def source_v4(raw, interval):
    start, stop = interval
    parsed = _parse_v4_transaction(raw[:stop], start)
    exact((parsed["start"], parsed["stop"]), interval, "source", "transaction-span")
    return parsed


def extract(raw, span):
    return raw[slice(*span)]


@dataclass(frozen=True)
class Plan:
    job: dict
    observation: dict
    spans: dict
    message: dict
    era: str
    joinsplits: list

    def layers(self, invocation):
        batches = [self.message["components"], [self.message["final"]]]
        scope = dict(job=invocation, occurrence=self.job["txIndex"], request=3, version=4)
        return [dict(requests=[scope | {k: v for k, v in row.items() if k != "digest"} for row in rows],
                     replies=[scope | r for r in rows]) for rows in batches if rows]


def plans(raw, profile_sha256, consensus, height):
    block = read_original(raw)
    selected = [(i, source_v4(raw, tx.interval)) for i, tx in enumerate(block.transactions) if tx.format == "v4"]
    result = []
    for ordinal, parsed in selected:
        intervals = parsed["spans"]
        if intervals["bindingSigSpan"] is None:
            continue
        era, branch = active(consensus, height)
        start, stop = parsed["start"], parsed["stop"]
        signing = reference(raw[start:stop], no_input(branch, 1))
        spends, outputs = [], []
        for row in intervals["spendSpans"]:
            cv, rk, anchor, nf, proof, sig = (extract(raw, row["fields"][k]) for k in
                                              ("cv", "rk", "anchor", "nullifier", "proof", "spendAuthSig"))
            spends.append(dict(cv=cv.hex(), rk=rk.hex(), anchor=anchor.hex(), nullifier=nf.hex(),
                               proof=proof.hex(), signature=sig.hex(), inputs=spend_inputs(cv, rk, anchor, nf)))
        for row in intervals["saplingOutputSpans"]:
            cv, cmu, epk, proof = (extract(raw, row["fields"][k]) for k in ("cv", "cmu", "ephemeralKey", "proof"))
            outputs.append(dict(cv=cv.hex(), cmu=cmu.hex(), ephemeralKey=epk.hex(), proof=proof.hex(),
                                inputs=output_inputs(cv, cmu, epk)))
        balance = int.from_bytes(extract(raw, intervals["balanceSpan"]), "little", signed=True)
        binding = binding_key([point(bytes.fromhex(r["cv"])) for r in spends],
                              [point(bytes.fromhex(r["cv"])) for r in outputs], balance)
        job = block.record(height) | dict(profileSha256=profile_sha256, txIndex=ordinal, joinSplitIndex=0, kind=6,
                                           previousOutputs=[], saplingFrontier="", sproutFrontier="", history=None,
                                           sproutAnchorTrees=[])
        result.append(Plan(job, dict(source=SOURCE, format=4, branchId=branch, balance=balance,
            sighash=signing["digest"], bindingKey=binding, bindingSignature=extract(raw, intervals["bindingSigSpan"]).hex(),
            spends=spends, outputs=outputs, spendKeySha256=SPEND_KEY_SHA256, outputKeySha256=OUTPUT_KEY_SHA256,
            queued=True, validated=True), {"transaction": [start, stop], **intervals}, signing, era,
            parsed["projection"]["joinSplits"]))
    return result


def check_job(job, expected):
    for key, value in expected.items():
        exact(job.get(key), value, "association", "job." + key)


def match(receipts, expectations, *, failed=False):
    wanted = {p.job["txIndex"]: p for p in expectations}
    selected = [r for r in receipts if r["job"]["kind"] == 6 and r["job"]["txIndex"] in wanted]
    exact([r["job"]["txIndex"] for r in selected], list(wanted), "inventory", "v4")
    for r in receipts:
        if FIELD in r:
            need(r in selected, "inventory", "foreign-v4-observation")
    for receipt, plan in zip(selected, expectations, strict=True):
        obs = plan.observation
        check_job(receipt["job"], plan.job)
        exact("saplingAuthorization" in receipt, False, "v4", "modern-alias")
        exact(receipt.get("ok"), not failed, "native", "ok")
        exact(receipt.get("code"), "sapling" if failed else "ok", "native", "code")
        exact([receipt[k] for k in ("proofs", "spendSignatures", "bindingSignatures")],
              [0, 0, 0] if failed else [len(obs["spends"]) + len(obs["outputs"]), len(obs["spends"]), 1],
              "v4", "authorization-counts")
        if failed:
            exact(receipt.get("saplingFailure"), "batch", "native", "saplingFailure")
            need(FIELD not in receipt, "v4", "failed-observation")
        else:
            need("saplingFailure" not in receipt, "v4", "success-refusal")
            exact(receipt.get(FIELD), obs, "v4", "authorization")
    return selected


def authorization_bytes(plan):
    """Human and reader role descriptions, in actual batch order, with IC[0] explicit."""
    obs = plan.observation
    one = "01" + "00" * 31
    return {"roles": [["rk.u", "rk.v", "cv.u", "cv.v", "anchor", "nf.0", "nf.1"],
                      ["cv.u", "cv.v", "epk.u", "epk.v", "cmu"]],
            "spendIC": [[one, *r["inputs"]] for r in obs["spends"]],
            "outputIC": [[one, *r["inputs"]] for r in obs["outputs"]],
            "nativeQueueOmitsIC0": True}


def proof_omission(plan, raw):
    outputs = plan.spans["saplingOutputSpans"]
    row = next(r for r in plan.message["components"] if r["stage"] == "saplingOutputs")
    reduced = b"".join(raw[entry["span"][0]:entry["fields"]["proof"][0]] for entry in outputs)
    omit = blake2b(reduced, digest_size=32, person=bytes.fromhex(row["personalization"])).digest()
    final = bytes.fromhex(plan.message["final"]["input"])
    need(final[168:200].hex() == row["digest"], "message", "output-slot")
    return blake2b(final[:168] + omit + final[200:], digest_size=32,
                   person=bytes.fromhex(plan.message["final"]["personalization"])).hexdigest()


def tx_update(raw, span, data):
    start, end = span
    need(end - start == len(data), "source", "mutation-width")
    return raw[:start] + data + raw[end:]
