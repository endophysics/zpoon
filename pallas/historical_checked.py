"""Opt-in V5/V6 Action primitive verification with a mandatory local plan.

The caller supplies the original block and the unchanged Action job from the
owning historical admission plan (including era and resolved prevouts). This
function does not establish those premises or admit/install a block. The
ordinary native service is unchanged. The SDK still verifies its own inputs;
its readback must agree with the locally computed plan before consumption.
"""

import json
from typing import Callable


Json = dict
Exchange = Callable[[Json], Json]


def wire(value: object) -> bytes:
    """Deterministic JSONL, also suitable for strict equality (bool is not int)."""
    return (json.dumps(value, ensure_ascii=True, allow_nan=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("ascii")


def equal(left: object, right: object) -> bool:
    return wire(left) == wire(right)


def native_request(command: str, **fields: object) -> Json:
    return {"schemaVersion": 2, "command": command, **fields}


def historical_request(raw: bytes, era: str, job: Json,
                       transaction_span: Json | None = None) -> Json:
    request = {"rawBlock": raw.hex(), "era": era, "job": job}
    if transaction_span is not None:
        request["transactionSpan"] = transaction_span
    return request


def verify_action_occurrence(native: Exchange, local: Exchange, request: Json) -> Json:
    """Project, preflight, execute once, and confirm the exact native receipt.

    Return a `checked` result with `receipt` only after a successful local
    plan and confirmation. A checked combined native refusal is reported
    as `native_rejected`; unavailable peers and correspondence faults are
    not reported as consensus-invalid inputs. Peer transport exceptions
    propagate to the caller.
    """
    def failure(stage: str, code: str, detail: object = None) -> Json:
        return {"outcome": "integration_error", "stage": stage, "code": code, "detail": detail}

    def native_failure(stage: str, reply: Json) -> Json:
        return {"outcome": "native_" + ("projection_rejected" if stage == "project"
                                       and reply.get("outcome") == "rejected" else "operational"),
                "stage": stage, "reply": reply}

    job = request["job"]
    projected = native(native_request("project", rawBlock=request["rawBlock"]))
    if not equal(projected.get("schemaVersion"), 2):
        return failure("project", "nativeSchema")
    if projected.get("outcome") != "ok":
        return native_failure("project", projected)
    block = projected.get("block")
    if not isinstance(block, dict) or not equal(
        [block.get("hash"), block.get("parentHash"), block.get("rawSha256")],
        [job["blockHash"], job["parentHash"], job["rawSha256"]],
    ):
        return failure("project", "projectionIdentity")

    # Do not let a caller provide a native result as part of the preflight.
    plan_request = {key: request[key] for key in ("rawBlock", "era", "job", "transactionSpan")
                    if key in request}
    preflight = local(plan_request)
    if preflight.get("outcome") == "integration_error":
        return failure("preflight", preflight.get("code", "invalidPreflight"), preflight)
    if (preflight.get("outcome") != "ok" or preflight.get("stage") != "preflight"
            or not equal(preflight.get("job"), job)
            or not all(isinstance(preflight.get(key), dict)
                       for key in ("transactionSpan", "componentSpan", "actionAuthorization"))):
        return failure("preflight", "invalidPreflight", preflight)

    executed = native(native_request("execute", jobs=[job]))
    if not equal(executed.get("schemaVersion"), 2):
        return failure("execute", "nativeSchema")
    if executed.get("outcome") != "ok":
        return native_failure("execute", executed)
    receipts = executed.get("receipts")
    if not isinstance(receipts, list) or len(receipts) != 1 or not isinstance(receipts[0], dict):
        return failure("execute", "receiptInventory")
    receipt, = receipts
    if not equal(receipt.get("job"), job):
        return failure("execute", "receiptJob")
    # The pre-execute plan itself must be consumed. A later recomputation
    # alone would permit swapping the already-issued plan or bypassing it.
    if not equal(preflight["actionAuthorization"], receipt.get("actionAuthorization")):
        return failure("execute", "preflightReadback")

    confirmed = local({**plan_request, "receipt": receipt})
    if confirmed.get("outcome") == "integration_error":
        return failure("confirm", confirmed.get("code", "invalidConfirmation"), confirmed)
    verdict = receipt.get("ok")
    expected = "ok" if verdict is True else "native_rejected"
    if (type(verdict) is not bool or confirmed.get("outcome") != expected
            or confirmed.get("stage") != "checked"
            or (not verdict and confirmed.get("code") != receipt.get("code"))
            or any(not equal(preflight[key], confirmed.get(key))
                   for key in ("job", "transactionSpan", "componentSpan", "actionAuthorization"))):
        return failure("confirm", "invalidConfirmation", confirmed)
    return {"outcome": "checked" if verdict else "native_rejected", "receipt": receipt}
