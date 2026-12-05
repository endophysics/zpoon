"""Exercise ZIP 229 association, honest echoes, and refusal boundaries in the real probe."""
from __future__ import annotations

from copy import deepcopy
import json
import os
from typing import Any

from historical_v5_bytes import _expect_refusal, _strict_equal
from historical_v5_digests import _jsonl, _layers, compare_lean
from observations import identity
from qualification import require

Json = dict[str, Any]


def _position(layers: list[Json], role: str) -> tuple[int, int]:
    found = [(layer, index) for layer, exchange in enumerate(layers)
             for index, request in enumerate(exchange["requests"]) if request["stage"] == role]
    require(len(found) == 1, f"ZIP229 fault target {role}: expected one actual stage")
    return found[0]


def _refused(request: Json, kind: str, code: str, layers: list[Json]) -> Json:
    return {"request": request, "provider": "lean-staged", "status": "refused", "kind": kind,
            "code": code, "layers": layers}


def run(root, output, worker, backend, rich: Json, empty: Json, commands, artifacts, scope: str) -> list[Json]:
    provider = root / "tools/zip244_fault_backend.py"
    identity(provider, executable=True)
    results = []

    def observe(label, executable, request, *, env=None, options=()):
        rows = _jsonl(root, output, f"zip229-transport-{label}", [str(worker), str(executable), *options],
                      [request], commands, artifacts, env=env, scope=scope)
        return rows[0]

    request = rich["request"]
    exact = _layers(rich["tree"], request, version=6)
    require(request["operation"] == "signature" and len(exact) >= 3,
            "ZIP229 transport control requires a multilayer signing target")
    compare_lean(request, observe("truthful", backend, request), rich, version=6)
    results.append({"id": "zip229-staged-truthful", "layers": len(exact), "outcome": "matched"})

    # The replay is from a real earlier launch with the same occurrence and
    # transparent index. Only the identity of the external request differs.
    older = dict(request, request=request["request"] + 100_000)
    older_answer = observe("older-signing-request", backend, older)
    compare_lean(older, older_answer, dict(rich, request=older), version=6)
    controls = (
        ("stale", "v5Header", "request-mismatch"),
        # A non-tail deletion encounters a mismatched reply before checking length.
        ("missing", "v6IronwoodNoncompact", "wrong-cardinality"),
        ("duplicate", "v5Header", "request-mismatch"),
        ("reordered", "v5Header", "request-mismatch"),
        ("wrong-width", "v5Header", "digest-width"),
        ("drop-version", "v5Header", "request-mismatch"),
        ("orchard-for-ironwood", "v6Ironwood", "request-mismatch"),
        ("wrong-association", "v6Ironwood", "request-mismatch"),
        ("authorization-for-signature", "v6Signature", "request-mismatch"),
        ("replay", "v5TransparentSignature", "request-mismatch"),
        ("exact-echo-wrong-digest", "v6Ironwood", None),
    )
    for fault, role, reason in controls:
        depth, ordinal = _position(exact, role)
        env = os.environ | {"ZPOON_ZIP244_TRANSPORT_FAULT": fault,
                            "ZPOON_ZIP244_TRANSPORT_STAGE": role,
                            "ZPOON_ZIP244_TRANSPORT_ORDINAL": str(ordinal)}
        if fault == "replay":
            env["ZPOON_ZIP244_TRANSPORT_REPLAY_REPLY"] = json.dumps(older_answer["layers"][depth]["replies"][ordinal])
        seen = observe(fault, provider, request, env=env)
        layers = seen["layers"]
        require(len(layers) > depth, f"{fault}: did not reach the chosen layer")
        _strict_equal(layers[:depth], exact[:depth], f"{fault}.previous-layers")
        _strict_equal(layers[depth]["requests"], exact[depth]["requests"], f"{fault}.target-requests")
        truthful = exact[depth]["replies"]
        poisoned = layers[depth]["replies"]
        wanted = deepcopy(truthful)
        sibling = ordinal + 1 if ordinal + 1 < len(wanted) else ordinal - 1
        if fault == "missing":
            require(ordinal == len(wanted) - 1, "ZIP229 missing-reply witness would fail association first")
            wanted.pop(ordinal)
        elif fault == "duplicate":
            wanted[ordinal] = deepcopy(wanted[sibling])
        elif fault == "reordered":
            wanted[ordinal], wanted[sibling] = wanted[sibling], wanted[ordinal]
        elif fault == "wrong-width":
            wanted[ordinal]["digest"] = wanted[ordinal]["digest"][2:]
        elif fault == "stale":
            wanted[ordinal]["job"] -= 1
        elif fault == "drop-version":
            del wanted[ordinal]["version"]
        elif fault == "orchard-for-ironwood":
            wanted[ordinal]["stage"] = "v6Orchard"
        elif fault == "authorization-for-signature":
            wanted[ordinal]["stage"] = "v6Auth"
        elif fault == "replay":
            wanted[ordinal] = older_answer["layers"][depth]["replies"][ordinal]
        else:
            field = "digest" if fault == "exact-echo-wrong-digest" else "input"
            source = bytes.fromhex(wanted[ordinal][field])
            require(source, f"{fault}: selected a nondistinguishing empty mutation")
            wanted[ordinal][field] = (bytes([source[0] ^ 1]) + source[1:]).hex()
        require(wanted != truthful, f"{fault}: reply fault made no change")
        _strict_equal(poisoned, wanted, f"{fault}.actual-reply-fault")
        if reason is None:
            require(seen["status"] == "ok" and len(layers) == len(exact),
                    "a perfectly associated incorrect digest must not masquerade as an association failure")
            diagnostic = _expect_refusal(lambda: compare_lean(request, seen, rich, version=6), fault)
            require(f".layers[{depth}].replies[{ordinal}].digest" in diagnostic,
                    f"{fault}: did not detect the untruthful result at the producing layer")
            outcome = "independent-comparison-mismatch"
        else:
            _strict_equal(seen, _refused(request, "transport", reason, [*exact[:depth],
                          {"requests": exact[depth]["requests"], "replies": wanted}]), fault)
            outcome = reason
        results.append({"id": f"zip229-staged-{fault}", "stage": role, "layer": depth, "outcome": outcome})

    small = empty["request"]
    small_layers = _layers(empty["tree"], small, version=6)
    require(len(small_layers) >= 2 and empty["tree"]["stage"] in {"v6TxId", "v6Signature"}
            and len(empty["tree"]["input"]) == 320, "ZIP229 limit witness must have the five-child root")
    require(all(len(r["input"]) // 2 <= 159 for x in small_layers[:-1] for r in x["requests"]),
            "ZIP229 limit witness would refuse before its intended root")
    observed = observe("root-budget", backend, small, options=("--max-input-bytes", "159"))
    _strict_equal(observed, _refused(small, "resource", "input-limit", small_layers[:-1]), "zip229-root-budget")
    results.append({"id": "zip229-staged-root-budget", "outcome": "input-limit"})
    return results
