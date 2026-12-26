#!/usr/bin/env python3
"""Re-execute exact V7 Action/Binding sites from NU8 worker stdout with Lean and typed RedDSA.

Input is worker JSONL with attempts[].{resolution,shielded,redpallas,status}.
With --native-trace, read independently captured native-only fixture receipts
instead of local operations. This is primitive interoperability on observed
inputs, not an independent V7 sighash oracle or an acceptance/state checker.
"""

import argparse
from copy import deepcopy
from dataclasses import replace
from itertools import islice
from pathlib import Path
import platform
import re
import subprocess
import sys

import primitive as raw
from primitive import CampaignError, Vector, equal, frame, identity, require, wire

ROOT = Path(__file__).resolve().parents[2]
POOLS = {"orchard": "3", "ironwood": "4"}


def _hex(text, width, label):
    require(type(text) is str and re.fullmatch(rf"[0-9a-f]{{{width * 2}}}", text), label)
    return bytes.fromhex(text)


def _nat(text):
    # The V7 request writes decimal strings; mixed older request scopes use JSON numbers.
    if type(text) is str and re.fullmatch(r"0|[1-9][0-9]*", text):
        return int(text)
    require(type(text) is int and text >= 0, "bad ordinal")
    return text


def _calls(attempt, through=None):
    """Use the mixed job index, including intervening Sapling jobs."""
    jobs = attempt.get("shielded", [])
    if not jobs:
        return [], None
    calls, witness = [], None
    transactions = {}
    for row in attempt["resolution"]["rows"]:
        ordinal = _nat(row["ordinal"])
        require(ordinal not in transactions, "duplicate transaction ordinal")
        transactions[ordinal] = (_nat(row["version"]), row["txid"])
    owners = set()
    for job, item in enumerate(jobs if through is None else islice(jobs, through + 1)):
        request, response = item["request"], item["response"]
        require(equal(request, response["request"]) and set(response) == {"request", "derived", "calls"},
                f"job {job}: not an associated native call response")
        pool, scope, bundle = request["pool"], request["scope"], request["bundle"]
        transaction = _nat(scope["ordinal"])
        owner = (transaction, pool)
        require(owner not in owners, f"job {job}: duplicate bundle occurrence")
        owners.add(owner)
        if pool == "sapling":
            continue
        version, txid = transactions[transaction]
        label = f"job {job} V{version} {pool} tx {transaction}"
        require(pool in POOLS and version in (5, 6, 7), f"{label}: unexpected mixed job")
        variant = None
        if version == 7:
            require(scope["txid"] == txid and scope["key"] == [POOLS[pool], "0"],
                    f"{label}: transaction/pool/variant association")
            variant = 0
        proof, *receipts = response["calls"]
        require(equal([proof["role"], proof["index"], proof["args"]["kind"], proof["args"]["proof"]],
                      ["aggregateProof", None, "proof", bundle["proof"]]) and type(proof["accepted"]) is bool,
                f"{label}: aggregate-proof association")
        if not proof["accepted"]:
            break  # a proof failure is not a signature observation
        actions = bundle["actions"]
        require(actions and len(receipts) == len(actions) + 1, f"{label}: signature call inventory")
        balance = bundle["balance"]
        require(type(balance) is int, f"{label}: signed pool balance")
        commitments = (raw.affine._point(_hex(a["cv"], 32, f"{label}: commitment encoding"), "cv", identity=True)
                       for a in actions)
        binding_key = raw.affine.binding_key(commitments, balance)
        require(binding_key == response["derived"], f"{label}: derived binding key disagrees with commitments")
        sources = [("actionSignature", i, action["rk"], action["auth"]) for i, action in enumerate(actions)]
        sources.append(("binding", None, binding_key, bundle["binding"]))
        for (role, index, key, signed), receipt in zip(sources, receipts, strict=True):
            args = dict(kind="signature", key=key, message=signed["message"], signature=signed["signature"])
            require(set(receipt) == {"role", "index", "args", "accepted"} and
                    equal([role, index, args], [receipt["role"], receipt["index"], receipt["args"]]) and
                    type(receipt["accepted"]) is bool, f"{label}: native call association at {role} {index}")
            calls.append(dict(job=job, transaction=transaction, pool=pool, version=version,
                              role=role, index=index, variant=variant, key=key, message=signed["message"],
                              signature=signed["signature"], native=receipt["accepted"]))
        if version == 7 and all(r["accepted"] for r in receipts) and witness is None:
            witness = item
    return calls, witness


def _observations(traces, native_trace):
    sites, witness = [], None
    for trace, path in enumerate(traces):
        with path.open("rb") as stream:
            for line, text in enumerate(stream, 1):
                for number, attempt in enumerate(frame(text)["attempts"]):
                    local = attempt.get("redpallas", [])
                    require(type(local) is list, "local operations must be an array")
                    if native_trace:
                        require("redpallas" not in attempt, "--native-trace requires native-only worker output")
                        # Native refusals after a checked Action request may carry
                        # useful individual results; transport refusals do not.
                        if any(not isinstance(item.get("response"), dict) or "calls" not in item["response"]
                               for item in attempt.get("shielded", [])):
                            continue
                    elif not local and attempt["status"] != "ok":
                        # An earlier failure may never have reached this gate.
                        continue
                    through = None
                    if local and attempt["status"] != "ok":
                        # Only associated jobs actually entered before a failed
                        # attempt can count. A speculative suffix might differ.
                        last = local[-1]
                        require(type(last) is dict and type(last.get("job")) is int and last["job"] >= 0,
                                "invalid local job index")
                        through = last["job"]
                    expected, candidate = _calls(attempt, through)
                    if witness is None and candidate is not None:
                        witness = candidate
                    if native_trace:
                        pairs = [(call, call["native"]) for call in expected]
                    else:
                        label = f"trace {trace} line {line} attempt {number}"
                        require(len(local) <= len(expected), f"{label}: surplus local operations")
                        pairs = []
                        stopped = False
                        for call, observed in zip(expected, local):
                            require(not stopped, f"{label}: operation after first local failure")
                            require(type(observed) is dict and type(observed.get("accepted")) is bool and
                                    equal(observed, {**call, "accepted": observed["accepted"]}),
                                    f"{label}: foreign local operation at job {call['job']} {call['role']} {call['index']}")
                            accepted = observed["accepted"]
                            pairs.append((call, accepted))
                            stopped = not accepted or accepted != call["native"]
                        require(stopped or len(local) == len(expected), f"{label}: incomplete local operation inventory")
                        require(not stopped or attempt["status"] != "ok", f"{label}: accepted after local signature failure")
                    for call, accepted in pairs:
                        if call["version"] == 7:
                            site = "binding" if call["index"] is None else f"action-{call['index']}"
                            id_ = f"t{trace}-l{line}-a{number}-j{call['job']}-{site}"
                            sites.append(dict(id=id_, trace=trace, line=line, attempt=number, **call, accepted=accepted))
    require(sites, "no V7 signature observations")
    return sites, witness


def _vectors(sites):
    for site in sites:
        label = site["id"]
        role = "spendAuth" if site["role"] == "actionSignature" else "binding"
        key = _hex(site["key"], 32, f"{label}: key encoding")
        message = _hex(site["message"], 32, f"{label}: message encoding")
        signature = _hex(site["signature"], 64, f"{label}: signature encoding")
        yield Vector(label, raw._stage(role, key, message, signature), role, key, message, signature)


def _mutants(sites, vectors):
    selected, bundles = {}, {}
    for site, vector in zip(sites, vectors, strict=True):
        owner = tuple(site[k] for k in ("trace", "line", "attempt", "job", "pool"))
        bundles.setdefault(owner, []).append(vector)
    for (*_, pool), rows in bundles.items():
        if (len(rows) >= 3 and rows[-1].role == "binding" and all(row.stage == "valid" for row in rows) and
                len({row.message for row in rows}) == len(rows)):
            selected.setdefault(pool, (rows[0], rows[1], rows[-1]))
    require(selected, "mutation controls require a valid bundle with distinct per-site messages")
    for pool, (first, second, binding) in selected.items():
        controls = [
            ("wrong-index-message", first, dict(message=second.message)),
            ("wrong-key", first, dict(key=second.key)),
            ("wrong-action-role", first, dict(role="binding")),
            ("wrong-binding-role", binding, dict(role="spendAuth")),
            ("swap-action-0", first, dict(signature=second.signature)),
            ("swap-action-1", second, dict(signature=first.signature)),
            ("wrong-binding-message", binding, dict(message=first.message)),
            ("wrong-binding-key", binding, dict(key=first.key)),
        ]
        if pool == "ironwood" and "orchard" in selected:
            donor = selected["orchard"][0]
            controls.append(("orchard-payload-replayed-at-ironwood", first, dict(signature=donor.signature)))
        for label, base, changes in controls:
            row = replace(base, id=f"{base.id}-{label}", stage="equation", **changes)
            require(raw._stage(row.role, row.key, row.message, row.signature) == row.stage,
                    f"{row.id}: expected a well-formed signature-equation rejection")
            yield row


def _malformed(original):
    id_, role, key, message, sig = original.request().rstrip(b"\n").split(b"\t")
    return {
        "unterminated": original.request()[:-1],
        "odd-hex": b"\t".join((id_, role, key[:-1], message, sig)) + b"\n",
        "unknown-role": b"\t".join((id_, b"unknown", key, message, sig)) + b"\n",
    }


def _transport(path, programs, original, timeout):
    # Bad hex and bad framing are process errors, not false verification rows.
    outcomes = {}
    for label, request in _malformed(original).items():
        (path / f"{label}.tsv").write_bytes(request)
        for actor, binary in programs.items():
            process = subprocess.run([binary.resolve(strict=True)], input=request, capture_output=True, timeout=timeout)
            name = f"{label}.{actor}"
            (path / f"{name}.stdout.raw").write_bytes(process.stdout)
            (path / f"{name}.stderr.raw").write_bytes(process.stderr)
            require(process.returncode > 0 and not process.stdout and process.stderr,
                    f"{name}: expected process-level transport error, not a primitive result")
            outcomes[name] = process.returncode
    return outcomes


def _context(path, shielded, witness, timeout):
    require(witness is not None, "no healthy V7 witness for contextual identity control")
    original = witness["request"]
    mutant = deepcopy(original)
    mutant["bundle"]["actions"][0]["rk"] = raw.ZERO.hex()
    request = wire(original) + wire(mutant)
    if shielded is not None:
        (path / "context.stdin.jsonl").write_bytes(request)
        raw._exchange(path, "context", shielded, request, timeout)
    else:
        require((path / "context.stdin.jsonl").read_bytes() == request, "context: substituted request")
    pristine, changed = map(frame, (path / "context.stdout.raw").read_bytes().splitlines(keepends=True))
    require(equal(pristine, witness["response"]), "context: pristine provider replay differs from associated response")
    require(equal(changed["request"], mutant) and set(changed) == {"request", "failure"},
            "context: unassociated identity test")
    failure = changed["failure"]
    require(equal([failure[k] for k in ("kind", "code", "site", "index")],
                  ["invalid", "identity", "actions.rk", 0]), "context: expected Action-key identity rejection")
    return {"pool": original["pool"], "failure": failure}


def run(traces, out, programs, timeout, *, native_trace=False, mutations=False, shielded=None):
    trace_identities = [identity(path) for path in traces]
    sites, witness = _observations(traces, native_trace)
    observed = list(_vectors(sites))
    added = list(_mutants(sites, observed)) if mutations else []
    rows = observed + added
    request = raw._requests(rows)
    out.mkdir()
    (out / "sites.jsonl").write_bytes(b"".join(map(wire, sites)))
    (out / "input.tsv").write_bytes(request)
    for actor, binary in programs.items():
        raw._exchange(out, actor, binary, request, timeout)
        raw._compare((out / f"{actor}.stdout.raw").read_bytes(), rows, actor)
    for site, row in zip(sites, observed, strict=True):
        require((row.stage == "valid") == site["accepted"],
                f"{row.id}: observed decision differs from both verifiers ({row.stage})")
    transport = _transport(out, programs, observed[0], timeout) if mutations else {}
    context = ({"program": identity(shielded.resolve(strict=True)), **_context(out, shielded, witness, timeout)}
               if shielded else None)
    report = dict(schemaVersion=1, mode="native-trace" if native_trace else "local-trace",
                  platform=dict(architecture=platform.machine(), system=platform.system(), python=platform.python_version()),
                  traces=trace_identities, programs={actor: identity(path.resolve(strict=True)) for actor, path in programs.items()},
                  definitions=raw._definitions() | {"tools/redpallas/nu8_primitive.py": identity(Path(__file__)),
                      "crates/shielded-native/Cargo.lock": identity(ROOT / "crates/shielded-native/Cargo.lock")},
                  artifacts={path.name: identity(path) for path in sorted(out.iterdir())},
                  observations=dict(sites=len(sites), rejected=sum(not site["accepted"] for site in sites),
                                    claimedNativeDisagreements=[site["id"] for site in sites if site["native"] != site["accepted"]]),
                  equationMutants=[vector.id for vector in added], transportErrors=transport, context=context)
    (out / "report.json").write_bytes(wire(report))
    return report


def readback(path, traces, programs, provider):
    """Require the full mutation and contextual lane on retained local worker frames."""
    report = frame((path / "report.json").read_bytes())
    require(report["mode"] == "local-trace" and report["programs"] == programs and
            report["traces"] == [identity(p) for p in traces], "worker trace or primitive producer mismatch")
    definitions = raw._definitions() | {"tools/redpallas/nu8_primitive.py": identity(Path(__file__)),
        "crates/shielded-native/Cargo.lock": identity(ROOT / "crates/shielded-native/Cargo.lock")}
    require(report["definitions"] == definitions, "changed executable definitions")
    require(report["artifacts"] == {p.name: identity(p) for p in path.iterdir() if p.name != "report.json"},
            "changed primitive evidence")
    sites, witness = _observations(traces, False)
    require((path / "sites.jsonl").read_bytes() == b"".join(map(wire, sites)), "selected signature sites")
    rows = list(_vectors(sites))
    mutations = list(_mutants(sites, rows))
    require(report["equationMutants"] == [row.id for row in mutations], "mutation inventory")
    for actor in ("input", "lean", "typed"):
        file = "input.tsv" if actor == "input" else f"{actor}.stdout.raw"
        raw._compare((path / file).read_bytes(), rows + mutations, actor)
    for site, row in zip(sites, rows, strict=True):
        require((row.stage == "valid") == site["accepted"] == site["native"], "primitive disagreement")
    observed = dict(sites=len(sites), rejected=sum(not s["accepted"] for s in sites), claimedNativeDisagreements=[])
    require(equal(report["observations"], observed), "wrong primitive observations")
    require(equal(report["context"], {"program": provider, **_context(path, None, witness, None)}),
            "contextual identity result")
    malformed = _malformed(rows[0])
    for case, request in malformed.items():
        require((path / f"{case}.tsv").read_bytes() == request, "substituted transport control")
    require(set(report["transportErrors"]) == {f"{case}.{actor}" for actor in programs for case in malformed},
            "transport control inventory")
    for name, result in report["transportErrors"].items():
        require(type(result) is int and result > 0 and not (path / f"{name}.stdout.raw").stat().st_size
                and (path / f"{name}.stderr.raw").stat().st_size, "transport error not established")
    return observed | {"equationMutants": len(mutations), "transportErrors": len(report["transportErrors"])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", nargs="+", type=Path, help="newline-delimited actual worker stdout")
    for name in ("lean", "typed", "out"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--native-trace", action="store_true", help="compare V7 native-only worker captures")
    parser.add_argument("--mutations", action="store_true", help="execute role, message, key, ordinal and wire controls")
    parser.add_argument("--shielded-context", type=Path, help="replay one native V7 request and its identity-rk variant")
    args = parser.parse_args()
    try:
        report = run(args.trace, args.out, {"lean": args.lean, "typed": args.typed}, args.timeout,
                     native_trace=args.native_trace, mutations=args.mutations, shielded=args.shielded_context)
    except (OSError, ValueError, TypeError, KeyError, subprocess.TimeoutExpired) as exc:
        parser.exit(1, f"{exc}\n")
    sys.stdout.buffer.write(wire(report["observations"]))


if __name__ == "__main__":
    main()
