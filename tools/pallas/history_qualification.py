#!/usr/bin/env python3
"""Capture/reconsume the opt-in original-byte V5/V6 Action checked route.

`stage` extracts the frozen issued history slice; `run` invokes the real
native and local programs; `verify` replays the exact captured exchanges.
`native` captures the default/reference portion alone when Lean is unavailable.
Neither the comparison nor its replay proves verifier correctness or installs
new state. No worker or native result is synthesized in the live comparison.
"""

import argparse
from contextlib import ExitStack
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import platform
import selectors
import shutil
import subprocess
from tempfile import TemporaryDirectory
import time

from history_cases import (CampaignError, LINES, ORIGIN, ORIGINAL_NATIVE, ORIGINAL_WORKER, OWNER, OWNER_SHA256, PREFIX_FILE,
                           PROFILE, PROFILE_FILE, ZEBRA, Case, frame, frames, identity, require,
                           sources, stage, wrong_context)
from historical_checked import equal, native_request, verify_action_occurrence, wire
from orchard_action_reference import ReferenceError, match_receipts


MAX_REPLY = 16 * 1024 * 1024
EVENTS = "events.jsonl"
REPORT = "report.json"


class Child:
    def __init__(self, resources: ExitStack, directory: Path, actor: str,
                 command: list[str], cwd: Path | None, timeout: float):
        self.send, self.receive, stderr = (
            resources.enter_context((directory / f"{actor}.{key}.raw").open("wb"))
            for key in ("stdin", "stdout", "stderr")
        )
        self.proc = resources.enter_context(subprocess.Popen(command, cwd=cwd, stdin=subprocess.PIPE,
                                                             stdout=subprocess.PIPE, stderr=stderr, bufsize=-1))
        self.poller = resources.enter_context(selectors.DefaultSelector())
        self.poller.register(self.proc.stdout, selectors.EVENT_READ)
        self.timeout = timeout
        self.actor = actor

    def exchange(self, line: bytes) -> tuple[bytes, int]:
        self.send.write(line)
        self.send.flush()
        start = time.monotonic_ns()
        try:
            self.proc.stdin.write(line)
            self.proc.stdin.flush()
        except BrokenPipeError as error:
            if self.poller.select(0):
                self.receive.write(self.proc.stdout.read1(65536))
                self.receive.flush()
            raise CampaignError(f"{self.actor} closed input before the request was delivered") from error
        # Readline on a buffered pipe can wait after a partial record. The
        # deadline applies to the whole response, not only its first byte.
        deadline = time.monotonic() + self.timeout
        response = bytearray()
        while not response.endswith(b"\n"):
            remaining = deadline - time.monotonic()
            if remaining <= 0 or not self.poller.select(remaining):
                self.proc.kill()
                raise CampaignError(f"{self.actor} response deadline exceeded")
            chunk = self.proc.stdout.read1(65536)
            if not chunk:
                raise CampaignError(f"{self.actor} closed before a response")
            self.receive.write(chunk)
            self.receive.flush()
            response.extend(chunk)
            require(len(response) <= MAX_REPLY and b"\n" not in chunk[:-1],
                    f"{self.actor} invalid response framing")
        return bytes(response), time.monotonic_ns() - start

    def finish(self) -> None:
        self.proc.stdin.close()
        try:
            status = self.proc.wait(self.timeout)
        except subprocess.TimeoutExpired as error:
            self.proc.kill()
            raise CampaignError(f"{self.actor} exit deadline exceeded") from error
        tail = self.proc.stdout.read()
        self.receive.write(tail)
        require(status == 0 and not tail, f"{self.actor} nonzero exit or unsolicited output")


class Capture:
    def __init__(self, peers: dict, log):
        self.peers = peers
        self.log = log
        self.events = []

    def call(self, case: str, actor: str, request: dict) -> dict:
        sent = wire(request)
        received, nanos = self.peers[actor].exchange(sent)
        event = event_for(case, actor, sent, received, nanos)
        self.log.write(wire(event))
        self.log.flush()
        self.events.append(event)
        return frame(received)


def event_for(case: str, actor: str, sent: bytes, received: bytes, nanos: int) -> dict:
    return {"case": case, "actor": actor, "requestSha256": sha256(sent).hexdigest(),
            "replySha256": sha256(received).hexdigest(), "wallNs": nanos}


class Replay:
    def __init__(self, resources: ExitStack, directory: Path, actors: list[str]):
        self.peers = {actor: tuple(resources.enter_context((directory / f"{actor}.{key}.raw").open("rb"))
                                   for key in ("stdin", "stdout")) for actor in actors}
        self.events = frames(directory / EVENTS)
        self.at = 0

    def call(self, case: str, actor: str, request: dict) -> dict:
        sent, received = (side.readline() for side in self.peers[actor])
        require(sent == wire(request) and bool(received), f"{case}: omitted, reordered or substituted {actor} exchange")
        require(self.at < len(self.events), f"{case}: missing event")
        event = self.events[self.at]
        nanos = event.get("wallNs")
        require(type(nanos) is int and nanos > 0 and equal(event, event_for(case, actor, sent, received, nanos)),
                f"{case}: ordered event identity")
        self.at += 1
        return frame(received)

    def finish(self) -> None:
        require(self.at == len(self.events) and all(not stream.read(1) for pair in self.peers.values() for stream in pair),
                "surplus retained exchanges")


def observe_default(peer, case: Case, *, valid: bool = True, label: str | None = None) -> dict:
    label = case.label if label is None else label
    actor = lambda request: peer.call(label, "native", request)
    projected = actor(native_request("project", rawBlock=case.raw.hex()))
    require(equal(projected.get("schemaVersion"), 2) and projected["outcome"] == "ok" and equal(
        [projected["block"][k] for k in ("hash", "parentHash", "rawSha256")],
        [case.job[k] for k in ("blockHash", "parentHash", "rawSha256")]), f"{label}: native projection identity")
    executed = actor(native_request("execute", jobs=[case.job]))
    require(equal(executed.get("schemaVersion"), 2) and executed["outcome"] == "ok"
            and len(executed["receipts"]) == 1, f"{label}: native execute")
    receipt, = executed["receipts"]
    require(equal(receipt["job"], case.job), f"{label}: native receipt job identity")
    match_receipts([case.expected], [receipt], invalid_action=None if valid else (case.job["txIndex"], case.observation["pool"]))
    if valid:
        require(equal(receipt, case.retained_receipt), f"{label}: fresh default vs original selected native receipt")
    return receipt


def observe_checked(peer, case: Case, expected: dict, *, label: str | None = None) -> dict:
    label = f"{case.label}/checked" if label is None else label
    phases = []

    def native(request):
        phases.append(request["command"])
        return peer.call(label, "native", request)

    def local(request):
        confirmation = "receipt" in request
        if confirmation:
            require(equal(request["receipt"], expected), f"{label}: checked native result differs from fresh default")
        phases.append("confirm" if confirmation else "preflight")
        reply = peer.call(label, "local", request)
        desired = case.result("checked" if confirmation else "preflight", valid=(not confirmation or expected["ok"]))
        if not equal(reply, desired):
            differences = [key for key in sorted(reply.keys() | desired.keys()) if key not in reply
                           or key not in desired or not equal(reply[key], desired[key])]
            raise CampaignError(f"{label}: local {phases[-1]} differs from independent source expectations "
                                f"({reply.get('code', ', '.join(differences))})")
        return reply

    result = verify_action_occurrence(native, local, case.request())
    outcome = "checked" if expected["ok"] else "native_rejected"
    require(equal(result, {"outcome": outcome, "receipt": expected})
            and phases == ["project", "preflight", "execute", "confirm"], f"{label}: checked acceptance route order/result")
    return result


def replace_rows(receipt: dict, actions: list[dict]) -> dict:
    return {**receipt, "spendSignatures": len(actions), "actionAuthorization": {
        **receipt["actionAuthorization"], "actions": [{**row, "ordinal": i} for i, row in enumerate(actions)],
    }}


def transplant_row(target: dict, donor: dict) -> dict:
    # Repair the positional and contextual instance scaffolding but not the
    # donor's point/field material or signature. An occurrence-only comparator
    # or a comparator of row counts, ordinals and flag bits would miss this.
    return {**donor, "ordinal": target["ordinal"],
            "instance": [target["instance"][0], *donor["instance"][1:7], *target["instance"][7:]]}


def controls(peer, cases: list[Case], default: dict, changed: Case) -> list[dict]:
    a, b, orchard, ironwood, iw_one, iw_two = cases
    rows = lambda c: c.observation["actions"]
    receipt = lambda c: default[c.label]
    desired_row_error = ("receiptRows", "receiptAction")
    results = []

    def refuse(label, case, mutant, codes):
        require(equal(mutant["job"], case.job) or codes == ("receiptJob",), f"{label}: mutation must repair job owner")
        result = peer.call(label, "local", {**case.request(), "receipt": mutant})
        require(result.get("outcome") == "integration_error" and result.get("code") in codes,
                f"{label}: not refused at intended correspondence boundary ({result.get('code')})")
        results.append({"case": label, "expectedCodes": list(codes), "observedCode": result["code"]})
        return result

    for label, target, donor in (("same-pool-swap-a", a, b), ("same-pool-swap-b", b, a),
                                 ("same-pool-copy-v6", iw_two, iw_one), ("cross-pool-copy", orchard, ironwood)):
        mutant_rows = [transplant_row(rows(target)[0], rows(donor)[0]), *rows(target)[1:]]
        mutant = replace_rows(receipt(target), mutant_rows)
        require(not equal(mutant["actionAuthorization"], target.observation), f"{label}: separating row material")
        refuse(label, target, mutant, desired_row_error)
    refuse("omitted-action", orchard, replace_rows(receipt(orchard), rows(orchard)[:-1]), ("receiptRows",))
    refuse("extra-action", orchard, replace_rows(receipt(orchard), [*rows(orchard), rows(orchard)[0]]), ("receiptRows",))
    refuse("duplicated-action-repaired-count", orchard,
           replace_rows(receipt(orchard), [rows(orchard)[0], rows(orchard)[0]]), desired_row_error)
    refuse("same-bundle-reordered-actions", orchard, replace_rows(receipt(orchard), list(reversed(rows(orchard)))),
           desired_row_error)

    key_mutant = {**receipt(a), "actionAuthorization": {
        **a.observation, "bindingKey": b.observation["bindingKey"],
    }}
    refuse("wrong-key", a, key_mutant, ("receiptBindingKey",))
    refuse("wrong-context-repaired-job", a, {**receipt(a), "actionAuthorization": {
        **a.observation, "sighash": changed.observation["sighash"],
    }}, ("receiptDigest",))
    refuse("wrong-context-job", a, {**receipt(a), "job": changed.job}, ("receiptJob",))

    # A coupled readback change passes local/native equality in isolation.
    # The independent fixture reader (and Lean recomputing from original bytes)
    # still refuses the wrong value. Neither active verifier is modified here.
    weak_plan = deepcopy(a.result("preflight"))
    weak_plan["actionAuthorization"]["bindingKey"] = b.observation["bindingKey"]
    require(equal(weak_plan["actionAuthorization"], key_mutant["actionAuthorization"]), "coupled mutation setup")
    try:
        match_receipts([a.expected], [key_mutant])
    except ReferenceError as error:
        require(error.role.endswith(".bindingKey"), "coupled mutation refused for unrelated reason")
        results.append({"case": "coupled-readback-agrees-but-source-disagrees", "weakEquality": True,
                        "independentField": error.role})
    else:
        raise CampaignError("the independent expectations accepted the coupled readback mutation")

    # A good native receipt alone cannot accept when real Lean preflight
    # cannot select the supplied (shifted) occurrence. No execute is issued.
    for label, mutate in (("preflight-bypass", False), ("wrong-returned-preflight-key", True)):
        phases = []

        def native(request):
            phases.append(request["command"])
            return peer.call(label, "native", request)

        def local(request):
            phases.append("confirm" if "receipt" in request else "preflight")
            actual = peer.call(label, "local", request)
            if mutate:
                require(equal(actual, a.result("preflight")), f"{label}: original Lean preflight")
                return weak_plan
            return actual

        request = a.request()
        if not mutate:
            request["transactionSpan"]["start"] += 1
        result = verify_action_occurrence(native, local, request)
        code = "preflightReadback" if mutate else "sourceSpan"
        require(result.get("outcome") == "integration_error" and result.get("code") == code
                and phases == (["project", "preflight", "execute"] if mutate else ["project", "preflight"]),
                f"{label}: checked route accepted or used an unexpected gate ({result.get('code')})")
        results.append({"case": label, "observedCode": code, "phases": phases})

    observe_checked(peer, a, receipt(a), label="healthy-after-correspondence-controls")
    return results


def exercise(peer, profile: bytes, cases: list[Case], checked: bool) -> dict:
    hello = peer.call("session", "native", native_request("hello"))
    require(hello.get("schemaVersion") == 2 and hello.get("outcome") == "ok" and hello.get("sourcePin") == ZEBRA
            and hello.get("profileSha256") == PROFILE and hello["capabilities"]["granularPrimitives"] is True,
            "fresh pinned native capability/profile handshake")
    changed = wrong_context(profile, cases[0])
    default = {c.label: observe_default(peer, c) for c in cases}
    invalid = observe_default(peer, changed, valid=False)
    observe_default(peer, cases[0], label="default-healthy-after-wrong-context")
    if checked:
        for case in cases:
            observe_checked(peer, case, default[case.label])
        observe_checked(peer, changed, invalid)
        observe_checked(peer, cases[0], default[cases[0].label], label="checked-healthy-after-wrong-context")
        mutations = controls(peer, cases, default, changed)
    else:
        mutations = []
    close = peer.call("session", "native", native_request("close"))
    require(close == {"schemaVersion": 2, "outcome": "closed"}, "fresh native session closed")

    return {"cases": [{"id": c.label, "height": c.job["height"], "transactionIndex": c.job["txIndex"],
                       "pool": c.observation["pool"], "format": c.observation["format"], "era": c.era,
                       "revision": c.observation["revision"], "balance": c.observation["balance"],
                       "bindingKey": c.observation["bindingKey"], "transactionSpan": c.expected.source_spans["transaction"],
                       "componentSpan": c.expected.source_spans["bundle"], "rawSha256": c.job["rawSha256"],
                       "default": "accepted", "checked": "accepted" if checked else "not-run",
                       "proofs": default[c.label]["proofs"], "spendSignatures": default[c.label]["spendSignatures"],
                       "bindingSignatures": default[c.label]["bindingSignatures"],
                       "pointInputs": 3 * len(c.observation["actions"]),
                       "fieldInputs": 2 * len(c.observation["actions"]) + 1} for c in cases],
            "wrongContext": {"control": "signed V5 expiry-height bit only; block header not re-mined or re-admitted",
                             "rawSha256": changed.job["rawSha256"], "originalDigest": cases[0].observation["sighash"],
                             "changedDigest": changed.observation["sighash"], "nativeCode": invalid["code"],
                             "checkedOutcome": "native_rejected" if checked else "not-run", "healthyContinuation": True},
            "correspondenceControls": mutations}


def provenance() -> dict:
    return {"distribution": "issued V5/V6 script VM capsule", "sourceDirectory": "output/history",
            "originalNative": ORIGINAL_NATIVE, "originalLeanHistoricalWorker": ORIGINAL_WORKER,
            "profileSha256": PROFILE, "zebraRevision": ZEBRA,
            "portableOwner": {"file": OWNER, "sha256": OWNER_SHA256,
                              "projection": "canonical JSONL without accepted historyStage.backend path"},
            "streams": {name: {"originalSha256": original, "sliceSha256": sliced,
                               "originalLinesOneBased": list(LINES[name.split('.', 1)[0]])}
                        for name, (original, sliced) in ORIGIN.items()},
            "checkpointIndex": "H0..105 reconstructed from original prefix project/raw identities, not the full original corpus index"}


def summarize(peer, profile, cases, checked):
    results = exercise(peer, profile, cases, checked)
    events = peer.events
    results["cost"] = {"unit": "per-exchange elapsed wall nanoseconds, including process startup on first exchange; not throughput",
                       "actors": {actor: {"frames": sum(row["actor"] == actor for row in events),
                                          "exchangeWallNs": sum(row["wallNs"] for row in events if row["actor"] == actor)}
                                  for actor in ("native", "local")},
                       "inputCounts": "logical point/field input inventory; not internal additions or scalar multiplication counts"}
    if checked:
        results["cost"]["order"] = "Default ran first and can warm native verifier keys before checked observations; not a speed comparison."
    return results


def omissions(checked: bool) -> list[str]:
    limits = ["No fresh block admission/installed state replay: issued historical owner accepted the selected original blocks; "
              "fresh replay is scoped to the owning Action verification jobs.",
              "Native combined proof/signature verifier does not provide per-equation rejection diagnostics or failed-work counts.",
              "Wrong key is detected as correspondence, not presented to the SDK as an alternate verifier key.",
              "The native receipt contains SDK key equality and reconstructed public rows; sdk_trace.py checks the private queues in a separate instrumented run.",
              "No new proof/signature producer or altered consensus policy; unrelated jobs/raw arithmetic qualification are outside this runner."]
    if not checked:
        limits.append("Lean preflight, checked acceptance and correspondence controls were not executed in native-only mode.")
    return limits


def run(args, checked: bool) -> dict:
    profile, cases = sources(args.inputs)
    actors = ["native", "local"] if checked else ["native"]
    args.output.mkdir()
    native = args.native.resolve(strict=True)
    native_command = [str(native), "--primitives", "--profile", str(args.inputs.resolve() / PROFILE_FILE),
                      "--prefix-index", str(args.inputs.resolve() / PREFIX_FILE)]
    programs = {"native": {**identity(native), "command": [native.name, "--primitives", "--profile", PROFILE_FILE,
                                                           "--prefix-index", PREFIX_FILE]}}
    with ExitStack() as resources:
        peers = {"native": Child(resources, args.output, "native", native_command, None, args.timeout)}
        if checked:
            # Preserve the launcher name (elan selects its tool from argv[0]).
            local = args.local.absolute()
            cwd = (args.local_cwd or Path.cwd()).resolve(strict=True)
            require(all(not Path(token).is_absolute() for token in args.local_arg), "absolute local argument in portable evidence")
            programs["local"] = {**identity(local), "command": [local.name, *args.local_arg]}
            if args.local_source:
                source = args.local_source.resolve(strict=True)
                programs["local"]["source"] = {**identity(source), "file": source.relative_to(cwd).as_posix()}
            peers["local"] = Child(resources, args.output, "local", [str(local), *args.local_arg], cwd, args.timeout)
        peer = Capture(peers, resources.enter_context((args.output / EVENTS).open("wb")))
        outcomes = summarize(peer, profile, cases, checked)
        for child in peers.values():
            child.finish()
    artifacts = [EVENTS, *(f"{actor}.{part}.raw" for actor in actors for part in ("stdin", "stdout", "stderr"))]
    for actor in actors:
        require((args.output / f"{actor}.stderr.raw").stat().st_size == 0, f"{actor} emitted unexpected diagnostics")
    report = {"schemaVersion": 1, "mode": "checked" if checked else "native", "provenance": provenance(),
              "programs": programs, "machine": {"os": platform.system(), "arch": platform.machine(),
                                                 "release": platform.release(), "python": platform.python_version()},
              "artifacts": {name: identity(args.output / name) for name in artifacts},
              "omissions": omissions(checked), "results": outcomes}
    (args.output / REPORT).write_bytes(wire(report))
    return outcomes


def check_programs(report: dict, role: str, binary: dict, worker: dict) -> None:
    """Bind the capture to a selected build, not just another run with equal streams."""
    native = {k: binary[k] for k in ("bytes", "sha256")}
    native["command"] = ["historical-canopy-reference", "--primitives", "--profile", PROFILE_FILE,
                         "--prefix-index", PREFIX_FILE]
    require(report["mode"] == "checked", f"{role} capture mode")
    require(equal(report["programs"]["native"], native), f"{role} native program identity")
    require(equal(report["programs"]["local"], worker), f"{role} local worker identity")


def verify(inputs: Path, output: Path, *, selected: tuple[str, dict, dict] | None = None) -> dict:
    """Replay streams; portable build-bound callers also supply role, binary and launcher."""
    profile, cases = sources(inputs)
    report = frame((output / REPORT).read_bytes())
    require(report.get("schemaVersion") == 1 and report.get("mode") in ("native", "checked")
            and equal(report.get("provenance"), provenance()), "report schema/mode/provenance")
    checked = report["mode"] == "checked"
    actors = ["native", "local"] if checked else ["native"]
    expected = {EVENTS, *(f"{actor}.{part}.raw" for actor in actors for part in ("stdin", "stdout", "stderr"))}
    require(set(report["artifacts"]) == expected, "artifact inventory")
    for artifact, info in report["artifacts"].items():
        require(equal(identity(output / artifact), info), f"artifact identity: {artifact}")
    require(all(report["artifacts"][f"{actor}.stderr.raw"]["bytes"] == 0 for actor in actors), "retained diagnostics")
    require(equal(report["omissions"], omissions(checked)) and set(report["programs"]) == set(actors), "coverage/program inventory")
    if selected is not None:
        check_programs(report, *selected)
    with ExitStack() as resources:
        peer = Replay(resources, output, actors)
        outcomes = summarize(peer, profile, cases, checked)
        peer.finish()
    require(equal(outcomes, report["results"]), "omitted or substituted case result inventory")
    return {"mode": report["mode"], "cases": len(outcomes["cases"]), "controls": len(outcomes["correspondenceControls"]),
            "reconsumed": True}


def challenge(inputs: Path, output: Path, *, selected: tuple[str, dict, dict] | None = None) -> dict:
    """Challenge the same reader after repairing mutated manifest file hashes."""
    verified = verify(inputs, output, selected=selected)
    original = frame((output / REPORT).read_bytes())
    outcomes = []

    with TemporaryDirectory(dir=output.parent) as tmp:
        path = Path(tmp)
        for name in original["artifacts"]:
            shutil.copyfile(output / name, path / name)

        def probe(label, report, reason):
            (path / REPORT).write_bytes(wire(report))
            try:
                verify(inputs, path, selected=selected)
            except CampaignError as error:
                require(reason in str(error), f"{label}: reader refused at unrelated boundary ({error})")
                outcomes.append({"case": label, "readerRefusal": str(error)})
            else:
                raise CampaignError(f"{label}: reader accepted altered evidence")

        report = deepcopy(original)
        report["results"]["cases"].pop(0)
        probe("reader-omitted-occurrence", report, "case result inventory")
        report = deepcopy(original)
        first, second = report["results"]["cases"][:2]
        first["bindingKey"] = second["bindingKey"]
        probe("reader-substituted-key-repaired-case-identity", report, "case result inventory")

        if verified["mode"] == "checked":
            report = deepcopy(original)
            events = frames(path / EVENTS)
            event_index = next(i for i, event in enumerate(events) if event["actor"] == "local")
            local_in = path / "local.stdin.raw"
            local_out = path / "local.stdout.raw"
            for side in (local_in, local_out):
                raw = side.read_bytes()
                side.write_bytes(raw[raw.index(b"\n") + 1:])
            del events[event_index]
            (path / EVENTS).write_bytes(b"".join(map(wire, events)))
            for name in (local_in.name, local_out.name, EVENTS):
                report["artifacts"][name] = identity(path / name)
            probe("reader-bypassed-local-preflight-repaired-seals", report, "omitted, reordered or substituted local exchange")

    return {"mode": verified["mode"], "controls": outcomes}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    source = sub.add_parser("stage")
    source.add_argument("issued", type=Path)
    source.add_argument("output", type=Path)
    for name in ("native", "run", "verify", "challenge"):
        command = sub.add_parser(name)
        command.add_argument("inputs", type=Path)
        command.add_argument("output", type=Path)
        if name in ("native", "run"):
            command.add_argument("--native", type=Path, required=True)
            command.add_argument("--timeout", type=float, default=120.0, help="per response/exit deadline in seconds")
        if name == "run":
            command.add_argument("--local", type=Path, required=True)
            command.add_argument("--local-arg", action="append", default=[])
            command.add_argument("--local-cwd", type=Path)
            command.add_argument("--local-source", type=Path)
    args = parser.parse_args()
    try:
        if args.command == "stage":
            stage(args.issued, args.output)
            _, cases = sources(args.output)
            result = {"staged": [c.label for c in cases]}
        elif args.command == "verify":
            result = verify(args.inputs, args.output)
        elif args.command == "challenge":
            result = challenge(args.inputs, args.output)
        else:
            require(0 < args.timeout < 3600, "finite positive response deadline required")
            result = run(args, args.command == "run")
    except (CampaignError, OSError, ValueError, KeyError) as error:
        parser.exit(1, f"history qualification: {error}\n")
    print(wire(result).decode().rstrip())


if __name__ == "__main__":
    main()
