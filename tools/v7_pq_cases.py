"""Deterministic typed-coin requests for ZIP 273 authorization qualification."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

import fees_cases
import typed_coin_cases as typed
import v7_transparent_cases as tr
import v7_legacy_cases as legacy
import v7_pq_reference as ref
import v7_digest_json as strict

FIXTURES = Path(__file__).resolve().parents[1] / "fixtures/v7-pq/signatures.json"


def push(data):
    n = len(data)
    if n == 0:
        return b"\x00"
    if n == 1 and 1 <= data[0] <= 16:
        return bytes([0x50 + data[0]])
    if data == b"\x81":
        return b"\x4f"
    if n < 76:
        return bytes([n]) + data
    if n <= 255:
        return b"\x4c" + bytes([n]) + data
    if n <= 65535:
        return b"\x4d" + n.to_bytes(2, "little") + data
    return b"\x4e" + n.to_bytes(4, "little") + data


def make(
    body,
    args=(),
    *,
    script=None,
    lock=0,
    sequence=0xFFFFFFFE,
    mixed=False,
    mismatch=False,
    info=b"\0",
):
    q = legacy._base()
    coin = typed._coin(90, 20, kind="pq", created=499, version=7)
    coin["commitment"] = ref.commitment(body if not mismatch else body + b"\x00").hex()
    q["entries"] = [typed._entry(coin)]
    ins = []
    unlocks = []
    if mixed:
        lc = typed._coin(71, 20)
        q["entries"].insert(0, typed._entry(lc))
        ins = [legacy._input(lc)]
        unlocks = [b""]
    pins = [legacy._input(coin, sequence)]
    unlocks.append(
        script if script is not None else b"".join(map(push, args)) + push(body)
    )
    typed._add(
        q,
        legacy._tx(
            ins,
            [tr.legacy(20 + 20 * bool(mixed), b"\x51")],
            pins,
            unlocks,
            lock=lock,
            infos=[b"\0"] * len(ins) + [info],
        ),
    )
    return q


def script_boundary(n):
    body = b"\x75" * 23 + b"\x51"
    prefix = push(b"x" * 7812) * 22
    remainder = n - len(prefix) - len(push(body))
    script = prefix + push(b"x" * (remainder - 3)) + push(body)
    assert len(script) == n
    return dict(make(body, script=script), id="pq-script-" + str(n))


def rows():
    result = []

    def add(name, family, q):
        q = deepcopy(q)
        q["id"] = name
        result.append((name, family, q))

    def case(name, family, body, args=(), **kw):
        add("pq-" + name, family, make(body, args, **kw))

    key = b"K" * 40
    big = b"X" * 521
    case("no-check", "inventory", b"\x51")
    add("pq-no-inputs", "inventory", legacy._base())
    case("commitment-mismatch", "commitment", b"\x51", mismatch=True)
    case("mixed-no-check", "inventory", b"\x51", mixed=True)
    across = legacy._base()
    across_coins = [
        typed._coin(90 + i, 20, kind="pq", created=499, version=7) for i in range(2)
    ]
    for coin in across_coins:
        coin["commitment"] = ref.commitment(b"\x51").hex()
    across["entries"] = [typed._entry(coin) for coin in across_coins]
    for coin in across_coins:
        typed._add(
            across,
            legacy._tx(
                [], [tr.legacy(20, b"\x51")], [legacy._input(coin)], [push(b"\x51")]
            ),
        )
    add("pq-same-body-occurrences", "inventory", across)
    selection = make(b"\x51")
    selection["transactions"][1]["selection"] = {
        "type": 0,
        "variant": 0,
        "kind": "legacy",
        "index": 99,
    }
    add("pq-selection-cannot-filter", "inventory", selection)
    bad = make(b"\x51")
    coin = bad["entries"][0]["coin"]
    bad["transactions"][1]["source"] = legacy._branch(
        typed._source(
            tr.envelope(
                tr.payload(pins=[legacy._input(coin)], pouts=[tr.pq(20, 1, 1)]),
                tr.record(b"\0", push(b"\x51")),
            )
        )
    )
    add("pq-output-undefined-pair", "source", bad)
    bad = make(b"\x51")
    bad["entries"][0]["coin"]["scheme"] = "2"
    add("pq-stored-unknown-scheme", "source", bad)
    inactive = make(b"\x51")
    inactive["context"]["activation"] = None
    inactive["funding"]["cut"]["activation"] = None
    add("pq-inactive", "source", inactive)
    coinbase = legacy._base()
    coinbase["transactions"][0]["source"] = legacy._branch(
        typed._tx(pouts=[tr.pq(8)], delta=-8, coinbase=True)
    )
    add("pq-coinbase-creation", "source", coinbase)
    coinbase_input = legacy._base()
    coin = typed._coin(90, 20, kind="pq", created=499, version=7)
    coin["commitment"] = ref.commitment(b"\x51").hex()
    coinbase_input["entries"] = [typed._entry(coin)]
    raw = tr.envelope(
        tr.payload(pins=[legacy._input(coin)], outs=[tr.legacy(8, b"\x51")]),
        tr.record(b"\x00", push(b"\x51")),
        delta=-8,
        extra_effects=[("1", "0", fees_cases.cb(500, 10, ((0, 2),)).hex())],
        extra_deltas=[("1", "0", "8")],
    )
    coinbase_input["transactions"][0]["source"] = legacy._branch(typed._source(raw))
    add("pq-coinbase-input", "source", coinbase_input)
    for created in (500, 501):
        spend = make(b"\x51")
        spend["context"]["height"] = "600"
        spend["context"]["parent"] = "599"
        spend["funding"]["cut"] = deepcopy(spend["context"])
        spend["entries"][0]["coin"]["coinbase"] = True
        spend["entries"][0]["coin"]["created"] = str(created)
        raw = tr.envelope(
            tr.payload(outs=[tr.legacy(8, b"\x51")]),
            delta=-8,
            extra_effects=[("1", "0", fees_cases.cb(600, 10, ((0, 2),)).hex())],
            extra_deltas=[("1", "0", "8")],
        )
        spend["transactions"][0]["source"] = legacy._branch(typed._source(raw))
        add("pq-coinbase-spend-" + str(created), "source", spend)
    for n in (0, 1, 16, 17, 75, 76, 255, 256, 520, 521, 7812, 7813):
        data = bytes([0x42]) * n
        case("argument-" + str(n), "push", b"\x75\x51", [data])
    for name, script in [
        ("zero", b""),
        ("reserved", b"\x50"),
        ("nonminimal-zero", b"\x4c\x00"),
        ("nonminimal-one", b"\x01\x01"),
        ("nonminimal-pushdata1", b"\x4c\x02ab" + push(b"\x75\x51")),
        ("nonminimal-pushdata2", b"\x4d\x4c\x00" + b"a" * 76 + push(b"\x75\x51")),
        (
            "nonminimal-pushdata4",
            b"\x4e\x00\x01\x00\x00" + b"a" * 256 + push(b"\x75\x51"),
        ),
        ("truncated-push", b"\x4d\x02"),
        ("reserved-data", push(b"\x50") + push(b"\x75\x51")),
        # The 1,000th push parses; the cleanup then exceeds the opcode limit.
        ("1000-opcount", b"\x00" * 999 + push(b"\x6d" * 499 + b"\x75\x51")),
        ("1001", b"\x00" * 1000 + push(b"\x51")),
    ]:
        body = (
            b"\x6d" * 499 + b"\x75\x51"
            if name == "1000-opcount"
            else b"\x75\x51"
            if name
            in (
                "reserved-data",
                "nonminimal-pushdata1",
                "nonminimal-pushdata2",
                "nonminimal-pushdata4",
            )
            else b"\x51"
        )
        case("push-" + name, "push", body, script=script)
    # The long literals occur only in a skipped branch; each stays within 520.
    for n in (10000, 10001):
        payload = b"".join(push(b"x" * 520) for _ in range(19))
        remainder = n - len(payload) - 4
        body = b"\x00\x63" + payload + push(b"x" * (remainder - 1)) + b"\x68\x51"
        case("body-" + str(n), "bounds", body)
    for n in (174080, 174081):
        add("pq-script-" + str(n), "bounds", script_boundary(n))
    for op in (
        0xAC,
        0xAD,
        0xAE,
        0xAF,
        0xA6,
        0xA7,
        0xA9,
        0x6E,
        0x6F,
        0x78,
        0x70,
        0x79,
        0x7D,
    ):
        case(
            "forbidden-%02x" % op, "forbidden", b"\x00\x63" + bytes([op]) + b"\x68\x51"
        )
    case("forbidden-pushed", "forbidden", push(b"\xac") + b"\x75\x51")
    case("no-redeem-phase", "execution", b"\x75\x51", [b"\x6a"])
    case("zero-push-false", "execution", b"")
    case("opcount-201", "execution", b"\x61" * 201 + b"\x51")
    case("opcount-202", "execution", b"\x61" * 202 + b"\x51")
    for opcode in (0x61, 0xB0, *range(0xB2, 0xBA)):
        case("nop-%02x" % opcode, "execution", bytes([opcode]) + b"\x51")
    for value in (b"", b"\x81", *[bytes([x]) for x in range(1, 17)]):
        case("numeric-push-" + (value.hex() or "zero"), "push", b"\x75\x51", [value])
    for opcode, algorithm in ((0xA8, "sha256"), (0xAA, "hash256")):
        case(
            algorithm,
            "hash",
            bytes([opcode]) + push(ref.legacy.digest(algorithm, b"abc")) + b"\x87",
            [b"abc"],
        )
    case("skipped-nonminimal", "minimal", b"\x00\x63\x01\x01\x68\x51")
    case("executed-nonminimal", "minimal", b"\x01\x01")
    case("nonminimal-number", "minimal", b"\x8b", [b"\x00"])
    for op in (0x63, 0x64):
        # Both branches leave the same stack. Permissive truthiness would
        # therefore accept 0x02 instead of merely failing later at cleanstack.
        body = bytes([op]) + b"\x68\x51"
        case("if-%02x-invalid" % op, "conditional", body, [b"\x02"])
        case("if-%02x-empty" % op, "conditional", body, [b""])
        case("if-%02x-one" % op, "conditional", body, [b"\x01"])
    case("altstack", "stack", b"\x6b\x51", [b"\x02"])
    case("cleanstack", "stack", b"\x51", [b"\x02"])
    # The source grammar admits at most 999 arguments plus the body; this
    # reaches exactly 1000 items and is refused only by final cleanstack.
    case("final-cleanstack-1000-items", "stack", b"\x51", [b""] * 999)
    case("post-op-item-limit", "stack", b"\x76\x76", [b""] * 999)
    case("skipped-literal-520", "bounds", b"\x00\x63" + push(b"x" * 520) + b"\x68\x51")
    case("skipped-literal-521", "bounds", b"\x00\x63" + push(b"x" * 521) + b"\x68\x51")
    case("equal-bytes", "comparison", b"\x87", [b"ab", b"ab"])
    case("unequal-bytes", "comparison", b"\x87\x91", [b"ab", b"ac"])
    case("equalverify-bytes", "comparison", b"\x88\x51", [b"ab", b"ab"])
    case("equalverify-failure", "comparison", b"\x88\x51", [b"ab", b"ac"])
    for op, count, cleanup in [
        (0x76, 1, b"\x6d"),
        (0x73, 1, b"\x6d"),
        (0xA8, 1, b"\x75"),
        (0xAA, 1, b"\x75"),
        (0x69, 1, b""),
        (0x87, 2, b"\x75"),
        (0x88, 2, b""),
        (0x7C, 2, b"\x6d"),
        (0x7B, 3, b"\x6d\x75"),
        (0x72, 4, b"\x6d\x6d"),
        (0x71, 6, b"\x6d\x6d\x6d"),
    ]:
        args = [big] * count if op in (0x87, 0x88) else [big] + [b"\x01"] * (count - 1)
        case("size-%02x" % op, "operand-size", bytes([op]) + cleanup + b"\x51", args)
        small = (
            [b"X" * 520] * count
            if op in (0x87, 0x88)
            else [b"X" * 520] + [b"\x01"] * (count - 1)
        )
        case(
            "size-520-%02x" % op, "operand-size", bytes([op]) + cleanup + b"\x51", small
        )
    case("ifdup-false-large", "operand-size", b"\x73\x75\x51", [bytes(521)])
    case("ifdup-false-520", "operand-size", b"\x73\x75\x51", [bytes(520)])
    case("roll-zero", "operand-size", b"\x00\x7a\x75\x51", [big])
    case("roll-one", "operand-size", b"\x51\x7a\x75\x75\x51", [big, b"\x01"])
    case("large-drop", "operand-size", b"\x75\x51", [bytes(7812)])
    for opcode in (0xBA, 0xBB, 0xBC):
        body = (
            push(key)
            + bytes([opcode])
            + (
                b"\x91"
                if opcode == 0xBA
                else b"\x51"
                if opcode == 0xBB
                else b"\x00\x9c"
            )
        )
        args = [b""] + ([b""] if opcode == 0xBC else [])
        case("empty-%02x" % opcode, "signature", body, args)
        case(
            "empty-bad-key-%02x" % opcode,
            "signature",
            push(b"bad") + body[len(push(key)) :],
            args,
        )
    case("empty-checksig", "signature", push(key) + b"\xba\x91", [b""])
    case("add-nonminimal", "signature", push(key) + b"\xbc", [b"", b"\x00"])
    case("invalid-not", "signature", push(key) + b"\xba\x91", [bytes(7812)])
    case("invalid-width", "signature", push(key) + b"\xba\x91", [b"x" * 7811])
    case("budget-20", "budget", b"\x75" * 20 + b"\x51", [bytes(7812)] * 20)
    case("budget-21", "budget", b"\x75" * 21 + b"\x51", [bytes(7812)] * 21)
    case("budget-exhausted", "budget", push(key) + b"\xba", [b"x"])
    case("dead-check", "budget", b"\x00\x63\xba\xbb\xbc\x68\x51")
    case("dead-charged", "budget", b"\x75\x00\x63\xba\xbb\xbc\x68\x51", [bytes(7812)])
    case("malformed-after-check", "budget", b"\x00\x63\xba\x68\x4c")
    case("cltv-accept", "cltv", b"\x51\xb1\x75\x51", lock=1)
    case("cltv-final", "cltv", b"\x51\xb1\x75\x51", lock=1, sequence=0xFFFFFFFF)
    case("cltv-low", "cltv", b"\x52\xb1\x75\x51", lock=1)
    case("unsupported-info", "source", b"\x51", info=b"\x01")
    fixtures = strict.load(FIXTURES)
    for kind, entry in fixtures["cases"].items():
        key = bytes.fromhex(entry["key"])
        sigs = [bytes.fromhex(x) for x in entry["signatures"]]
        if kind == "threshold":
            second = bytes.fromhex(entry["secondKey"])
            add("pq-signed-threshold", "signed", threshold(key, second, sigs))
            add("pq-threshold-missing-check", "signature", threshold(key, second, [sigs[0], b""]))
            add("pq-threshold-swapped", "signature", threshold(key, second, sigs[::-1]))
            continue
        if kind == "repeated":
            sigs *= 2
        elif kind.startswith("cap-"):
            sigs *= int(kind.split("-")[1])
        add("pq-signed-" + kind, "signed", signed_request(kind, key, sigs))
        if kind == "repeated":
            bad = bytearray(sigs[0])
            bad[0] ^= 1
            add(
                "pq-late-refusal",
                "signature",
                signed_request(kind, key, [sigs[0], bytes(bad)]),
            )
        if kind == "single":
            bad = bytearray(sigs[0])
            bad[0] ^= 1
            add(
                "pq-invalid-not-signed",
                "signature",
                signed_request("invalid-not", key, [bytes(bad)]),
            )
            add(
                "pq-signed-context-substitution",
                "signature",
                signed_request("mixed", key, sigs),
            )
        if kind == "two-pq":
            add(
                "pq-wrong-local-message",
                "signature",
                signed_request(kind, key, list(reversed(sigs))),
            )
    return result


def refusal_inventory(case_rows, expected):
    """Return fixed target-stage witnesses, their event prefixes and controls.

    The next request is a separate valid request for a persistent probe, not
    a claim that the refused proposal installed any state.
    """
    responses = {ident: result for (ident, _, _), result in zip(case_rows, expected, strict=True)}
    family_controls = {
        "commitment": "pq-no-check", "push": "pq-argument-7812",
        "bounds": "pq-body-10000", "forbidden": "pq-forbidden-pushed",
        "execution": "pq-opcount-201", "minimal": "pq-skipped-nonminimal",
        "conditional": "pq-if-63-one", "stack": "pq-no-check",
        "comparison": "pq-equalverify-bytes", "operand-size": "pq-large-drop",
        "signature": "pq-signed-single", "budget": "pq-budget-20",
        "cltv": "pq-cltv-accept", "signed": "pq-signed-single",
    }
    specific_controls = {
        "pq-push-zero": "pq-no-check", "pq-push-reserved": "pq-push-reserved-data",
        "pq-push-nonminimal-zero": "pq-numeric-push-zero",
        "pq-push-nonminimal-one": "pq-numeric-push-01",
        "pq-push-nonminimal-pushdata1": "pq-argument-75",
        "pq-push-nonminimal-pushdata2": "pq-argument-76",
        "pq-push-nonminimal-pushdata4": "pq-argument-256",
        "pq-push-1000-opcount": "pq-opcount-201", "pq-push-1001": "pq-no-check",
        "pq-zero-push-false": "pq-no-check", "pq-nonminimal-number": "pq-empty-bc",
        "pq-add-nonminimal": "pq-empty-bc", "pq-empty-bad-key-bc": "pq-empty-bc",
        "pq-empty-bad-key-ba": "pq-empty-ba", "pq-empty-bad-key-bb": "pq-signed-repeated",
        "pq-empty-bb": "pq-signed-repeated", "pq-malformed-after-check": "pq-dead-check",
        "pq-budget-exhausted": "pq-empty-checksig",
        "pq-if-63-invalid": "pq-if-63-one", "pq-if-64-invalid": "pq-if-64-empty",
        "pq-ifdup-false-large": "pq-ifdup-false-520", "pq-roll-one": "pq-roll-zero",
        "pq-argument-7813": "pq-argument-7812",
        "pq-script-174081": "pq-script-174080",
        "pq-body-10001": "pq-body-10000", "pq-skipped-literal-521": "pq-skipped-literal-520",
        "pq-opcount-202": "pq-opcount-201", "pq-late-refusal": "pq-signed-repeated",
        "pq-threshold-missing-check": "pq-signed-threshold",
        "pq-threshold-swapped": "pq-signed-threshold",
        "pq-wrong-local-message": "pq-signed-two-pq",
        "pq-signed-cap-21": "pq-signed-cap-20",
    }
    for op in ("76", "73", "a8", "aa", "69", "87", "88", "7c", "7b", "72", "71"):
        specific_controls["pq-size-" + op] = "pq-size-520-" + op
    targets = {
        "pq-push-1000-opcount": ("instruction", "opCount", 201),
        "pq-push-1001": ("parse", "pushCount", None),
        "pq-post-op-item-limit": ("instruction", "stackSize", 1),
        "pq-body-10001": ("parse", "bodySize", None),
        "pq-script-174081": ("parse", "scriptSize", None),
        "pq-argument-7813": ("parse", "argumentSize", None),
        "pq-if-63-invalid": ("instruction", "conditional", 0),
        "pq-if-64-invalid": ("instruction", "conditional", 0),
        "pq-ifdup-false-large": ("instruction", "elementSize", 0),
        "pq-cleanstack": ("final", "falseTop", None),
        "pq-final-cleanstack-1000-items": ("final", "falseTop", None),
    }
    inventory = []
    for ident, family, _ in case_rows:
        response = responses[ident]
        if response.get("error") != "script":
            continue
        record = response["attempts"][-1]
        failure = record["failure"]
        if ident in targets and (failure["phase"], failure["reason"], failure["pc"]) != targets[ident]:
            raise ValueError(f"{ident}: changed target stage")
        control = specific_controls.get(ident, family_controls[family])
        if responses[control].get("scope") != "conditional-pq":
            raise ValueError(f"{control}: expected preserved control")
        events = [event for attempt in response["attempts"] for event in attempt["events"]]
        # A false verification is the failing operation, not a prior event.
        if (events and events[-1]["operation"] == "verify" and not events[-1]["accepted"]
                and events[-1]["pc"] == failure["pc"]):
            events.pop()
        if ident == "pq-late-refusal" and (
                len(events) != 1 or events[0]["operation"] != "verify"
                or not events[0]["accepted"] or failure !=
                dict(phase="instruction", reason="verify", pc=83)):
            raise ValueError(f"{ident}: changed late refusal")
        inventory.append(dict(id=ident, rule=family + ":" + failure["reason"],
                              **failure, occurrence=record["occurrence"], input=record["index"],
                              eventPrefix=events, control=control,
                              followingValid="pq-no-check"))
    return inventory


def threshold(first, second, signatures):
    body = push(first) + b"\xba" + push(second) + b"\xbc\x52\x9c"
    return make(body, list(reversed(signatures)))


def signed_request(kind, key, signatures):
    """Build requests from frozen public fixtures; no signing takes place here."""
    if kind == "two-pq":
        q = legacy._base()
        coins = [
            typed._coin(90 + i, 20, kind="pq", created=499, version=7) for i in range(2)
        ]
        bodies = [push(key) + b"\xba", push(key) + b"\xba\x61"]
        for c, body in zip(coins, bodies):
            c["commitment"] = ref.commitment(body).hex()
        q["entries"] = [typed._entry(c) for c in coins]
        scripts = [push(s) + push(body) for s, body in zip(signatures, bodies)]
        typed._add(
            q,
            legacy._tx(
                [], [tr.legacy(40, b"\x51")], [legacy._input(c) for c in coins], scripts
            ),
        )
        return q
    if kind in ("single", "mixed", "invalid-not", "wrong-context"):
        body = push(key) + b"\xba" + (b"\x91" if kind == "invalid-not" else b"")
        return make(body, signatures, mixed=kind == "mixed")
    if kind == "repeated":
        body = push(key) + b"\xbb" + push(key) + b"\xba"
        return make(body, list(reversed(signatures)))
    if kind in ("cap-20", "cap-21"):
        count = int(kind.split("-")[1])
        body = (push(key) + b"\xbb") * (count - 1) + push(key) + b"\xba"
        return make(body, list(reversed(signatures)))
    raise ValueError(kind)


def generate(binary):
    """Freeze test-only factory output for source-derived messages.

    Run: python3 tools/v7_pq_cases.py --generate /path/to/bonsai-native
    Build with --features fixture-factory. Both seeds (37 and 38) are public.
    """
    with subprocess.Popen(
        [binary, "fixture"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    ) as proc:
        _generate(proc)


def _generate(proc):
    import typed_coin_reference as coins

    cache = {}

    def factory(message, context=ref.CONTEXT, seed=37):
        cache_key = (message, context, seed)
        if cache_key in cache:
            return cache[cache_key]
        request = {"seed": seed, "message": message.hex(), "context": context.hex()}
        proc.stdin.write(json.dumps(request) + "\n")
        proc.stdin.flush()
        reply = proc.stdout.readline()
        if not reply:
            raise RuntimeError("fixture factory exited without a reply")
        cache[cache_key] = strict.loads(reply)
        return cache[cache_key]

    key = bytes.fromhex(factory(b"")["key"])
    second = bytes.fromhex(factory(b"", seed=38)["key"])
    cases = {}
    for kind in (
        "single",
        "mixed",
        "repeated",
        "threshold",
        "two-pq",
        "cap-20",
        "cap-21",
        "wrong-context",
        "invalid-not",
    ):
        count = (
            int(kind.split("-")[1])
            if kind.startswith("cap-")
            else 2
            if kind in ("repeated", "threshold", "two-pq")
            else 1
        )
        q = (threshold(key, second, [b"", b""]) if kind == "threshold"
             else signed_request(kind, key, [b""] * count))
        proposal = coins.expected(q)
        if "error" in proposal:
            raise ValueError((kind, proposal))
        messages = [
            bytes.fromhex(s["digest"])
            for s in proposal["rows"][1]["signing"]["signatures"]
            if s["kind"] == "pq"
        ]
        signatures = []
        context = b"ZcashX" if kind == "wrong-context" else ref.CONTEXT
        for message in messages:
            reply = factory(message, context)
            if bytes.fromhex(reply["key"]) != key:
                raise ValueError("factory key changed")
            signatures.append(reply["signature"])
        cases[kind] = {
            "key": key.hex(),
            "messages": [m.hex() for m in messages],
            "context": context.hex(),
            "signatures": signatures,
            "expectedCheck": kind != "wrong-context",
            "expectedScript": kind not in ("wrong-context", "invalid-not", "cap-21"),
        }
        if kind == "threshold":
            cases[kind]["secondKey"] = second.hex()
            signatures.append(factory(messages[0], seed=38)["signature"])
    FIXTURES.parent.mkdir(parents=True, exist_ok=True)
    FIXTURES.write_text(
        json.dumps(
            {
                "provenance": {
                    "repository": "https://github.com/valargroup/bonsai",
                    "revision": "a501c23f777b02e37f31af8c46231b5f0ce5f46f",
                    "seeds": [37, 38],
                    "generation": "cargo +1.98.1 build --locked --manifest-path crates/bonsai-native/Cargo.toml --release --features fixture-factory; python3 tools/v7_pq_cases.py --generate crates/bonsai-native/target/release/bonsai-native",
                    "notice": "Public deterministic qualification material; never use for real funds.",
                },
                "cases": cases,
            },
            indent=2,
        )
        + "\n"
    )


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] != "--generate":
        raise SystemExit("usage: v7_pq_cases.py --generate BINARY")
    generate(sys.argv[2])
