"""Independent ZIP 273 source and execution reference for typed-coin requests."""

from copy import deepcopy
import hashlib

import typed_coin_reference as coins
import v7_legacy_reference as legacy

EPOCH = legacy.EPOCH
CONTEXT = b"ZcashT"


def commitment(body):
    return hashlib.blake2b(body, digest_size=32, person=b"ZcashIP273Script").digest()


def minimal(op, data):
    n = len(data)
    if n == 0:
        return op == 0
    if n == 1 and (1 <= data[0] <= 16 or data[0] == 0x81):
        return False
    return op == (n if n < 76 else 0x4C if n <= 255 else 0x4D if n <= 65535 else 0x4E)


def numeric(v, limit=4):
    if len(v) > limit or (
        v and (v[-1] & 0x7F) == 0 and (len(v) == 1 or not v[-2] & 0x80)
    ):
        raise legacy.Failure("number")
    return legacy.number(v, limit)


def parse(script, expected):
    pushes = []
    for _, _, op, data in legacy.instructions(script):
        if data is not None:
            if not minimal(op, data):
                raise legacy.Failure("push")
        elif op == 0x4F:
            data = b"\x81"
        elif 0x51 <= op <= 0x60:
            data = bytes([op - 0x50])
        else:
            raise legacy.Failure("push")
        pushes.append(data)
    if not 1 <= len(pushes) <= 1000 or len(script) > 174080:
        raise legacy.Failure("push")
    if any(len(x) > 7812 for x in pushes[:-1]) or len(pushes[-1]) > 10000:
        raise legacy.Failure("size")
    if commitment(pushes[-1]) != expected:
        raise legacy.Failure("commitment")
    return pushes[:-1], pushes[-1]


def execute(args, body, length, locktime, sequence, message):
    stack, alt, cond, events = list(args), [], [], []
    disabled = (
        set(range(0x7E, 0x82))
        | set(range(0x83, 0x87))
        | {0x8D, 0x8E, 0xAB}
        | set(range(0x95, 0x9A))
    )
    forbidden = {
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
    }
    count = charged = ordinal = 0
    budget = min(length // 7812, 20)

    def fail():
        raise legacy.Failure("rejected")

    def need(n, s=stack):
        if len(s) < n:
            fail()

    def limits():
        if (
            len(stack) + len(alt) > 1000
            or sum(map(len, stack)) + sum(map(len, alt)) > 1048576
        ):
            fail()

    def sized(n):
        need(n)
        if any(len(x) > 520 for x in stack[-n:]):
            fail()

    try:
        limits()
        for pc, _, op, data in legacy.instructions(body):
            if data is not None and len(data) > 520:
                fail()
            if op > 0x60:
                count += 1
                if count > 201:
                    fail()
            if op in disabled or op in forbidden:
                fail()
            active = all(cond)
            if data is not None:
                if active:
                    if not minimal(op, data):
                        fail()
                    stack.append(data)
            elif op in (0x63, 0x64):
                if active:
                    need(1)
                    v = stack.pop()
                    if v not in (b"", b"\x01"):
                        fail()
                    cond.append((v == b"\x01") != (op == 0x64))
                else:
                    cond.append(False)
            elif op in (0x65, 0x66):
                fail()
            elif op == 0x67:
                if not cond:
                    fail()
                cond[-1] = not cond[-1]
            elif op == 0x68:
                if not cond:
                    fail()
                cond.pop()
            elif not active:
                pass
            elif op == 0x4F or 0x51 <= op <= 0x60:
                stack.append(legacy.encode(-1 if op == 0x4F else op - 0x50))
            elif op in (0x61, 0xB0) or 0xB2 <= op <= 0xB9:
                pass
            elif op == 0xB1:
                need(1)
                n = numeric(stack[-1], 5)
                if (
                    n < 0
                    or (n < 500000000) != (locktime < 500000000)
                    or n > locktime
                    or sequence == 0xFFFFFFFF
                ):
                    fail()
            elif op == 0x69:
                sized(1)
                if not legacy.truth(stack.pop()):
                    fail()
            elif op == 0x6A:
                fail()
            elif op == 0x6B:
                need(1)
                alt.append(stack.pop())
            elif op == 0x6C:
                need(1, alt)
                stack.append(alt.pop())
            elif op == 0x6D:
                need(2)
                del stack[-2:]
            elif op == 0x71:
                sized(6)
                stack[-6:] = stack[-4:] + stack[-6:-4]
            elif op == 0x72:
                sized(4)
                stack[-4:] = stack[-2:] + stack[-4:-2]
            elif op == 0x73:
                sized(1)
                if legacy.truth(stack[-1]):
                    stack.append(stack[-1])
            elif op == 0x74:
                stack.append(legacy.encode(len(stack)))
            elif op == 0x75:
                need(1)
                stack.pop()
            elif op == 0x76:
                sized(1)
                stack.append(stack[-1])
            elif op == 0x77:
                need(2)
                del stack[-2]
            elif op == 0x7A:
                need(1)
                n = numeric(stack.pop())
                if n < 0 or n >= len(stack):
                    fail()
                if n:
                    sized(n + 1)
                    stack.append(stack.pop(-n - 1))
            elif op == 0x7B:
                sized(3)
                stack.append(stack.pop(-3))
            elif op == 0x7C:
                sized(2)
                stack[-2], stack[-1] = stack[-1], stack[-2]
            elif op == 0x82:
                need(1)
                stack.append(legacy.encode(len(stack[-1])))
            elif op in (0x87, 0x88):
                sized(2)
                b, a = stack.pop(), stack.pop()
                if op == 0x88:
                    if a != b:
                        fail()
                else:
                    stack.append(legacy.encode(a == b))
            elif op in (0x8B, 0x8C, 0x8F, 0x90, 0x91, 0x92):
                need(1)
                a = numeric(stack.pop())
                stack.append(
                    legacy.encode(
                        {
                            0x8B: lambda: a + 1,
                            0x8C: lambda: a - 1,
                            0x8F: lambda: -a,
                            0x90: lambda: abs(a),
                            0x91: lambda: a == 0,
                            0x92: lambda: a != 0,
                        }[op]()
                    )
                )
            elif op in (0x93, 0x94, *range(0x9A, 0xA5)):
                need(2)
                b, a = numeric(stack.pop()), numeric(stack.pop())
                v = {
                    0x93: lambda: a + b,
                    0x94: lambda: a - b,
                    0x9A: lambda: bool(a) and bool(b),
                    0x9B: lambda: bool(a) or bool(b),
                    0x9C: lambda: a == b,
                    0x9D: lambda: a == b,
                    0x9E: lambda: a != b,
                    0x9F: lambda: a < b,
                    0xA0: lambda: a > b,
                    0xA1: lambda: a <= b,
                    0xA2: lambda: a >= b,
                    0xA3: lambda: min(a, b),
                    0xA4: lambda: max(a, b),
                }[op]()
                if op == 0x9D:
                    if not v:
                        fail()
                else:
                    stack.append(legacy.encode(v))
            elif op == 0xA5:
                need(3)
                hi, lo, x = (
                    numeric(stack.pop()),
                    numeric(stack.pop()),
                    numeric(stack.pop()),
                )
                stack.append(legacy.encode(lo <= x < hi))
            elif op in (0xA8, 0xAA):
                sized(1)
                v = stack.pop()
                out = legacy.digest("sha256" if op == 0xA8 else "hash256", v)
                events.append(
                    dict(
                        pc=pc,
                        opcode=op,
                        ordinal=ordinal,
                        operation="sha256" if op == 0xA8 else "hash256",
                        input=v.hex(),
                        output=out.hex(),
                    )
                )
                stack.append(out)
            elif op in (0xBA, 0xBB, 0xBC):
                need(3 if op == 0xBC else 2)
                key = stack.pop()
                nbytes = stack.pop() if op == 0xBC else None
                sig = stack.pop()
                if sig:
                    charged += 1
                    if charged > budget or len(key) != 40 or len(sig) != 7812:
                        fail()
                    import v7_pq_bonsai

                    ok = v7_pq_bonsai.verify(key, message, CONTEXT, sig)
                    events.append(
                        dict(
                            pc=pc,
                            opcode=op,
                            ordinal=ordinal,
                            operation="verify",
                            key=key.hex(),
                            signature=sig.hex(),
                            accepted=ok,
                        )
                    )
                    ordinal += 1
                    if not ok:
                        fail()
                else:
                    if len(key) != 40:
                        fail()
                    ok = False
                if op == 0xBA:
                    stack.append(legacy.encode(ok))
                elif op == 0xBB:
                    if not ok:
                        fail()
                else:
                    stack.append(legacy.encode(numeric(nbytes) + int(ok)))
            else:
                fail()
            limits()
        if cond or len(stack) != 1 or not legacy.truth(stack[-1]):
            fail()
        return "ok", events
    except legacy.Failure:
        return "rejected", events


def expected(request):
    q = deepcopy(request)
    try:
        coins._transport(q)
    except (coins.fees.Invalid, KeyError, TypeError, ValueError):
        return {"error": "transport"}
    for tx in q["transactions"]:
        tx["selection"] = None
    parent = {k: deepcopy(q[k]) for k in ("context", "balances", "reserve", "entries")}
    if int(q["epoch"]) != EPOCH:
        return {"id": q["id"], "parent": parent, "error": "epoch"}
    proposal = coins.expected(q)
    if "error" in proposal:
        return proposal
    # Capability checks precede every execution, including the first input.
    for tx, row in zip(q["transactions"], proposal["rows"]):
        if row["version"] != "7":
            continue
        _, _, _, _, _, tr = coins._frame(q, tx)
        if tr is not None and any(
            x["auth"]["variant"] != "0"
            or len(bytes.fromhex(x["auth"]["info"][2])) != 1
            or len(bytes.fromhex(x["auth"]["scriptSig"][2])) > 174080
            for x in tr["pqInputs"]
        ):
            return {"id": q["id"], "parent": parent, "error": "unsupported"}
    coverage = []
    for tx, row in zip(q["transactions"], proposal["rows"]):
        if row["version"] != "7":
            continue
        _, _, _, _, _, tr = coins._frame(q, tx)
        if tr is None:
            continue
        signatures = {
            s["index"]: s["digest"]
            for s in row["signing"]["signatures"]
            if s["kind"] == "pq"
        }
        for index, (source, coin) in enumerate(
            zip(tr["pqInputs"], (c for c in row["spent"] if c["kind"] == "pq"))
        ):
            auth = source["auth"]
            script = bytes.fromhex(auth["scriptSig"][2])
            start, stop = map(int, auth["scriptSig"][:2])
            message = signatures[index]
            record = dict(
                occurrence=int(tx["ordinal"]),
                index=index,
                script=script.hex(),
                body=None,
                start=start,
                stop=stop,
                lockTime=int(tr["lockTime"][0]),
                sequence=int(source["sequence"][0]),
                message=message,
                commitment=coin["commitment"],
                outcome="rejected",
                budget=min(len(script) // 7812, 20),
                static=0,
                sigops=0,
                dynamic=0,
                events=[],
            )
            try:
                args, body = parse(script, bytes.fromhex(coin["commitment"]))
                record["body"] = body.hex()
                try:
                    for _, _, op, _ in legacy.instructions(body):
                        record["static"] += int(op in (0xBA, 0xBB, 0xBC))
                except legacy.Failure:
                    pass
                record["sigops"] = min(record["static"], record["budget"])
                record["outcome"], record["events"] = execute(
                    args,
                    body,
                    len(script),
                    record["lockTime"],
                    record["sequence"],
                    bytes.fromhex(message),
                )
                record["dynamic"] = sum(
                    e["operation"] == "verify" for e in record["events"]
                )
            except legacy.Failure:
                pass
            coverage.append(record)
            if record["outcome"] != "ok":
                return {
                    "id": q["id"],
                    "parent": parent,
                    "error": "script",
                    "attempts": coverage,
                }
    return {
        "id": q["id"],
        "parent": parent,
        "scope": "conditional-pq",
        "proposal": proposal,
        "coverage": coverage,
    }
