#!/usr/bin/env python3
"""Qualify raw RedPallas verification against affine Python and locked typed RedDSA."""

import argparse
from dataclasses import dataclass, replace
from hashlib import blake2b, sha256
import json
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "pallas"))
import history_cases as history
from history_cases import CampaignError, frame, identity, require
from historical_checked import equal, wire
import orchard_action_reference as affine

Q, R = affine.PALLAS_Q, affine.PALLAS_R
PERSON = b"Zcash_RedPallasH"
# Compressed role bases from reddsa-0.6.1 src/orchard.rs. Curve operations below
# use the affine reference, not pasta_curves or the Lean implementation.
BASE = {
    "spendAuth": bytes.fromhex("63c975b884721a8d0ca1707be30c7f0c5f445f3e7c188d3b06d6f128b32355b7"),
    "binding": bytes.fromhex("915a3c8868c6c30e2f8090ee45d76e4048208dea5b23664fbb09a40f5544f407"),
}
POINT = {role: affine._point(raw, role) for role, raw in BASE.items()}
ZERO = bytes(32)
ACTORS = ("lean", "typed")
ARTIFACTS = ("input.tsv", *(f"{actor}.{stream}.raw" for actor in ACTORS for stream in ("stdout", "stderr")))
SOURCE_FILES = (history.PROFILE_FILE, history.PREFIX_FILE, *(
    history.OWNER if name == "worker.stdout.raw" else name for name in history.ORIGIN
))
REPORT = "report.json"


def le(value: int) -> bytes:
    return value.to_bytes(32, "little")


def digest(nonce: bytes, key: bytes, message: bytes) -> bytes:
    return blake2b(nonce + key + message, digest_size=64, person=PERSON).digest()


def challenge(nonce: bytes, key: bytes, message: bytes) -> int:
    return int.from_bytes(digest(nonce, key, message), "little") % R


def _stage(role: str, key: bytes, message: bytes, signature: bytes) -> str:
    if len(key) != 32 or len(signature) != 64:
        return "width"
    try:
        a = affine._point(key, "key", identity=True)
    except affine.ReferenceError as exc:
        return f"key-{exc.code}"
    try:
        n = affine._point(signature[:32], "R", identity=True)
    except affine.ReferenceError as exc:
        return f"R-{exc.code}"
    s = int.from_bytes(signature[32:], "little")
    if s >= R:
        return "scalar"
    c = challenge(signature[:32], bytes.fromhex(affine._point_hex(a)), message)
    left = affine._scale(POINT[role], s)
    right = affine._addition(n, affine._scale(a, c))
    return "valid" if left == right else "equation"


def verify(role: str, key: bytes, message: bytes, signature: bytes) -> bool:
    """Independent encoded verifier; role must be spendAuth or binding."""
    if role not in POINT:
        raise ValueError(f"unknown RedPallas role {role!r}")
    return _stage(role, key, message, signature) == "valid"


@dataclass(frozen=True)
class Vector:
    id: str
    stage: str
    role: str
    key: bytes
    message: bytes
    signature: bytes

    def request(self) -> bytes:
        return (f"{self.id}\t{self.role}\t{self.key.hex()}\t{self.message.hex()}\t"
                f"{self.signature.hex()}\n").encode("ascii")

    def reply(self, actor: str) -> bytes:
        valid = "true" if self.stage == "valid" else "false"
        if actor == "typed":
            return f"{self.id}\t{valid}\n".encode("ascii")
        c = (challenge(self.signature[:32], self.key, self.message)
             if len(self.key) == 32 and len(self.signature) == 64 else "-")
        return f"{self.id}\t{valid}\t{c}\n".encode("ascii")


def _encoded(point: affine.Point) -> bytes:
    return bytes.fromhex(affine._point_hex(point))


def _algebra(id: str, role: str, message: bytes, secret: int, nonce: int,
             hash_challenge=challenge, *, stage: str = "valid", value_base: bool = False) -> Vector:
    """Only deterministic private fixture secrets/nonces, never SDK signing."""
    base = affine.VALUE_BASE if value_base else POINT[role]
    key = _encoded(affine._scale(base, secret))
    n = _encoded(affine._scale(base, nonce))
    s = (nonce + hash_challenge(n, key, message) * secret) % R
    return Vector(id, stage, role, key, message, n + le(s))


def _changed(vector: Vector, id: str, stage: str = "equation", **fields) -> Vector:
    return replace(vector, id=id, stage=stage, **fields)


def _flip_sign(raw: bytes) -> bytes:
    return raw[:31] + bytes([raw[31] ^ 128])


def _opposite(role: str) -> str:
    return "binding" if role == "spendAuth" else "spendAuth"


def _originals(issued: Path) -> list[Vector]:
    _, cases = history.sources(issued)
    rows = []
    for case in cases:
        obs, spans = case.observation, case.expected.source_spans
        message = bytes.fromhex(obs["sighash"])
        for action, span in zip(obs["actions"], spans["actions"], strict=True):
            i = action["ordinal"]
            key = case.raw[slice(*span["rk"])]
            signature = case.raw[slice(*span["signature"])]
            require(key.hex() == action["rk"] and signature.hex() == action["signature"],
                    f"{case.label} Action {i} exact source extents")
            rows.append(Vector(f"original-{case.label}-action-{i}", "valid", "spendAuth", key, message, signature))
        signature = case.raw[slice(*spans["bindingSignature"])]
        require(signature.hex() == obs["bindingSignature"], f"{case.label} Binding exact source extent")
        rows.append(Vector(f"original-{case.label}-binding", "valid", "binding", bytes.fromhex(obs["bindingKey"]),
                           message, signature))
    return rows


def _literals(originals: dict[str, Vector]) -> list[Vector]:
    literals = json.loads((HERE / "literals.json").read_bytes())
    message, changed = (bytes.fromhex(literals[key]) for key in ("message", "changedMessage"))
    expected = literals["expected"]
    require(expected == {"original": True, "changedMessage": False, "oppositeRole": False}, "literal outcomes")
    rows = []
    for literal, site in zip(literals["vectors"], ("action-0", "binding"), strict=True):
        role = literal["role"]
        source = originals[f"original-h413-tx1-orchard-{site}"]
        base = Vector(f"literal-{role}", "valid", role, bytes.fromhex(literal["verificationPoint"]), message,
                      bytes.fromhex(literal["signature"]))
        require(replace(base, id=source.id) == source, f"{base.id} original-byte provenance")
        r = base.signature[:32]
        require(digest(r, base.key, message).hex() == literal["blake512"] and
                challenge(r, base.key, message) == int(literal["challengeHex"], 16), f"{base.id} frozen digest")
        rows.extend((base, _changed(base, base.id + "-changed-message", message=changed),
                     _changed(base, base.id + "-opposite-role", role=_opposite(role))))
    identity = literals["identity"]
    require(identity["actionKeyAdmitted"] is False and identity["verificationPoint"] == identity["R"] == ZERO.hex()
            and identity["S_LE"] == {ZERO.hex(): True, le(R).hex(): False}, "literal identity policy")
    # The shared original Action reader applies the separate nonidentity rule.
    try:
        affine._point(ZERO, "rk")
    except affine.ReferenceError as exc:
        require(exc.code == "identity", "Action rk contextual identity boundary")
    else:
        raise CampaignError("Action rk admitted identity")
    for role in BASE:
        rows.extend((Vector(f"literal-{role}-identity-zero", "valid", role, ZERO, message, ZERO + ZERO),
                     Vector(f"literal-{role}-identity-r", "scalar", role, ZERO, message, ZERO + le(R))))
    return rows


def _associations(originals: dict[str, Vector]) -> list[Vector]:
    controls = (
        ("swap-spend-a", "h413-tx1-orchard-action-0", "h413-tx2-orchard-action-0"),
        ("swap-spend-b", "h413-tx2-orchard-action-0", "h413-tx1-orchard-action-0"),
        ("swap-binding-a", "h413-tx1-orchard-binding", "h413-tx2-orchard-binding"),
        ("swap-binding-b", "h413-tx2-orchard-binding", "h413-tx1-orchard-binding"),
        ("copy-action-same-bundle", "h424-tx1-orchard-action-1", "h424-tx1-orchard-action-0"),
        ("copy-spend-repeated-message", "h424-tx1-ironwood-action-0", "h424-tx1-orchard-action-0"),
        ("copy-binding-repeated-message", "h424-tx1-ironwood-binding", "h424-tx1-orchard-binding"),
        ("copy-spend-v6-occurrence", "h428-tx2-ironwood-action-0", "h428-tx1-ironwood-action-0"),
    )
    rows = []
    for label, to, from_ in controls:
        target, donor = (originals["original-" + site] for site in (to, from_))
        require(target.role == donor.role and len(target.signature) == len(donor.signature) == 64
                and target.key != donor.key and target.signature != donor.signature,
                f"{label}: distinguishable equal-sized uses")
        if label.endswith("repeated-message") or label.endswith("same-bundle"):
            require(target.message == donor.message, f"{label}: exact repeated message")
        rows.append(_changed(target, "association-" + label, signature=donor.signature))
    return rows


def _encodings(role: str) -> list[Vector]:
    msg = b"RedPallas encoding fixture"
    base = _algebra(f"encoding-{role}-exact", role, msg, 217, 37)
    rows = [base,
            _changed(base, f"encoding-{role}-key-sign-flipped", key=_flip_sign(base.key)),
            _changed(base, f"encoding-{role}-nonce-sign-flipped",
                     signature=_flip_sign(base.signature[:32]) + base.signature[32:]),
            _algebra(f"encoding-{role}-opposite-signs-valid", role, msg, -217, -37),
            _algebra(f"encoding-{role}-identity-R-nonidentity-key", role, msg, 217, 0),
            _algebra(f"encoding-{role}-identity-key-nonidentity-R", role, msg, 0, 23)]
    # Width errors are well-framed byte inputs. The typed adapter, not its
    # fixed-array SDK verifier, rejects them. Trimming/appending at the end of
    # the signature exercises S with an unchanged R; also vary R with intact S.
    for field in ("key", "signature"):
        raw = getattr(base, field)
        for length, changed in (("empty", b""), ("short", raw[:-1]), ("long", raw + b"\x00")):
            rows.append(_changed(base, f"encoding-{role}-{field}-{length}", "width", **{field: changed}))
    nonce, scalar = base.signature[:32], base.signature[32:]
    for length, changed in (("short", nonce[:-1]), ("long", nonce + b"\x00")):
        rows.append(_changed(base, f"encoding-{role}-R-{length}", "width", signature=changed + scalar))
    for label, point, code in (("q", le(Q), "noncanonical-point"),
                                ("q-plus-one", le(Q + 1), "noncanonical-point"),
                                ("q-with-sign", _flip_sign(le(Q)), "noncanonical-point"),
                                ("nonsquare", le(2), "off-curve"), ("signed-zero", _flip_sign(ZERO), "off-curve")):
        rows.append(_changed(base, f"encoding-{role}-key-{label}", f"key-{code}", key=point))
        rows.append(_changed(base, f"encoding-{role}-R-{label}", f"R-{code}",
                             signature=point + base.signature[32:]))
    # With key at identity, nonce = [S mod r]G. Thus rejecting r and r+1
    # requires scalar admission, not a coincidentally false equation.
    for label, scalar, stage in (("zero", 0, "valid"), ("q", Q, "valid"), ("q-plus-one", Q + 1, "valid"),
                                 ("r-minus-one", R - 1, "valid"), ("r", R, "scalar"),
                                 ("r-plus-one", R + 1, "scalar"), ("max", (1 << 256) - 1, "scalar")):
        n = _encoded(affine._scale(POINT[role], scalar % R))
        rows.append(Vector(f"scalar-{role}-{label}", stage, role, ZERO, msg, n + le(scalar)))
    endian = _algebra(f"scalar-{role}-little-endian", role, msg, 0, 37)
    value = int.from_bytes(endian.signature[32:], "big")
    require(0 < value < R, f"{endian.id}: endian mutant still decodes")
    rows.extend((endian, _changed(endian, f"scalar-{role}-big-endian", signature=endian.signature[:32] + le(value))))
    return rows


def _messages(role: str) -> list[Vector]:
    msg = b"\x00\xffRedPallas\x00fixture\n\x00"
    base = _algebra(f"message-{role}-binary", role, msg, 217, 37)
    rows = [base, _changed(base, base.id + "-without-trailing-nul", message=msg[:-1]),
            _changed(base, base.id + "-without-leading-nul", message=msg[1:]),
            _changed(base, base.id + "-prehashed", message=sha256(msg).digest()),
            _changed(base, base.id + "-other-key", key=BASE[role]),
            _algebra(f"message-{role}-empty", role, b"", 217, 37),
            _algebra(f"message-{role}-one-byte", role, b"\x00", 217, 37),
            _algebra(f"message-{role}-exact-blake-block", role, bytes(range(64)), 217, 37),
            _algebra(f"message-{role}-past-blake-block", role, bytes(range(65)), 217, 37)]
    # Each forged signature satisfies the whole equation with the specified
    # alteration, and every encoded input remains admitted by the real decoder.
    def reduced(hash_bytes: bytes) -> int:
        return int.from_bytes(hash_bytes, "little") % R

    variants = {
        "personalization": lambda n, k, m: reduced(blake2b(n + k + m, person=b"Zcash_RedPallasX").digest()),
        "person-as-prefix": lambda n, k, m: reduced(blake2b(PERSON + n + k + m).digest()),
        "key-before-R": lambda n, k, m: challenge(k, n, m),
        "omit-R": lambda n, k, m: challenge(b"", k, m),
        "omit-key": lambda n, k, m: challenge(n, b"", m),
        "length-prefixed-message": lambda n, k, m: challenge(n, k, bytes([len(m)]) + m),
        "blake256": lambda n, k, m: reduced(blake2b(n + k + m, digest_size=32, person=PERSON).digest()),
        "truncate-blake512": lambda n, k, m: reduced(digest(n, k, m)[:32]),
        "big-endian-digest": lambda n, k, m: int.from_bytes(digest(n, k, m), "big") % R,
        "reduce-mod-q": lambda n, k, m: int.from_bytes(digest(n, k, m), "little") % Q,
        "hash-message-first": lambda n, k, m: challenge(n, k, sha256(m).digest()),
        "strip-message-nuls": lambda n, k, m: challenge(n, k, m.strip(b"\x00")),
    }
    rows.extend(_algebra(f"challenge-{role}-{label}", role, msg, 217, 37, altered, stage="equation")
                for label, altered in variants.items())
    if role == "binding":
        rows.append(_algebra("role-binding-value-base", role, msg, 217, 37, stage="equation", value_base=True))
    return rows


def vectors(issued: Path) -> list[Vector]:
    originals = _originals(issued)
    by_id = {row.id: row for row in originals}
    rows = [*_literals(by_id), *originals, *_associations(by_id)]
    for role in BASE:
        rows.extend(_encodings(role))
        rows.extend(_messages(role))
    require(len({row.id for row in rows}) == len(rows), "duplicate frozen vector ID")
    for row in rows:
        observed = _stage(row.role, row.key, row.message, row.signature)
        require(observed == row.stage, f"{row.id}: expected affine stage {row.stage}, observed {observed}")
    return rows


def _requests(rows: list[Vector]) -> bytes:
    return b"".join(row.request() for row in rows)


def _compare(actual: bytes, rows: list[Vector], channel: str) -> None:
    lines = actual.splitlines(keepends=True)
    require(len(lines) == len(rows), f"{channel} inventory: expected {len(rows)}, observed {len(lines)}")
    for row, line in zip(rows, lines, strict=True):
        expected = row.request() if channel == "input" else row.reply(channel)
        require(line == expected, f"{channel} mismatch at {row.id}: expected {expected.rstrip()!r}, got {line.rstrip()!r}")


def _metadata(rows: list[Vector]) -> dict:
    return {"vectors": len(rows), "positive": sum(row.stage == "valid" for row in rows),
            "negative": sum(row.stage != "valid" for row in rows),
            "originalSpendAuth": sum(row.id.startswith("original-") and row.role == "spendAuth" for row in rows),
            "originalBinding": sum(row.id.startswith("original-") and row.role == "binding" for row in rows)}


def _program(path: Path) -> dict:
    return identity(path.resolve(strict=True))


def _exchange(path: Path, actor: str, binary: Path, request: bytes, timeout: float) -> None:
    try:
        process = subprocess.run([binary.resolve(strict=True)], input=request, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        (path / f"{actor}.stdout.raw").write_bytes(exc.stdout or b"")
        (path / f"{actor}.stderr.raw").write_bytes(exc.stderr or b"")
        raise CampaignError(f"{actor} process timeout") from exc
    (path / f"{actor}.stdout.raw").write_bytes(process.stdout)
    (path / f"{actor}.stderr.raw").write_bytes(process.stderr)
    require(process.returncode == 0 and not process.stderr,
            f"{actor} process failure (exit {process.returncode}); see {actor}.stderr.raw")


def _files(path: Path, expected: tuple[str, ...], *, dirs: tuple[str, ...] = ()) -> None:
    require({item.name for item in path.iterdir()} == set(expected).union(dirs), f"{path.name} file inventory")
    require(all((path / name).is_file() and not (path / name).is_symlink() for name in expected),
            f"{path.name} must contain regular files")
    require(all((path / name).is_dir() and not (path / name).is_symlink() for name in dirs),
            f"{path.name} must contain real directories")


def _seals(path: Path) -> dict:
    return {name: identity(path / name) for name in ARTIFACTS}


def _definitions() -> dict:
    root = HERE.parent.parent
    return {path: identity(root / path) for path in (
        "tools/redpallas/literals.json", "tools/redpallas/primitive.py", "tools/redpallas/typed/Cargo.lock",
        "tools/redpallas/typed/Cargo.toml", "tools/redpallas/typed/src/main.rs", "tools/orchard_action_reference.py",
        "tools/pallas/history_cases.py", "tools/pallas/historical_checked.py", "tools/v5_cases.py",
        "tools/v6_reference.py", "lean/Tests/RedPallas.lean",
    )}


def verify_evidence(path: Path, selected: dict[str, Path] | None = None) -> dict:
    _files(path, (*ARTIFACTS, REPORT), dirs=("issued",))
    _files(path / "issued", SOURCE_FILES)
    report = frame((path / REPORT).read_bytes())
    require(set(report) == {"schemaVersion", "platform", "programs", "definitions", "artifacts", "counts"}
            and type(report["schemaVersion"]) is int and report["schemaVersion"] == 1, "evidence schema")
    metadata = report["platform"]
    require(type(metadata) is dict and set(metadata) == {"architecture", "system", "python"}
            and all(type(value) is str and value for value in metadata.values()), "platform inventory")
    programs = report["programs"]
    require(type(programs) is dict and set(programs) == set(ACTORS), "program inventory")
    for actor, program in programs.items():
        require(type(program) is dict and set(program) == {"bytes", "sha256"}
                and type(program["bytes"]) is int and program["bytes"] > 0
                and type(program["sha256"]) is str and re.fullmatch("[0-9a-f]{64}", program["sha256"]),
                f"{actor} program identity shape")
        if selected and actor in selected:
            require(equal(program, _program(selected[actor])), f"{actor} program identity")
    require(equal(report["definitions"], _definitions()), "qualification definitions identity")
    require(equal(report["artifacts"], _seals(path)), "raw artifact inventory or identity")
    rows = vectors(path / "issued")
    require(equal(report["counts"], _metadata(rows)), "frozen case counts")
    _compare((path / "input.tsv").read_bytes(), rows, "input")
    for actor in ACTORS:
        require((path / f"{actor}.stderr.raw").stat().st_size == 0, f"{actor} process diagnostics")
        _compare((path / f"{actor}.stdout.raw").read_bytes(), rows, actor)
    return _metadata(rows)


def run(issued: Path, path: Path, programs: dict[str, Path], timeout: float) -> dict:
    path.mkdir()
    snapshot = path / "issued"
    snapshot.mkdir()
    for name in SOURCE_FILES:
        shutil.copyfile(issued / name, snapshot / name)
    rows = vectors(snapshot)
    request = _requests(rows)
    (path / "input.tsv").write_bytes(request)
    identities = {actor: _program(binary) for actor, binary in programs.items()}
    for actor, binary in programs.items():
        _exchange(path, actor, binary, request, timeout)
        _compare((path / f"{actor}.stdout.raw").read_bytes(), rows, actor)
    report = {"schemaVersion": 1, "platform": {"architecture": platform.machine(), "system": platform.system(),
                                              "python": platform.python_version()},
              "programs": identities, "definitions": _definitions(), "artifacts": _seals(path), "counts": _metadata(rows)}
    (path / REPORT).write_bytes(wire(report))
    return verify_evidence(path, programs)


def probe(issued: Path, path: Path, lean: Path, ids: list[str], timeout: float) -> dict:
    by_id = {row.id: row for row in vectors(issued)}
    require(len(set(ids)) == len(ids), "duplicate probe ID")
    require(all(id in by_id for id in ids), f"unknown probe ID: {set(ids) - by_id.keys()}")
    rows = [by_id[id] for id in ids]
    path.mkdir()
    request = _requests(rows)
    (path / "input.tsv").write_bytes(request)
    (path / "program.json").write_bytes(wire(_program(lean)))
    _exchange(path, "lean", lean, request, timeout)
    _compare((path / "lean.stdout.raw").read_bytes(), rows, "lean")
    return _metadata(rows)


def controls(path: Path) -> dict:
    """Challenge the real evidence reader with fresh hashes over modified streams."""
    baseline = verify_evidence(path)
    report = frame((path / REPORT).read_bytes())
    streams = ("input.tsv", "lean.stdout.raw", "typed.stdout.raw")
    original = {name: (path / name).read_bytes().splitlines(keepends=True) for name in streams}
    ids = [row.split(b"\t", 1)[0].decode("ascii") for row in original["input.tsv"]]
    results = []

    def changed_row(row, donor, first_field):
        fields = row.split(b"\t")
        fields[first_field:] = donor.split(b"\t")[first_field:]
        return b"\t".join(fields)

    with TemporaryDirectory(dir=path.parent) as tmp:
        mutated = Path(tmp) / "resealed"
        shutil.copytree(path, mutated)

        def refuse(label, changes, reason):
            for name in streams:
                (mutated / name).write_bytes(b"".join(changes.get(name, original[name])))
            (mutated / REPORT).write_bytes(wire({**report, "artifacts": _seals(mutated)}))
            try:
                verify_evidence(mutated)
            except CampaignError as exc:
                require(str(exc).startswith(reason), f"{label}: unexpected rejection: {exc}")
                results.append({"case": label, "readerRefusal": str(exc)})
            else:
                raise CampaignError(f"{label}: reader accepted altered evidence")

        def omit(label, omitted):
            require(omitted, f"{label}: nonempty omitted inventory")
            refuse(label, {name: [line for i, line in enumerate(lines) if i not in omitted]
                           for name, lines in original.items()}, "input inventory:")

        omit("removed-challenge-family", {i for i, id in enumerate(ids) if id.startswith("challenge-")})
        action = ids.index("original-h424-tx1-orchard-action-1")
        omit("removed-action", {action})
        omit("removed-binding", {ids.index("original-h424-tx1-ironwood-binding")})
        for actor in ACTORS:
            name = f"{actor}.stdout.raw"
            refuse(f"removed-{actor}-response", {name: original[name][:action] + original[name][action + 1:]},
                   f"{actor} inventory:")

        def substitute(label, names, field, to, from_, boundary):
            changes = {name: original[name].copy() for name in names}
            for name in names:
                changes[name][to] = changed_row(original[name][to], original[name][from_], field)
            refuse(label, changes, f"{boundary} mismatch at {ids[to]}:")

        target = ids.index("original-h424-tx1-ironwood-action-0")
        donor = ids.index("original-h424-tx1-orchard-action-0")
        require(original["input.tsv"][target].split(b"\t")[3] == original["input.tsv"][donor].split(b"\t")[3],
                "substitution control must preserve the repeated message")
        substitute("whole-tuple-and-observations-repaired-id", streams, 1, target, donor, "input")
        substitute("signature-only-repaired-id", ("input.tsv",), 4, target, donor, "input")
        substitute("lean-response-repaired-id", ("lean.stdout.raw",), 1, target, donor, "lean")
        substitute("typed-response-repaired-id", ("typed.stdout.raw",), 1, ids.index("literal-spendAuth"),
                   ids.index("literal-spendAuth-changed-message"), "typed")
    return {"pristine": baseline, "controls": results}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("list", "run", "verify", "probe", "controls"):
        command = commands.add_parser(name)
        if name in ("list", "run", "probe"):
            command.add_argument("--issued", type=Path, required=True)
        if name in ("run", "probe"):
            command.add_argument("--out", type=Path, required=True)
            command.add_argument("--timeout", type=float, default=30.0)
        if name in ("verify", "controls"):
            command.add_argument("evidence", type=Path)
        if name in ("run", "probe", "verify"):
            command.add_argument("--lean", type=Path, required=name != "verify")
        if name in ("run", "verify"):
            command.add_argument("--typed", type=Path, required=name == "run")
        if name == "probe":
            command.add_argument("--case", action="append", required=True)
    args = parser.parse_args()
    try:
        if args.command == "list":
            for row in vectors(args.issued):
                print(f"{row.id}\t{row.stage}")
            return
        if args.command == "probe":
            result = probe(args.issued, args.out, args.lean, args.case, args.timeout)
        elif args.command == "controls":
            result = controls(args.evidence)
        else:
            programs = {actor: getattr(args, actor) for actor in ACTORS if getattr(args, actor) is not None}
            result = (run(args.issued, args.out, programs, args.timeout) if args.command == "run"
                      else verify_evidence(args.evidence, programs))
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, f"{exc}\n")
    sys.stdout.buffer.write(wire(result))


if __name__ == "__main__":
    main()
