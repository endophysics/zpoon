#!/usr/bin/env python3
"""Run from the optional package's Lake environment; never change its sources."""

import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib

PKG = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PKG.parent / "tools"))
from lean_artifacts import module_files
REFERENCE = Path("qualification/arithmetic-expected.tsv")
RUST = Path("qualification/arithmetic-reference")
MONEY = "money-in-range"
_WORK_COLUMNS = ("field_slots", "point_slots", "additions", "negations", "scales")


class Refusal(ValueError):
    pass


def digest(data):
    return hashlib.sha256(data).hexdigest()


def command(args, cwd, env):
    process = subprocess.run(args, cwd=cwd, env=env, capture_output=True, timeout=45)
    if process.returncode or process.stderr:
        diagnostic = (process.stdout + process.stderr).decode(errors="replace")
        raise RuntimeError(f"infrastructure failure ({args[0]}, exit {process.returncode}):\n{diagnostic}")
    return process.stdout


def rows(data, width):
    observed = {}
    for line in data.decode().splitlines():
        fields = line.split("\t")
        if len(fields) != width or fields[0] in observed:
            raise Refusal("invalid or duplicate case row")
        observed[fields[0]] = fields[1:]
    return observed


def _plan_action_count(op, a):
    raw = bytes.fromhex(a)
    if op == "plan5":
        from v5_cases import parse_v5

        return len(parse_v5(raw, 0, len(raw))["orchard"]["actions"])
    from v6_reference import parse_v6

    return len(parse_v6(raw, 0, len(raw))[op.removeprefix("plan6-")]["actions"])


def _expected_work(op, a, result):
    """Model logical demand from the fixture and completion from its reference result."""
    completed = int(result != "none")
    if op in ("base", "money"):
        return (0, 0, 0, 0, 0)
    if op == "field":
        return (1, 0, 0, 0, 0)
    if op == "point":
        # A full 32-byte input also has a word-decoder cross-check.
        return (0, 2 if len(a) == 64 else 1, 0, 0, 0)
    if op == "add":
        return (0, 2 + completed, completed, 0, 0)
    if op == "neg":
        return (0, 1, 0, completed, 0)
    if op == "scale":
        return (0, 1 + completed, 0, 0, completed)
    if op in ("bits", "lift"):
        return (int(op == "lift"), 1, 0, 0, completed)
    if op == "fold":
        n = 0 if a == "-" else a.count(",") + 1
        # A refused fold still demands a decode slot for every commitment.
        return (0, n, (n + 1) * completed, completed, completed)
    if op in ("plan5", "plan6-orchard", "plan6-ironwood"):
        n = _plan_action_count(op, a)
        refused = result.startswith(("point:", "identity:", "field:", "readback-mismatch:"))
        fields, points = 1 + 2 * n, 3 * n
        return (fields, points, 0, 0, 0) if refused else (fields, points, n + 2, 1, 2)
    raise Refusal(f"unknown work operation: {op}")


def _compare(expected, data, *, mutant=False, work_totals=None):
    observed = rows(data, 10)
    if list(expected) != list(observed):
        raise Refusal("missing, extra, or reordered case identity")
    differences = {}
    for case, (op, a, b, reference) in expected.items():
        obs_op, obs_a, obs_b, result, *columns = observed[case]
        if obs_op != op or obs_a != a or obs_b != b:
            raise Refusal(f"{case}: substituted operation or input")
        if mutant:
            if not all(word.isdecimal() for word in columns):
                raise Refusal(f"{case}: invalid work observation")
        else:
            work = _expected_work(op, a, reference)
            if any(word != str(count) for word, count in zip(columns, work)):
                raise Refusal(f"{case}: logical work mismatch (expected {work})")
            if work_totals is not None:
                for i, count in enumerate(work):
                    work_totals[i] += count
        if result != reference:
            differences[case] = result
    return differences


def compare(expected, data):
    """Validate pristine rows, including work, and return arithmetic result differences."""
    return _compare(expected, data)


def compare_mutant(expected, data):
    """Compare arithmetic results without assuming pristine work in a changed implementation."""
    return _compare(expected, data, mutant=True)


def verify_work(expected, data, summary):
    """Validate pristine work rows and reconcile the retained summary with them."""
    counts = [0] * len(_WORK_COLUMNS)
    _compare(expected, data, work_totals=counts)
    totals = dict(zip(_WORK_COLUMNS, counts))
    reported = summary.get("logical_work")
    if (not isinstance(reported, dict) or reported != totals
            or any(type(value) is not int for value in reported.values())):
        raise Refusal(f"logical work totals mismatch (expected {totals})")
    if summary.get("concrete_sha256") != digest(data):
        raise Refusal("concrete_sha256 mismatch")
    return totals


def reader_controls(expected, pristine):
    lines = pristine.decode().splitlines(keepends=True)
    rid = lines[0].split("\t")[0]
    replaced = lines[0].split("\t")
    replaced[2] += "-not-the-pinned-input"
    for mutation, error in [
        ("".join(lines[1:]), "missing, extra, or reordered case identity"),
        ("\t".join(replaced) + "".join(lines[1:]), f"{rid}: substituted operation or input"),
    ]:
        try:
            compare(expected, mutation.encode())
        except Refusal as refusal:
            if str(refusal) != error:
                raise
        else:
            raise RuntimeError(f"reader did not reject: {error}")
    return ["omitted-case", "substituted-case-input"]


def declaration(text, name):
    start = text.index(f"\ndef {name} ") + 1
    stop = text.index("\n\n", start)
    return text[start:stop]


def substitute(text, name, transform, use_baseline=False):
    """Change executable behavior while retaining the original logical body.

    This is a deliberate compiler substitution in a fresh module, not a
    result rewrite or a proof gap. Kernel theorem checks still run normally.
    """
    pure = declaration(text, name)
    signature, body = pure.split(" :=\n", 1)
    implementation = signature.replace(f"def {name} ", "private def arithmeticMutation ", 1)
    mutation = implementation + " :=\n" + transform(body)
    if use_baseline:
        canonical = pure.replace(f"def {name} ", "private def arithmeticBaseline ", 1)
        mutation = canonical + "\n\n" + mutation
    return text.replace(pure, mutation + "\n\n@[implemented_by arithmeticMutation]\n" + pure, 1)


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise RuntimeError(f"mutation anchor absent or ambiguous: {old!r}")
    return text.replace(old, new, 1)


def coupled(text):
    # Mutate both the concrete base and the stated fixed encoded-value
    # expectation. protocolBases_iff and bindingKey_eq still elaborate;
    # unchanged Rust/source expectations continue to identify the real base.
    original = declaration(text, "valueBase")
    wrong = declaration(text, "randomnessBase")
    text = replace_once(text, original, wrong.replace("def randomnessBase ", "def valueBase ", 1))
    return replace_once(text,
        "    0x2f70597a8e3d0f42f7a86a704f9bb232fe04a37f2b5a7c8c2aa7bd6e3af94367",
        "    0x07f444550fa409bb4f66235bea8d2048406ed745ee90802f0ec3c668883c5a91")


def mutations(expected):
    out = lambda name: expected[name][3]
    yield ("field-scalar-modulus", "Wire", lambda text: substitute(text, "decodeField", lambda _: """  (Hash32.ofWireBytes bytes).bind fun word =>
    if word.value < pallasR then some (baseOfNat word.value) else none"""),
        {"field-q": out("field-zero"), "field-q-plus-one": out("field-one")})
    yield ("point-endian", "Decode", lambda text: substitute(text, "decode", lambda _: """  (Hash32.ofWireBytes ⟨word.toWireBytes.data.reverse⟩).bind arithmeticBaseline""", True),
        {"point-spend": "none"})
    yield ("point-parity", "Decode", lambda text: substitute(text, "decode", lambda _: """  if word = 0 then some .identity
  else arithmeticBaseline (BitVec.ofNat 256
    (if word.value < 2^255 then word.value + 2^255 else word.value - 2^255))""", True),
        {"point-even-y-at-q-minus-one": out("point-odd-y-at-q-minus-one"),
         "point-odd-y-at-q-minus-one": out("point-even-y-at-q-minus-one")})
    yield ("point-sign-only-identity", "Decode", lambda text: substitute(text, "decode", lambda _: """  if word.value % 2^255 = 0 then some .identity else arithmeticBaseline word""", True),
        {"point-sign-only": out("point-zero"), "role-cv-sign-only": "readback-mismatch:cv"})
    yield ("point-reject-identity", "Decode", lambda text: substitute(text, "decode", lambda _: """  if word = 0 then none else arithmeticBaseline word""", True),
        {"point-zero": "none", "role-identity-cv": "point:cv"})
    yield ("fold-i64-absolute-overflow", "Concrete", lambda text: substitute(text, "bindingKey", lambda body: """  let balance64 := Int64.ofInt balance
  let magnitude := if balance64 < 0 then -balance64 else balance64
  let balance := if balance64 < 0 then -magnitude.toInt else magnitude.toInt
""" + body), {"fold-i64-min": out("fold-i64-max-plus-one")})
    yield ("fold-balancing-sign", "Concrete", lambda text: substitute(text, "bindingKey", lambda body:
        replace_once(body, "scalarOfInt balance", "scalarOfInt (-balance)")),
        {"fold-positive": out("fold-negative"), "fold-negative": out("fold-positive")})
    yield ("fold-wrong-base", "Concrete", lambda text: substitute(text, "bindingKey", lambda body:
        replace_once(body, " valueBase", " randomnessBase")),
        {"fold-cancel-balance": out("fold-different-residual")})
    yield ("fold-omitted-action", "Concrete", lambda text: substitute(text, "bindingKey", lambda body:
        replace_once(body, "points.foldl", "(points.drop 1).foldl")),
        {"fold-multiple": out("fold-without-first")})
    yield ("fold-duplicated-action", "Concrete", lambda text: substitute(text, "bindingKey", lambda body:
        replace_once(body, "points.foldl", "(points ++ points.take 1).foldl")),
        {"fold-multiple": out("fold-with-extra-first")})
    yield ("coupled-source-base", "Concrete", coupled,
        {"base-value": out("base-randomness"), "fold-cancel-balance": out("fold-different-residual")})


def mutant_observations(name, edited_module, patch, scratch, evidence, env):
    root = scratch / name
    lib = root / "lib"
    (root / "ZpoonPallas").mkdir(parents=True)
    (lib / "ZpoonPallas").mkdir(parents=True)
    path = (str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p)
    scoped = {**env, "LEAN_PATH": os.pathsep.join((str(lib), *path))}
    modules = ["Wire", "Decode", "Concrete"]
    changed = modules[modules.index(edited_module):]
    # Lean chooses one search root for the entire ZpoonPallas prefix. Copy
    # pristine siblings, never link sealed artifacts into the overlay.
    built = PKG / ".lake/build/lib/lean"
    for module in ["Interface", "Representation", "Order/Trace", "Order", *modules[:modules.index(edited_module)]]:
        source = built / "ZpoonPallas" / f"{module}.olean"
        for part in module_files(source).values():
            destination = lib / part.relative_to(built)
            destination.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(part, destination)
    artifacts = {}
    for module in changed:
        relative = Path("ZpoonPallas") / f"{module}.lean"
        original = (PKG / relative).read_text()
        effective = patch(original) if module == edited_module else original
        if module == edited_module:
            delta = difflib.unified_diff(original.splitlines(True), effective.splitlines(True),
                str(relative), str(relative))
            (evidence / f"{name}.diff").write_text("".join(delta))
        (root / relative).write_text(effective)
        command(["lean", "-R", ".", "-o", str(Path("lib") / relative.with_suffix(".olean")), str(relative)], root, scoped)
        for companion in module_files(relative.with_suffix(".olean")).values():
            artifacts[str(companion)] = digest((lib / companion).read_bytes())
    result = command(["lean", "--run", "ArithmeticWorker.lean", "--observe", str(REFERENCE)], PKG, scoped)
    return result, artifacts


def lock_identity():
    packages = lambda path: tomllib.loads(path.read_text())["package"]
    production = {(p["name"], p["version"], p.get("checksum")) for p in
        packages(PKG / "../crates/offline-native/Cargo.lock")}
    closure = {(p["name"], p["version"], p.get("checksum")) for p in
        packages(PKG / RUST / "Cargo.lock") if p.get("source")}
    if extra := closure - production:
        raise RuntimeError(f"non-production dependencies in reference lock: {sorted(extra)}")
    return len(closure)


def independent_arithmetic(expected):
    """The existing source reader uses Python integers, not pasta_curves."""
    import orchard_action_reference as ref
    import orchard_action_witness as witness

    def point(word):
        return ref._point(bytes.fromhex(word), "raw", identity=True)

    def coordinates(p):
        x, y = p or (0, 0)
        return "/".join([ref._point_hex(p), ref._field_hex(x), ref._field_hex(y)])

    checked = []
    for case, (op, a, b, result) in expected.items():
        try:
            if op == "base":
                actual = coordinates({"value": ref.VALUE_BASE, "randomness": witness._R, "spend": witness._G}[a])
            elif op == "field":
                actual = ref._field_hex(ref._base(bytes.fromhex(a), "field"))
            elif op == "point":
                actual = coordinates(point(a))
            elif op == "add":
                actual = coordinates(ref._addition(point(a), point(b)))
            elif op in ("neg", "scale", "bits", "lift"):
                scalar = -1 if op == "neg" else ref._base(bytes.fromhex(b), "lift") if op == "lift" else int(b, 0)
                actual = coordinates(ref._scale(point(a), scalar))
            elif op == "fold":
                actual = ref.binding_key([] if a == "-" else map(point, a.split(",")), int(b, 0))
            else:
                continue  # money policy and raw bundle cases are separate
        except ref.ReferenceError:
            actual = "none"
        if actual != result:
            raise Refusal(f"{case}: independent integer/source and SDK expectations differ")
        checked.append(case)
    return checked


def campaign(output, scratch, toolchain, rust_target, env):
    dependency_count = lock_identity()
    cargo = ["cargo", f"+{toolchain}", "run", "--locked", "--offline", "--quiet",
        "--manifest-path", str(RUST / "Cargo.toml")]
    target = rust_target or scratch / "reference-target"
    reference = command(cargo, PKG, {**env, "CARGO_TARGET_DIR": str(target)})
    if reference != (PKG / REFERENCE).read_bytes():
        raise Refusal("fresh SDK expectations differ from the selected reference")
    (output / "reference.tsv").write_bytes(reference)
    expected = rows(reference, 5)
    independent = independent_arithmetic(expected)
    pristine = command(["lean", "--run", "ArithmeticWorker.lean", str(REFERENCE)], PKG, env)
    totals = [0] * len(_WORK_COLUMNS)
    if differences := _compare(expected, pristine, work_totals=totals):
        raise Refusal(f"pristine concrete mismatch: {sorted(differences)}")
    (output / "concrete.tsv").write_bytes(pristine)
    reports = {}
    for name, module, patch, targets in mutations(expected):
        actual, artifacts = mutant_observations(name, module, patch, scratch, output, env)
        differences = compare_mutant(expected, actual)
        (output / f"{name}.tsv").write_bytes(actual)
        if any(differences.get(case) != value for case, value in targets.items()):
            raise Refusal(f"{name}: expected semantic stage not reached: {sorted(differences)}")
        if MONEY in differences:
            raise Refusal(f"{name}: unrelated contextual control changed")
        reports[name] = {"affected": sorted(differences), "required": targets, "sha256": digest(actual),
            "module_artifacts": artifacts}
    sources = [Path("ArithmeticWorker.lean"), Path("qualification/arithmetic-controls.py"), REFERENCE,
        *(RUST / name for name in ["Cargo.toml", "Cargo.lock", "src/main.rs"]),
        *(Path("ZpoonPallas") / f"{name}.lean" for name in ["Wire", "Decode", "Concrete"])]
    return {
        "case_count": len(expected), "reference_sha256": digest(reference), "concrete_sha256": digest(pristine),
        "matched_production_lock_dependencies": dependency_count,
        "independent_integer_cases": independent,
        "logical_work": dict(zip(_WORK_COLUMNS, totals)),
        "source_sha256": {str(path): digest((PKG / path).read_bytes()) for path in sources},
        "lean": command(["lean", "--version"], PKG, env).decode().strip(),
        "rustc": command(["rustc", f"+{toolchain}", "-vV"], PKG, env).decode().splitlines(),
        "reference_executable": {
            "sha256": digest((target / "debug/pallas-arithmetic-reference").read_bytes()),
            "format": command(["file", "-b", str(target / "debug/pallas-arithmetic-reference")],
                PKG, env).decode().strip(),
            "distributed": False,
        },
        "mutations": reports, "reader_controls": reader_controls(expected, pristine),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rust-toolchain", default="1.91.0")
    parser.add_argument("--rust-target", type=Path, help="reuse an isolated Cargo target directory")
    parser.add_argument("--scratch", type=Path, help="existing isolated scratch parent (e.g. on a fast local volume)")
    args = parser.parse_args()
    if not os.environ.get("LEAN_PATH"):
        parser.error("launch with lake env")
    args.output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="pallas-arithmetic-", dir=args.scratch) as root:
        target = args.rust_target.resolve() if args.rust_target else None
        report = campaign(args.output, Path(root).resolve(), args.rust_toolchain, target, dict(os.environ))
    (args.output / "summary.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"cases": report["case_count"], "mutations": len(report["mutations"])}))


if __name__ == "__main__":
    main()
