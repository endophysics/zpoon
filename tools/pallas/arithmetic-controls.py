#!/usr/bin/env python3
"""Run in the unified package's Lake environment with a prebuilt Rust reference."""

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

ROOT = Path(__file__).resolve().parents[2]
PKG = ROOT / "lean"
TOOLS = ROOT / "tools/pallas"
REFERENCE = TOOLS / "arithmetic-expected.tsv"
RUST = TOOLS / "arithmetic-reference"
PRIMITIVE = Path("Zcash/Primitives/Pallas")
RUNNER = Path("Zcash/Runtime/Pallas/Arithmetic.lean")

sys.path.insert(0, str(ROOT / "tools"))
from lean_artifacts import checked_lean_toolchain, module_files, require_package
from lean_header import read_header

_FROZEN = {
    REFERENCE: "ebcd8102f1715b95e93996e12b9e4a1516322ecbb19874472f450202a27a36c7",
    RUST / "Cargo.toml": "d2b32b82392914863ba56326b782b5793f762f58f5246df0c06b1c3ac61b6e76",
    RUST / "Cargo.lock": "9c0703d0a7faaa01d50ea22ea3767e2ca17426520feb272f0a2a5d86a07c2aa3",
    RUST / "src/main.rs": "aa06eac867dd8e14ea9cb48ab8ef056db9854f3b74f1faa54c114d82ed7cbc1b",
}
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
    if differences := _compare(expected, data, work_totals=counts):
        raise Refusal(f"pristine concrete mismatch: {sorted(differences)}")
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
    original = lines[0].rstrip("\n").split("\t")
    results = []
    for label, column, value, reason in [
        ("result-only-poison", 4, "none", "pristine concrete mismatch"),
        ("work-only-poison", 5, str(int(original[5]) + 1), "logical work mismatch"),
    ]:
        fields = original.copy()
        fields[column] = value
        altered = ("\t".join(fields) + "\n" + "".join(lines[1:])).encode()
        # Even if the producer's digest and summary are repaired, the
        # fixture/result comparison and independent work model must reject.
        counts = zip(*([int(x) for x in line.split("\t")[5:]] for line in altered.decode().splitlines()))
        summary = {"concrete_sha256": digest(altered), "logical_work": dict(zip(_WORK_COLUMNS, map(sum, counts)))}
        try:
            verify_work(expected, altered, summary)
        except Refusal as refusal:
            if reason not in str(refusal):
                raise
        else:
            raise RuntimeError(f"reader did not reject: {label}")
        results.append(label)
    return ["omitted-case", "substituted-case-input", *results]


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


def local_graph():
    """Topologically order the runner's actual project and port imports."""
    graph = {}

    def visit(relative):
        if relative in graph:
            return
        vendor = relative.parts[0] in ("CompElliptic", "CompPoly")
        source = (PKG / "vendor" if vendor else PKG) / relative
        header = read_header(source.read_text())
        imports = []
        for edge in header.imports:
            if edge.module.partition(".")[0] in ("Zcash", "CompElliptic", "CompPoly"):
                target = Path(*edge.module.split(".")).with_suffix(".lean")
                visit(target)
                imports.append(target)
        graph[relative] = imports

    visit(RUNNER)
    return graph


def environments(env):
    """Reject stale workspace roots, leaving only pinned upstreams in the overlay."""
    require_package(PKG)
    built = PKG / ".lake/build/lib/lean"
    manifest = json.loads((PKG / "lake-manifest.json").read_bytes())
    allowed = {(PKG / manifest["packagesDir"] / p["name"] / ".lake/build/lib/lean").resolve()
               for p in manifest["packages"]}
    prefix = Path(command(["lean", "--print-prefix"], PKG, env).decode().strip())
    allowed.add((prefix / "lib/lean").resolve())
    paths = [(PKG / path).resolve() for path in env["LEAN_PATH"].split(os.pathsep) if path]
    if set(paths) != allowed | {built} or len(paths) != len(allowed) + 1:
        raise Refusal("LEAN_PATH is not the selected unified package's Lake environment")
    return built, [str(path) for path in paths if path != built], prefix / "bin/lean"


class MutationOverlay:
    def __init__(self, scratch, lean, built, upstream, env):
        self.lean = lean
        self.built = built
        self.lib = scratch / "lib"
        self.src = scratch / "src"
        self.env = {**env, "LEAN_PATH": os.pathsep.join((str(self.lib), *upstream))}
        self.env.pop("LEAN_SRC_PATH", None)
        self.graph = local_graph()
        self.groups = {}
        self.dirty = None
        for module in self.graph.keys() - {RUNNER}:
            paths = tuple(module_files(module.with_suffix(".olean")).values())
            self.groups[module] = paths
            (self.lib / paths[0]).parent.mkdir(parents=True, exist_ok=True)
        runner = self.src / RUNNER
        runner.parent.mkdir(parents=True)
        shutil.copyfile(PKG / RUNNER, runner)

    def restore(self, paths):
        for path in paths:
            shutil.copyfile(self.built / path, self.lib / path)

    def observe(self, name, edited_module, patch, evidence):
        edited = PRIMITIVE / f"{edited_module}.lean"
        if edited not in self.groups:
            raise Refusal(f"{name}: mutated module is not in the arithmetic runner's imports")
        # A topological pass marks the complete affected reverse closure.
        # The runner is elaborated by --run from source, never imported.
        affected = set()
        for module, imports in self.graph.items():
            if module == edited or affected.intersection(imports):
                affected.add(module)
        changed = [module for module in self.graph if module in affected and module != RUNNER]
        # Populate the clean side of the closure once, then restore only
        # modules affected by the previous mutation but pristine for this one.
        # Never link pristine artifacts or let Lean fall back to their root.
        previous = self.dirty
        if previous is not None:
            for module in changed:
                for path in self.groups[module]:
                    (self.lib / path).unlink()
        for module in (self.groups.keys() if previous is None else previous) - affected:
            self.restore(self.groups[module])
            if previous is not None:
                (self.src / module).unlink()
        self.dirty = set(changed)
        artifacts = {}
        for module in changed:
            source = PKG / module
            target = self.src / module
            target.parent.mkdir(parents=True, exist_ok=True)
            if module == edited:
                original = source.read_text()
                effective = patch(original)
                header = lambda text: [(edge.module, edge.meta, edge.exported, edge.import_all)
                                       for edge in read_header(text).imports]
                if header(original) != header(effective):
                    raise Refusal(f"{name}: mutation changed the selected imports")
                label = (Path("lean") / module).as_posix()
                delta = difflib.unified_diff(original.splitlines(True), effective.splitlines(True), label, label)
                (evidence / f"{name}.diff").write_text("".join(delta))
                target.write_text(effective)
            else:
                shutil.copyfile(source, target)
            command([self.lean, "-R", ".", "-o", str(self.lib / module.with_suffix(".olean")), str(module)],
                    self.src, self.env)
            for path in self.groups[module]:
                artifacts[path.as_posix()] = digest((self.lib / path).read_bytes())
        result = command([self.lean, "--run", str(RUNNER), "--observe", str(REFERENCE)], self.src, self.env)
        return result, artifacts


def lock_identity():
    for path, pinned in _FROZEN.items():
        if digest(path.read_bytes()) != pinned:
            raise Refusal(f"changed issued arithmetic fixture: {path.relative_to(ROOT)}")
    packages = lambda path: tomllib.loads(path.read_text())["package"]
    production = {(p["name"], p["version"], p.get("checksum")) for p in
        packages(ROOT / "crates/offline-native/Cargo.lock")}
    closure = {(p["name"], p["version"], p.get("checksum")) for p in
        packages(RUST / "Cargo.lock") if p.get("source")}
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


def campaign(output, scratch, toolchain, rust_reference, env):
    built, upstream, lean = environments(env)
    version = command([lean, "--version"], PKG, env).decode().strip()
    checked_lean_toolchain(ROOT, version)
    dependency_count = lock_identity()
    reference = command([rust_reference], PKG, env)
    if reference != REFERENCE.read_bytes():
        raise Refusal("fresh SDK expectations differ from the selected reference")
    (output / "reference.tsv").write_bytes(reference)
    expected = rows(reference, 5)
    independent = independent_arithmetic(expected)
    pristine = command([lean, "--run", str(RUNNER), str(REFERENCE)], PKG, env)
    totals = [0] * len(_WORK_COLUMNS)
    if differences := _compare(expected, pristine, work_totals=totals):
        raise Refusal(f"pristine concrete mismatch: {sorted(differences)}")
    (output / "concrete.tsv").write_bytes(pristine)
    reports = {}
    overlay = MutationOverlay(scratch, lean, built, upstream, env)
    for name, module, patch, targets in mutations(expected):
        actual, artifacts = overlay.observe(name, module, patch, output)
        differences = compare_mutant(expected, actual)
        (output / f"{name}.tsv").write_bytes(actual)
        if any(differences.get(case) != value for case, value in targets.items()):
            raise Refusal(f"{name}: expected semantic stage not reached: {sorted(differences)}")
        if MONEY in differences:
            raise Refusal(f"{name}: unrelated contextual control changed")
        reports[name] = {"affected": sorted(differences), "required": targets, "sha256": digest(actual),
            "module_artifacts": artifacts}
    sources = [PKG / RUNNER, Path(__file__).resolve(), *_FROZEN,
               *(PKG / PRIMITIVE / f"{name}.lean" for name in ("Wire", "Decode", "Concrete"))]
    return {
        "case_count": len(expected), "reference_sha256": digest(reference), "concrete_sha256": digest(pristine),
        "matched_production_lock_dependencies": dependency_count,
        "independent_integer_cases": independent,
        "logical_work": dict(zip(_WORK_COLUMNS, totals)),
        "source_sha256": {path.relative_to(ROOT).as_posix(): digest(path.read_bytes()) for path in sources},
        "lean": version,
        "rustc": command(["rustc", f"+{toolchain}", "-vV"], PKG, env).decode().splitlines(),
        "reference_executable": {
            "sha256": digest(rust_reference.read_bytes()),
            "format": command(["file", "-b", str(rust_reference)],
                PKG, env).decode().strip(),
            "distributed": False,
        },
        "mutations": reports, "reader_controls": reader_controls(expected, pristine),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rust-toolchain", default="1.91.0")
    rust = parser.add_mutually_exclusive_group()
    rust.add_argument("--rust-target", type=Path, help="reuse an isolated Cargo target directory")
    rust.add_argument("--rust-reference", type=Path, help="reuse an independently identified reference executable")
    parser.add_argument("--scratch", type=Path, help="existing isolated scratch parent (e.g. on a fast local volume)")
    args = parser.parse_args()
    if not os.environ.get("LEAN_PATH"):
        parser.error("launch with lake env")
    args.output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="pallas-arithmetic-", dir=args.scratch) as root:
        scratch = Path(root).resolve()
        reference = args.rust_reference
        if reference is None:
            target = args.rust_target.resolve() if args.rust_target else scratch / "reference-target"
            subprocess.run(["cargo", f"+{args.rust_toolchain}", "build", "--locked", "--offline",
                            "--manifest-path", RUST / "Cargo.toml", "--target-dir", target], check=True)
            reference = target / "debug/pallas-arithmetic-reference"
        report = campaign(args.output, scratch, args.rust_toolchain, reference.resolve(strict=True), dict(os.environ))
    (args.output / "summary.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"cases": report["case_count"], "mutations": len(report["mutations"])}))


if __name__ == "__main__":
    main()
