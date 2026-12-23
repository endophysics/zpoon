"""Pure BLAKE2b-256: compile a fresh consumer before testing correspondence separately."""
from __future__ import annotations

import difflib
from pathlib import Path
import re
import shutil
import tomllib

import integrity
from historical_mutation import Edit, apply_edit, isolated_lean, lean_inventory
from historical_v5_bytes import _strict_equal as equal
from observations import canonical_hash, identity, sha256
from offline_config import strict_json
from qualification import require, run_process
from zip244_cases import ZEBRA_VECTOR, zebra_vectors

MODULE = "Zcash.Primitives.Blake2b256"
TARGET = "blake2b256_smoke"
EXPECTATIONS = Path("fixtures/golden/blake2b256.json")
ETH = "EthLib.Cryptography.Hash.Blake2b"
EXEC = "ethlib/EthLib/Cryptography/Hash/Blake2b"
PROOF = "ethlib/EthLib/Cryptography/Proofs/Hash/Blake2b"
# Alias only real message positions. Preserve right padding, including the last partial word.
ALIAS = Edit(f"{EXEC}/Digest.lean", "def blockWords (", "wordLE (paddedByte msg)",
             "wordLE (fun j => if j < msg.size then paddedByte msg (j % 256) else 0)")
MUTANTS = {
    "offset-exec": (ALIAS,),
    "offset-coupled": (
        ALIAS,
        Edit(f"{PROOF}/Model.lean", "def block (", "word (byte msg)",
             "word (fun j => if j < msg.size then byte msg (j % 256) else 0)"),
    ),
    "high-coupled": (
        Edit(f"{EXEC}.lean", "def compress (", "  let v := v.set 13 (v[13] ^^^ t1)\n", ""),
        Edit(f"{PROOF}/Compression.lean", "def compress (",
             "  let v := v.set 13 (v[13] ^^^ (t >>> 64).setWidth 64)\n", ""),
    ),
}

# Keep the case inventory independent of the executable. No hashing oracle is invoked here.
CASES = {
    *(f"counting-{n}" for n in (0, 127, 128, 129, 256, 257)), "zero-person-128", "offset-257",
    *(f"pattern-{n}" for n in (1, 7, 8, 9, 255, 383, 384, 385, 511, 512, 513, 65537)),
    *(f"eip152-{n}" for n in (4, 5, 6, 7)), "high-word-0", "high-word-12",
    "counter-minus", "counter-carry", "counter-plus", "counter-max",
    "batch-empty", "batch-offset", "v5-2", "v5-0",
}
OFFSET_FAILURES = {"offset-257", "batch-offset", "v5-0",
                   *(f"pattern-{n}" for n in (383, 384, 385, 511, 512, 513, 65537))}
HIGH_FAILURES = {"high-word-0", "high-word-12", "counter-carry", "counter-plus", "counter-max"}


def valid_hex(key: str, value: str) -> bool:
    width = 16 if key == "high-word-0" else 128 if key.startswith(("eip152-", "high-", "counter-")) else 64
    return isinstance(value, str) and len(value) == width and re.fullmatch("[0-9a-f]+", value) is not None


def load_expected(path: Path) -> dict[str, str]:
    fixture = strict_json(path.read_bytes(), path)
    expected = fixture.get("expected") if isinstance(fixture, dict) else None
    require(isinstance(expected, dict) and expected.keys() == CASES, "wrong host fixture inventory")
    for key, value in expected.items():
        require(valid_hex(key, value), f"malformed host answer for {key}")
    return expected


def observations(name: str, rows: list[dict], status: int, expected: dict[str, str]) -> dict:
    require(isinstance(expected, dict) and expected.keys() == CASES, "complete host expectations required")
    require(isinstance(rows, list) and len(rows) == len(CASES), f"{name}: wrong BLAKE2b-256 work count")
    actual = {}
    for row in rows:
        require(isinstance(row, dict) and row.keys() == {"id", "expected", "actual"},
                f"{name}: malformed observation")
        key = row["id"]
        require(isinstance(key, str) and key in expected and key not in actual,
                f"{name}: unknown or duplicate case {key!r}")
        require(row["expected"] == expected[key],
                f"{name}: {key} reported expectation differs from host fixture (exit {status})")
        require(valid_hex(key, row["actual"]), f"{name}: malformed output {key}")
        actual[key] = row["actual"]
    failed = {k for k in CASES if actual[k] != expected[k]}
    wanted = set()
    if name.startswith("offset-"):
        wanted = OFFSET_FAILURES
        # Independently frozen BLAKE2b-256 of 257 zeros with the binary personalization.
        require(actual["offset-257"] == actual["batch-offset"] ==
                "dc4481a5a31491244a36804cd91c7f9b25a1d2a776b1e1945cd2792d3a9f2b9d", "wrong alias result")
    elif name == "high-coupled":
        wanted = HIGH_FAILURES
        # IV[5] unchanged; reference C compression with both counter words zero.
        require(actual["high-word-0"] == "1f6c3e2b8c68059b" and actual["high-word-12"] == actual["counter-carry"] ==
                "7eee4741a283167e6e17830ef0f291e9a5680677eff571f873c6615fa457eb23"
                "23a31863b0c53f3716942e53114cfe1c810a55a3a0da5e51a702fea215b47b9c", "wrong counter result")
    require(failed == wanted and type(status) is int and status == int(bool(wanted)),
            f"{name}: unexpected behavioral result (exit {status}, mismatches {sorted(failed)})")
    return dict(executions=len(rows), actual=actual, mismatches=sorted(failed))


def _commands(lake, name, binary, source):
    build = [lake, "--no-cache", "--rehash", "build"]
    module = MODULE + (".Model" if name == "offset-exec" else ".Proofs")
    return {
        "toolchain": ([lake, "env", "lean", "--version"], None),
        "build": ([*build, TARGET, "+Zcash.Meta.CompilerLowering"], 300),
        "execute": ([str(binary), str(source)], 30),
        "proofs": ([*build, MODULE + ".Proofs"], 120),
        "audit": ([lake, "env", "lean", "--run", "../../lean/Zcash/Meta/IntegrityExport.lean", "--",
                   "--module", "Blake2b256Smoke", "--module", module,
                   "--owned-prefix", "Zcash", "--owned-prefix", "EthLib",
                   "--owned-prefix", "Tests", "--owned-prefix", "Blake2b256Smoke"], 120),
    }


def _proof(name, code, log):
    if name == "offset-exec":
        require(code == 1 and "Proofs/Hash/Blake2b/Digest.lean:" in log and
                "unsolved goals" in log and "% 256" in log,
                "implementation-only fault did not fail block decoding refinement as intended")
        return "blockWords_toBitVec rejected"
    require(code == 0, f"{name}: correspondence build failed")
    return "passed"


def _audit(path: Path, cmd: list[str], contract: dict, name: str) -> dict:
    """Compare the elaborated primitive slice only. Not a substitute for `zpoon.py check`."""
    proof_failed = name == "offset-exec"
    export = strict_json(path.read_bytes(), path)
    require(not export["integrity_violations"], f"{name}: unsafe or admitted declarations")
    declarations = {r["name_text"]: r for r in export["declarations"]}
    reached, pending = set(), ["main"]
    while pending:
        symbol = pending.pop()
        if symbol not in reached:
            reached.add(symbol)
            pending.extend(declarations[symbol]["dependencies"]["owned"])
    required = {MODULE + suffix for suffix in (".hash", ".Batch.ideal", ".Batch.check")}
    required.update({ETH + ".hash256", ETH + ".compress"})
    required.add("Zcash.Transaction.Digest.V5.Staged.runM")
    require(required <= reached and not any(s.startswith("Zcash.Runtime.SignatureDigest.") for s in reached),
            f"{name}: compiled consumer does not use the pure BLAKE2b-256 path")
    current = {r["name"]: r for r in integrity._semantic_definition_rows(declarations)}
    selected = {r["name"]: r for r in contract["definitions"]}
    changed = {key for key, row in current.items() if key.startswith((MODULE + ".", ETH + ".")) and
               row["local_digest"] != selected[key]["local_digest"]}
    wanted = {"baseline": set(), "offset-exec": {"blockWords"}, "offset-coupled": {"blockWords", "Spec.block"},
              "high-coupled": {"compress", "Spec.compress"}}[name]
    require({ETH + "." + s for s in wanted} <= changed and bool(changed) == bool(wanted),
            f"{name}: unexpected local definition drift: {sorted(changed)}")
    hashes = {}
    for key in (MODULE + ".hash", MODULE + ".Model.hash"):
        before, after = selected[key]["semantic_digest"], current[key]["semantic_digest"]
        require((before != after) == (bool(wanted) and not (proof_failed and key.endswith(".Model.hash"))),
                f"{name}: unexpected transitive drift: {key}")
        hashes[key] = dict(selected=before, observed=after)
    claims = {}
    if not proof_failed:
        types = {r["name_text"]: r for r in contract["declarations"]}
        for suffix in ("Compression.compress_toBitVec", "hash_eq_model", "ideal_hash_truthful"):
            key = MODULE + "." + suffix
            row = declarations[key]
            require(integrity.digest(row["type"]) == types[key]["type_digest"] and
                    row["axioms"] == types[key]["axioms"], f"{name}: changed type or assumptions for {key}")
            claims[key] = dict(typeSha256=types[key]["type_digest"], axioms=row["axioms"])
    return dict(command=cmd, reached=sorted(required), changedDefinitions=sorted(changed),
                semanticDigests=hashes, claims=claims)


def run(root: Path, output: Path, lake: str, contract: dict, *, mutations: bool) -> dict:
    pin = tomllib.loads((root / "toolchains.lock.toml").read_text())["lean"]
    vectors = zebra_vectors(root)  # checks the exact pinned Zebra source before extracting bytes
    fixture = identity(root / EXPECTATIONS)
    frozen = load_expected(root / EXPECTATIONS)
    require(all(frozen[f"v5-{i}"] == vectors[i]["txid"].hex() for i in (0, 2)), "wrong ZIP-244 literals")
    source = output / "zip244-0.bin"
    source.write_bytes(vectors[0]["tx"])
    tx = identity(source)
    original = root / "examples/downstream"
    target = "Blake2b256Smoke.lean"
    results = []
    for name in ["baseline", *(MUTANTS if mutations else ())]:
        out = output / name
        out.mkdir()
        launches = []
        row = dict(id=name, launches=launches)
        with isolated_lean(root, out, MUTANTS.get(name, ()), row) as lean:
            consumer = lean.parent / "examples/downstream"
            consumer.mkdir(parents=True)
            for file in ("lakefile.toml", "lean-toolchain", target):
                shutil.copyfile(original / file, consumer / file)
            require((consumer / "lean-toolchain").read_text().strip() == pin["toolchain"] ==
                    (lean / "lean-toolchain").read_text().strip(), "unexpected Lean pin")
            # Keep the actual edited files and execute the retained binary, not a
            # pathname that disappears with the isolated Lake project.
            for change in row["changes"]:
                path = out / change["path"]
                path.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(lean.parent / change["path"], path)
            binary = out / TARGET
            commands = _commands(lake, name, binary, source)
            for label, (command, timeout) in commands.items():
                cwd = lean if label == "proofs" else consumer
                log, stdout, status = run_process(cwd, out, label, command, launches, timeout=timeout,
                    check=label not in ("execute", "proofs"), read_transcript=label == "proofs")
                if label == "toolchain":
                    # Lake may announce manifest creation on stderr. Only stdout is the compiler identity.
                    version = Path(stdout).read_text().strip()
                    require(pin["source_commit"] in version and pin["release"].lstrip("v") in version, "wrong compiler")
                    row["lean"] = version
                elif label == "build":
                    built = consumer / ".lake/build/bin" / TARGET
                    require(not built.is_symlink(), "expected a freshly linked consumer")
                    shutil.copy2(built, binary)
                    row["binary"] = identity(binary, executable=True)
                elif label == "execute":
                    require(identity(binary, executable=True) == row["binary"] and identity(source) == tx,
                            f"{name}: binary or input changed")
                    row.update(observations(name, strict_json(Path(stdout).read_bytes(), stdout), status, frozen))
                elif label == "proofs":
                    row["proof"] = _proof(name, status, log)
                else:
                    row["scopedIntegrity"] = _audit(Path(stdout), command, contract, name)
        results.append(row)
    require(identity(root / EXPECTATIONS) == fixture, "host expectations changed during campaign")
    return dict(toolchain=pin["toolchain"], driver=identity(original / target), expectedFixture=fixture,
                vectors=identity(root / "lean/Tests/Blake2b256Vectors.lean"), zebra=identity(root / ZEBRA_VECTOR),
                shielded=tx, expected=frozen, baseline=results[0], mutants=results[1:])


def check_fresh(root, output, deps, contract, tools, report):
    """Reconsume the exact compiled primitive experiments in a paired capsule."""
    origin = Path(deps["output"]) / "primitive"
    live = Path(deps["root"])
    frozen = load_expected(root / EXPECTATIONS)
    original = lean_inventory(root / "lean")

    def bound(path, original_path):
        return identity(path) | {"path": str(original_path)}

    source = output / "zip244-0.bin"
    equal(source.read_bytes(), zebra_vectors(output)[0]["tx"], "original Zebra transaction")
    equal(report["shielded"], bound(source, origin / source.name), "primitive tx")
    for role, name in (("driver", "examples/downstream/Blake2b256Smoke.lean"), ("expectedFixture", EXPECTATIONS),
                       ("vectors", "lean/Tests/Blake2b256Vectors.lean")):
        equal(report[role], bound(root / name, live / name), "primitive " + role)
    equal(report["zebra"], bound(output / ZEBRA_VECTOR, live / ZEBRA_VECTOR), "primitive vector source")
    equal(report["expected"], frozen, "primitive expectations")
    equal(report["toolchain"], (root / "lean/lean-toolchain").read_text().strip(), "primitive toolchain")
    for name, row in zip(["baseline", *MUTANTS], [report["baseline"], *report["mutants"]], strict=True):
        out = output / name
        equal(row["id"], name, "primitive case")
        changed = original.copy()
        patch = []
        changes = []
        for edit in MUTANTS.get(name, ()):
            filename = "lean/" + edit.path
            before = (root / filename).read_text()
            after = apply_edit(before, edit)
            equal((out / filename).read_bytes(), after.encode(), name + " mutant source")
            changed[edit.path] = sha256(out / filename)
            changes.append(dict(path=filename, before=original[edit.path], after=changed[edit.path]))
            patch.extend(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                                              "a/" + filename, "b/" + filename))
        equal((out / "mutation.diff").read_text(), "".join(patch), name + " patch")
        equal(row["patch"], bound(out / "mutation.diff", origin / name / "mutation.diff"), name + " patch identity")
        equal(row["changes"], sorted(changes, key=lambda x: x["path"]), name + " mutation sites")
        equal(row["baselineLeanSha256"], canonical_hash(original), name + " baseline")
        equal(row["mutantLeanSha256"], canonical_hash(changed), name + " candidate")
        equal(row["binary"], bound(out / TARGET, origin / name / TARGET), name + " compiled consumer")
        commands = _commands(tools["lake"]["path"], name, origin / name / TARGET, origin / source.name)
        for (label, (argv, timeout)), launch in zip(commands.items(), row["launches"], strict=True):
            status = int(label == "execute" and name != "baseline" or label == "proofs" and name == "offset-exec")
            expected = dict(label=label, command=argv, exitCode=status)
            if timeout is not None:
                expected.update(timeoutSeconds=timeout, timedOut=False)
            for stream in ("stdout", "stderr"):
                filename = f"{label}.{stream}.log"
                expected[stream] = bound(out / filename, origin / name / filename)
            equal(launch, expected, name + " " + label + " launch")
            stdout = out / f"{label}.stdout.log"
            if label == "execute":
                result = observations(name, strict_json(stdout.read_bytes(), stdout), status, frozen)
                equal({k: row[k] for k in result}, result, name + " observed answers")
            elif label == "audit":
                equal(row["scopedIntegrity"], _audit(stdout, argv, contract, name), name + " primitive audit")
            elif label == "toolchain":
                equal(row["lean"], deps["toolchains"]["lean"], name + " selected compiler")
                equal(stdout.read_text().strip(), row["lean"], name + " observed compiler")
            elif label == "proofs":
                log = stdout.read_text() + (out / "proofs.stderr.log").read_text()
                equal(row["proof"], _proof(name, status, log), name + " proof outcome")
