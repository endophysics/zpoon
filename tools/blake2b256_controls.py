"""Pure BLAKE2b-256: compile a fresh consumer before testing correspondence separately."""
from __future__ import annotations

import json
from pathlib import Path
import re
import shutil
import subprocess
import tomllib

import integrity
from historical_mutation import Edit, isolated_lean
from observations import identity
from offline_config import strict_json
from qualification import require, run_process
from zip244_cases import ZEBRA_VECTOR, zebra_vectors

MODULE = "Zcash.Primitives.Blake2b256"
DIR = MODULE.replace(".", "/")
TARGET = "blake2b256_smoke"
EXPECTATIONS = Path("fixtures/golden/blake2b256.json")
READ = "bytes[i % 256]'(Nat.lt_of_le_of_lt (Nat.mod_le i 256) h)"
ALIAS = Edit(f"{DIR}/Exec.lean", "def byte (", "bytes[i].toUInt64", f"({READ}).toUInt64")
MUTANTS = {
    "offset-exec": (ALIAS,),
    "offset-coupled": (
        ALIAS,
        Edit(f"{DIR}/Model.lean", "def padded (", "(bytes.data[i]?).getD 0",
             f"if h : i < bytes.size then {READ} else 0"),
        # The model now has the same bounds split. No new addressing premise.
        Edit(f"{DIR}/Proofs.lean", "private theorem byte_spec ",
             "  split\n  next h => rw [getElem?_pos a.data i h]; rfl\n  next h => rw [getElem?_neg a.data i h]; rfl",
             "  split <;> rfl"),
    ),
    "high-coupled": (
        Edit(f"{DIR}/Compression/Exec.lean", "def compress (", "  let v := v.set 13 (v[13] ^^^ t1)\n", ""),
        Edit(f"{DIR}/Compression/Spec.lean", "def compress (",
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


def scoped_audit(consumer: Path, lake: str, contract: dict, name: str) -> dict:
    """Compare the elaborated primitive slice only. Not a substitute for `zpoon.py check`."""
    proof_failed = name == "offset-exec"
    module = MODULE + (".Model" if proof_failed else ".Proofs")
    cmd = [lake, "env", "lean", "--run", "../../lean/Zcash/Meta/IntegrityExport.lean", "--",
           "--module", "Blake2b256Smoke", "--module", module,
           "--owned-prefix", "Zcash", "--owned-prefix", "Tests", "--owned-prefix", "Blake2b256Smoke"]
    export = json.loads(subprocess.check_output(cmd, cwd=consumer))
    require(not export["integrity_violations"], f"{name}: unsafe or admitted declarations")
    declarations = {r["name_text"]: r for r in export["declarations"]}
    reached, pending = set(), ["main"]
    while pending:
        symbol = pending.pop()
        if symbol not in reached:
            reached.add(symbol)
            pending.extend(declarations[symbol]["dependencies"]["owned"])
    required = {MODULE + suffix for suffix in (".hash", ".Batch.ideal", ".Batch.check", ".Compression.compress")}
    required.add("Zcash.Transaction.Digest.V5.Staged.runM")
    require(required <= reached and not any(s.startswith("Zcash.Runtime.SignatureDigest.") for s in reached),
            f"{name}: compiled consumer does not use the pure BLAKE2b-256 path")
    current = {r["name"]: r for r in integrity._semantic_definition_rows(declarations)}
    selected = {r["name"]: r for r in contract["definitions"]}
    changed = {key for key, row in current.items() if key.startswith(MODULE + ".") and
               row["local_digest"] != selected[key]["local_digest"]}
    wanted = {"baseline": set(), "offset-exec": {"Exec.byte"}, "offset-coupled": {"Exec.byte", "Model.padded"},
              "high-coupled": {"Compression.compress", "Compression.Spec.compress"}}[name]
    require({MODULE + "." + s for s in wanted} <= changed and bool(changed) == bool(wanted),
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
            version, _, _ = run_process(consumer, out, "toolchain", [lake, "env", "lean", "--version"], launches)
            require(pin["source_commit"] in version and pin["release"].lstrip("v") in version, "wrong compiler")
            row["lean"] = version.strip()
            build = [lake, "--no-cache", "--rehash", "build"]
            run_process(consumer, out, "build", [*build, TARGET], launches, timeout=300)
            binary = consumer / ".lake/build/bin" / TARGET
            require(not binary.is_symlink(), "expected a freshly linked consumer")
            row["binary"] = identity(binary, executable=True)
            _, stdout, status = run_process(consumer, out, "execute", [str(binary), str(source)], launches,
                                            timeout=30, check=False)
            require(identity(binary, executable=True) == row["binary"] and identity(source) == tx,
                    f"{name}: binary or input changed")
            rows = strict_json(Path(stdout).read_bytes(), stdout)
            row.update(observations(name, rows, status, frozen))
            log, _, code = run_process(lean, out, "proofs", [*build, MODULE + ".Proofs"], launches,
                                       timeout=120, check=False)
            if name == "offset-exec":
                require(code != 0 and f"{DIR}/Proofs.lean:" in log and "rfl" in log and "i % 256" in log,
                        "implementation-only fault did not fail byte refinement as intended")
                row["proof"] = "byte_spec rejected"
            else:
                require(code == 0, f"{name}: correspondence build failed; see {out}")
                row["proof"] = "passed"
            row["scopedIntegrity"] = scoped_audit(consumer, lake, contract, name)
        results.append(row)
    require(identity(root / EXPECTATIONS) == fixture, "host expectations changed during campaign")
    return dict(toolchain=pin["toolchain"], driver=identity(original / target), expectedFixture=fixture,
                vectors=identity(root / "lean/Tests/Blake2b256Vectors.lean"), zebra=identity(root / ZEBRA_VECTOR),
                shielded=tx, expected=frozen, baseline=results[0], mutants=results[1:])
