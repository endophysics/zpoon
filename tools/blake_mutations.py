#!/usr/bin/env python3
"""Issue and reconsume bounded BLAKE functional mutation observations.

Legacy BLAKE2s retained no per-mutant successful stdout: its report is bound
only to the frozen delivered report and script, not represented as a raw run.
Retained checks never execute evidence-supplied code.
"""

import argparse
import hashlib
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile

import blake_mutations_b as b
import blake_mutations_s as s
import ethlib_dependency
from observations import canonical_hash, sha256
from v7_digest_json import encoded, load, equal

LEAN = Path(__file__).resolve().parents[1] / "lean"
B = "blake2b"
S = "blake2s"
FAMILIES = (B, S)
REPORT = {B: "results.json", S: "mutation-results.json"}
FIELD = {B: "results", S: "cases"}
WIDTH = {B: "bytes", S: "observed_bytes"}
COUPLED = {B: "coupled-256-as-512", S: "coupled-personal-offset-16"}
PROBE = {B: b.probe, S: s.PROBE}
REFERENCE = {
    "blake2-impl.h": "bc0ead7f3259a415325fa40ddebb1876f903d5062d888fc5994e8b2d9e616ec4",
    "blake2.h": "389bc87a83cdd9e25569a294d01a3347970d117237a66eee9df8edd6058736a4",
    "blake2b-ref.c": "e2bf9872a8f0a51711b765936d420a7f8c34797db4d938948c24f2ddbc1dc588",
    "blake2s-ref.c": "645fb0212db0d6e15a1568da210ac3f7123da1ab4330d4fc0e33312d742d569a",
    "counter-driver.c": "b59298e4cf598b02e60919ffba53ee5309a9b35b40853b91cc41dee0937b40f2",
}

LEGACY = {
    "blake2b/replay.py": "113a3963c7ca75b9800f2c22bf8fdccf5ad4433105744ba49f14b3662baabc9a",
    "blake2b/raw.log": "a45e4db01494ec4fe17d5c9cf475285c8a7d5437ada55e17db040d2ba37ec3d2",
    "blake2s/replay_mutations.py": "098b8224e80172c1cb7e3b35278406965a135fa6fc4526c6f12665250be68aa5",
    "blake2s/mutation-results.json": "df41fa0423a01bec57c0f693dab9463b1fb138b22b38bcd340fb67589bd6868d",
    "blake2s/mutation-summary.txt": "8464a64951a3161fc3b0998eaac2ec720cda124191406a66b5077fce3c66047e",
}
# Historical BLAKE2s retained only these reported projections, not stdout.
LEGACY_S_ACTUAL = {
    "rotate-16": "f436ef2c9ba7122009fb729d9828286dd802ef91473a88e18e361891700b1074",
    "rotate-12": "0173753594b69d74405b21522e2a42f41f46908b8cab09d9e1788d567f0162da",
    "rotate-8": "0268a9d2a37b2486a4c331a49ca598b488e5d428e294ad6ba2d7706b6b5cd472",
    "rotate-7": "a0d3eb32a53c693caaa5de5fbf633face9f865df520269ed47cc32ee1eb9c9b1",
    "word-width-64-rotation": "23f1a6c5992af2650ecb2d0044609219715710509891e19b82383b1fe066d05e",
    "word-width-64-arithmetic": "925d67a598d96e05275476858352e9b11fad4c676e285227f9c99c68bc10d30c",
    "nine-rounds": "aef6adb47b956ad5051c667094f756467f545e250442b0d4ac4bcfe449518f1a",
    "lost-counter-high": "971f5df40cc87510c777adf5e3b84423b2b727914a462b9b1f99a91d5e92a7de",
    "swapped-counter-words": "4f28975b992b00feb29ba699812733859d642282c1afcd7eabe3f33c43bd236d",
    "personal-offset-16": "35b957da86cea10dfdf644c6d94d9a4c2b2ec5f0e3b042e8c6e70eaf221080c2",
    "coupled-personal-offset-16": "35b957da86cea10dfdf644c6d94d9a4c2b2ec5f0e3b042e8c6e70eaf221080c2",
    "personal-as-prefix": "dfb6ec37685ecc05980c00eeb51cf8cdeb82e7c7d55ff6ed8e407cbf22d38c80",
    "extra-final-block": "3ecd197cc36e153c2161c8bd6f2f62d3a96a70501fbd854fefd10a6a486091e2",
    "omitted-partial-final": "81edcc29f73f679448a6867ab0a7391235613a79af216a6c4eadf25ed99e4159",
    "counts-padding": "63f4b2bb6ed078a4b7d8de5fb25ad499c5253d4dfceba15aaee008c6994d0532",
    "output-word-big-endian": "1f40b29a0ba32801ecc42c2cab60b52127c82dd0be14fc4d39129abc29569fab",
    "twenty-byte-initialization": "aeb2d39221c406176389ea07529f29cd8d3881e1",
}
# BLAKE2/BLAKE2 ed1974ea: compress bytes 0..127, outlen=32, binary personal,
# t0/t1 from the indicated synthetic 128-bit counter, final flag false.
B_COUNTERS = {
    "counter:18446744073709551615": "1e42a4f7bffdc9cb712d746af903069ea1aeb84e7898ac6f9e0318e46be18519d5d83a90fab9c1af26be71513bc71382464df81845993114e62e9a1aa3c77d11",
    "counter:18446744073709551616": "26e8edbe283628ebde8451dc6c9645aad405914b3b83a49d4e68a6102d0cf682c3ea4fccc4a6af6cd582002185842a8c8e92bdad05f9dec2e8b247619193c271",
    "counter:18446744073709551623": "f72ee6ddf4a66c2fe4d2fb416aaef06ac54549e92bf29c7382ad19510c0ed3f84af3dd482235ca85d179f5db321ee7f4b86e5395f0794e733511430c5323ad5e",
    "counter:340282366920938463463374607431768211455": "9c3718ae93e83d96381b42f4a20dedcd1388f7a5e6966ee55d9a26bb584d594ecb2e636facb025c87956870874ca5e8d5dcf4f650b2baf82eddab7782e14af65",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def expectations(family):
    if family == "blake2s":
        expected = dict(s.EXPECTED)
        for n in (0, 1, 3, 63, 64, 65, 200):
            value = hashlib.blake2s(
                bytes(i % 256 for i in range(n)), person=bytes([0, 128, 255, 1, 2, 3, 4, 5])
            ).hexdigest()
            require(expected["hash:" + str(n)] == value, "BLAKE2s frozen hash disagreement")
        for key, data in [("zero:abc", b"abc"), ("zero:empty", b"")]:
            require(
                expected[key] == hashlib.blake2s(data).hexdigest(), "BLAKE2s standard vector disagreement"
            )
        return expected
    expected = dict(B_COUNTERS)
    for n in (0, 1, 3, 7, 8, 127, 128, 129, 255, 256, 257, 513):
        for label, person in [
            ("zero", bytes(16)),
            ("binary", bytes([0, 128, 255, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])),
        ]:
            for size in (32, 64):
                value = hashlib.blake2b(
                    bytes(i % 256 for i in range(n)), digest_size=size, person=person
                ).hexdigest()
                expected[f"h{size * 8}:{label}:{n}"] = value
                if size == 32:
                    expected[f"facade:{label}:{n}"] = value
    for n in (0, 1, 15, 16, 17, 32):
        expected[f"parse:{n}"] = "true" if n == 16 else "false"
    return expected


def mutations(family):
    return b.mut if family == "blake2b" else s.MUTANTS


def sources(lean, family):
    """Select source bytes only; never import a submitted module or its artifacts."""
    folder = lean / "Zcash/Primitives"
    if family == S:
        paths = sorted((folder / "Blake2s256").rglob("*.lean"))
        files = {p.relative_to(lean).as_posix(): p.read_text() for p in paths}
    else:
        files = {
            f"Zcash/Primitives/{name}.lean": (folder / (name + ".lean")).read_text()
            for name in (
                "Blake2b",
                "Blake2b256/Spec",
                "Blake2b256/Exec",
                "Blake2b256/Compression/Constants",
                "Blake2b256/Compression/Exec",
            )
        }
        files.update(
            {
                p.relative_to(lean / "ethlib").as_posix(): p.read_text()
                for p in ethlib_dependency.modules(lean).values()
            }
        )
    files["Probe.lean"] = PROBE[family]
    files["lean-toolchain"] = (lean / "lean-toolchain").read_text()
    files["lakefile.toml"] = 'name = "blake_mutants"\n[[lean_lib]]\nname = "Zcash"\n' + (
        '[[lean_lib]]\nname = "EthLib"\n' if family == B else ""
    )
    return files


def changed(family, baseline, mutation):
    name, path, old, new, _, _ = mutation
    paths = dict(baseline)
    if family == "blake2s":
        path = "Zcash/Primitives/Blake2s256/" + path

    def replace(p, a, z):
        require(paths[p].count(a) == 1, "non-unique mutation anchor: " + name)
        paths[p] = paths[p].replace(a, z, 1)

    if name == "word-width-64-arithmetic":
        prefix = "Zcash/Primitives/Blake2s256/"
        for f in ("Exec.lean", "Compression/Exec.lean", "Compression/Constants.lean"):
            paths[prefix + f] = paths[prefix + f].replace("UInt32", "UInt64")
        p = prefix + "Compression/Exec.lean"
        paths[p] = paths[p].replace("(x <<< (32 - n))", "(x <<< (64 - n))")
    else:
        replace(path, old, new)
    if name == "swapped-counter":
        replace(b.C, "v.set 13 (v[13] ^^^ t1)", "v.set 13 (v[13] ^^^ t0)")
    if name == "coupled-256-as-512":
        replace(
            b.M,
            "serialize 32 (by decide) (digestState 32 personal msg)",
            "serialize 32 (by decide) (digestState 64 personal msg)",
        )
        replace(
            b.D,
            "finalState_toBitVec 32 personal msg (by decide)",
            "finalState_toBitVec 64 personal msg (by decide)",
        )
    if name == "coupled-personal-offset-16":
        replace(
            "Zcash/Primitives/Blake2s256/Model.lean",
            "| i => if i < 24 then 0 else padded p.val (i - 24)",
            "| i => if i < 16 then 0 else if i < 24 then padded p.val (i - 16) else 0",
        )
    return paths


def probe_rows(text, expected, name):
    """Do not accept a missing row, a repeated witness, a prefix or a partial last line."""
    result = {}
    require(text.endswith("\n") and "\r" not in text, "probe framing: " + name)
    for line in text[:-1].split("\n"):
        key, _, value = line.rpartition(":")
        require(key in expected and key not in result, "probe inventory: " + name)
        if key.startswith("parse:"):
            require(value in ("true", "false"), "probe Boolean: " + name)
        else:
            require(
                len(value) == len(expected[key]) and re.fullmatch("[0-9a-f]+", value),
                "probe width or encoding: " + name,
            )
        result[key] = value
    require(result.keys() == expected.keys(), "probe inventory: " + name)
    return result


def checked_build(output, label):
    require(
        "Build completed successfully" in output and not re.search(r"^error:", output, re.M),
        "missing successful build: " + label,
    )


def checked_proof(family, code, output):
    require(type(code) is int and type(output) is str, "coupled proof status or log type")
    if family == B:
        require(code == 0, "BLAKE2b coupled proof")
        checked_build(output, "coupled proof")
        return {"coupled_proof_returncode": code}
    require(
        code == 1
        and "error: Zcash/Primitives/Blake2s256/Proofs.lean:25:4: Tactic `rfl` failed" in output
        and "Model.parameterByte p (24 + 0)" in output
        and "Build completed successfully" not in output,
        "BLAKE2s coupled parameter lemma",
    )
    return {"proof_check": {"returncode": code, "output": output}}


def comparison(family, item, expected, rows):
    if item is None:
        require(equal(rows, expected), "baseline raw observation")
        return {"id": "baseline", "classification": "pass", "differences": {}}
    name, _, _, _, key, width = item
    want, actual = expected[key][: 2 * width], rows[key][: 2 * width]
    require(actual != want, "surviving mutation: " + name)
    return {
        "id": name,
        "classification": "behavioral-kill",
        "witness": key,
        WIDTH[family]: width,
        "expected": want,
        "actual": actual,
    }


def verify_original(root, family, report):
    """The original b log has markers, not structured exit codes. The s log has no stdout."""
    expected = expectations(family)
    if family == S:
        require(isinstance(report, dict) and report.keys() == {"cases", "reference", "source"}
                and isinstance(report["cases"], list) and len(report["cases"]) == len(s.MUTANTS) + 1,
                "legacy BLAKE2s inventory")
        for record, item in zip(report["cases"][1:], s.MUTANTS, strict=True):
            actual = {item[4]: LEGACY_S_ACTUAL[item[0]]}
            selected = comparison(S, item, expected, actual)
            if item[0] == COUPLED[S]:
                proof = record["proof_check"]
                selected.update(checked_proof(S, proof["returncode"], proof["output"]))
            require(equal(record, selected), "legacy comparison: " + item[0])
        require(
            equal(report["cases"][0], {"id": "baseline", "classification": "pass", "differences": {}}),
            "legacy BLAKE2s reported baseline",
        )
    for name, value in LEGACY.items():
        if name.startswith(family + "/"):
            require(sha256(root / "primitives" / name) == value, "legacy identity: " + name)
    if family == S:
        return
    require(
        isinstance(report, dict)
        and report.keys() == {"identity", "expectations", "results"}
        and canonical_hash(report["identity"])
        == "11a53e5c2f6d45a38398d2be319ae9709ad9601e4f8e4c8626bd01d427d4b53c",
        "BLAKE2b source or tool identity",
    )
    require(equal(report["expectations"], expected), "BLAKE2b expectation table")
    log = (root / "primitives/blake2b/raw.log").read_text()
    reference = log.split("reference output\n", 1)[1].split("\nlake update\n", 1)[0]
    table = {k: v for k, v in expected.items() if not k.startswith(("facade:", "parse:"))}
    require(equal(probe_rows(reference, table, "reference"), table), "legacy C reference")
    items = [None, *b.mut]
    for i, (row, item) in enumerate(zip(report["results"], items, strict=True)):
        name = item[0] if item else "baseline"
        build, tail = log.split("\n" + name + " build\n", 1)[1].split("\n" + name + " probe\n", 1)
        checked_build(build, name)
        coupled = name == COUPLED[B]
        boundary = name + " coupled proof" if coupled else items[i + 1][0] + " build"
        text, after = tail.split("\n" + boundary + "\n", 1)
        selected = comparison(B, item, expected, probe_rows(text, expected, name))
        if coupled:
            selected.update(checked_proof(B, row["coupled_proof_returncode"], after))
        require(equal(row, selected), "legacy comparison: " + name)


def commands(family, name):
    target = "Zcash.Primitives.Blake2b256.Exec" if family == B else "Zcash.Primitives.Blake2s256.Exec"
    yield "build", ["lake", "build", target]
    yield "probe", ["lake", "env", "lean", "Probe.lean"]
    if name == COUPLED[family]:
        proof = (
            "EthLib.Cryptography.Proofs.Hash.Blake2b.Digest"
            if family == B
            else "Zcash.Primitives.Blake2s256.Proofs"
        )
        yield "proof", ["lake", "build", proof]


def reference_inputs(root, family):
    directory = root / ("refs/ref" if family == B else "primitives/blake2s/reference")
    names = ["blake2.h", "blake2-impl.h", family + "-ref.c"]
    if family == S:
        names.append("counter-driver.c")
    inputs = {}
    for name in names:
        data = (directory / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == REFERENCE[name], "C reference identity: " + name)
        inputs[name] = data
    if family == B:
        inputs["counter-driver.c"] = b.cdriver.encode()
    return inputs


def stage_output(stage, argv, label, *, failed_proof=False):
    require(
        isinstance(stage, dict)
        and stage.keys() == {"argv", "returncode", "stdout", "stderr"}
        and stage["argv"] == argv
        and isinstance(stage["stdout"], str)
        and isinstance(stage["stderr"], str),
        "stage command or shape: " + label,
    )
    require(equal(stage["returncode"], 1 if failed_proof else 0), "stage outcome: " + label)
    return stage["stdout"] + stage["stderr"]


def summarize(family, raw, base, reference):
    """Derive every comparison from successful stages and the independently selected inputs."""
    expected = expectations(family)
    require(
        isinstance(raw, dict)
        and raw.keys() == {"schema", "family", "sources", "reference", "runs"}
        and raw["schema"] == "blake-functional-stages-v1"
        and raw["family"] == family,
        "raw stage schema",
    )
    require(
        equal(raw["sources"], {k: hashlib.sha256(v.encode()).hexdigest() for k, v in base.items()}),
        "baseline source identity",
    )
    ref = raw["reference"]
    require(
        isinstance(ref, dict)
        and ref.keys() == {"inputs", "compile", "run"}
        and equal(ref["inputs"], {k: hashlib.sha256(v).hexdigest() for k, v in reference.items()}),
        "reference inputs",
    )
    stage_output(ref["compile"], CC, "reference compilation")
    text = stage_output(ref["run"], ["./reference"], "reference execution")
    if family == B:
        table = {k: v for k, v in expected.items() if not k.startswith(("facade:", "parse:"))}
        require(equal(probe_rows(text, table, "reference"), table), "C reference")
    else:
        want = "".join(f"{k[8:]} {v}\n" for k, v in expected.items() if k.startswith("counter:"))
        require(text == want, "C counter reference")

    records = []
    items = [None, *mutations(family)]
    require(type(raw["runs"]) is list and len(raw["runs"]) == len(items), "stage count")
    for run, item in zip(raw["runs"], items, strict=True):
        name = item[0] if item else "baseline"
        files = changed(family, base, item) if item else base
        steps = dict(commands(family, name))
        require(
            isinstance(run, dict) and run.keys() == {"id", "sourceSha256", *steps} and run["id"] == name,
            "stage identity: " + name,
        )
        require(run["sourceSha256"] == canonical_hash(files), "source mutation: " + name)
        checked_build(stage_output(run["build"], steps["build"], name + " build"), name)
        stage_output(run["probe"], steps["probe"], name + " probe")
        require(not run["probe"]["stderr"], "probe diagnostic: " + name)
        observed = probe_rows(run["probe"]["stdout"], expected, name)
        record = comparison(family, item, expected, observed)
        if "proof" in steps:
            text = stage_output(run["proof"], steps["proof"], name + " proof", failed_proof=family == S)
            record.update(checked_proof(family, run["proof"]["returncode"], text))
        # Bind the complete unprojected probe, even for the 20-byte controls.
        record["runSha256"] = canonical_hash(run)
        records.append(record)
    return {"expectations": expected, FIELD[family]: records}


def verify_family(root, family, legacy):
    folder = root / "primitives" / family
    report = load(folder / REPORT[family])
    if legacy:
        verify_original(root, family, report)
        return
    reference = reference_inputs(root, family)
    wanted = summarize(family, load(folder / "raw.log"), sources(LEAN, family), reference)
    verify_report(family, report, wanted)


def verify_report(family, report, wanted):
    require(
        isinstance(report, dict)
        and report.keys() == wanted.keys()
        and equal(report["expectations"], wanted["expectations"]),
        "expectation table: " + family,
    )
    records = report[FIELD[family]]
    require(isinstance(records, list) and len(records) == len(wanted[FIELD[family]]), "comparison count")
    for row, expected in zip(records, wanted[FIELD[family]], strict=True):
        require(equal(row, expected), "comparison: " + expected["id"])


def verify_retained(evidence_root, *, legacy):
    for family in FAMILIES:
        verify_family(evidence_root, family, legacy)


CC = ["cc", "-std=c99", "-O2", "counter-driver.c", "-o", "reference"]


def execute(root, argv):
    with subprocess.Popen(
        argv,
        cwd=root,
        env={**os.environ, "LEAN_NUM_THREADS": "2"},
        start_new_session=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ) as proc:
        try:
            stdout, stderr = proc.communicate(timeout=300)
        except BaseException:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            raise
        return {
            "argv": argv,
            "returncode": proc.returncode,
            "stdout": stdout.decode("utf-8"),
            "stderr": stderr.decode("utf-8"),
        }


def issue(family, lean, evidence):
    folder = evidence / "primitives" / family
    folder.mkdir(parents=True, exist_ok=True)
    require(
        not any((folder / f).exists() for f in ("raw.log", REPORT[family])), "use a fresh output directory"
    )
    base = sources(lean.resolve(strict=True), family)
    require(base == sources(LEAN, family), "issuer and selected primitive sources differ")
    inputs = reference_inputs(evidence, family)
    ref = {"inputs": {k: hashlib.sha256(v).hexdigest() for k, v in inputs.items()}}
    raw = {
        "schema": "blake-functional-stages-v1",
        "family": family,
        "reference": ref,
        "sources": {k: hashlib.sha256(v.encode()).hexdigest() for k, v in base.items()},
        "runs": [],
    }
    with tempfile.TemporaryDirectory(prefix=family + "-controls-") as td:
        root = Path(td)
        for name, data in inputs.items():
            (root / name).write_bytes(data)
        ref["compile"] = execute(root, CC)
        stage_output(ref["compile"], CC, "reference compilation")
        ref["run"] = execute(root, ["./reference"])
        stage_output(ref["run"], ["./reference"], "reference execution")
        current = {}
        for item in [None, *mutations(family)]:
            name = item[0] if item else "baseline"
            files = changed(family, base, item) if item else base
            for path, data in files.items():
                if data != current.get(path):
                    (root / path).parent.mkdir(parents=True, exist_ok=True)
                    (root / path).write_text(data)
            current = files
            run = {"id": name, "sourceSha256": canonical_hash(files)}
            raw["runs"].append(run)
            for kind, argv in commands(family, name):
                run[kind] = execute(root, argv)
                if run[kind]["returncode"] != (1 if kind == "proof" and family == S else 0):
                    (folder / "failed-stages.json").write_bytes(encoded(raw))
                    raise ValueError(f"operational failure: {name} {kind}; see failed-stages.json")
    (folder / "raw.log").write_bytes(encoded(raw))
    result = summarize(family, raw, base, inputs)
    (folder / REPORT[family]).write_bytes(encoded(result))
    proof = next(run["proof"] for run in raw["runs"] if run["id"] == COUPLED[family])
    print(
        f"{family}: baseline and {len(mutations(family))} behavioral differences; "
        f"coupled proof exit {proof['returncode']}"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["issue"])
    parser.add_argument("family", choices=FAMILIES)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--evidence", required=True, type=Path)
    args = parser.parse_args()
    issue(args.family, args.lean, args.evidence)
