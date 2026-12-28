#!/usr/bin/env python3
"""Package 02: select the component closure, verify the detached role, run tamper controls."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tests"))
from script_hash_cases import corpus, digest, read_observations, require, same

BASE = "356ee8c13eb1d979b0001f9af287b6edb4e78ae1"
PIN = "f021f6b15d5730de7215e78652f6000f2efa8d66"
COMPILER = "6be762c4573d467cf3159beda61a8e74cc269a36"
UPSTREAM = ("LICENSE", "lean-toolchain", "EthLib/Base/Word32.lean", "EthLib/Cryptography/Hash/Padding.lean",
            "EthLib/Cryptography/Hash/Ripemd160.lean", "EthLib/Cryptography/Proofs/Hash/Ripemd160.lean")
ROOTS = ("lean/Tests/ScriptHashComponent.lean", "lean/Tests/ScriptHashProofIndex.lean",
         "examples/public/ScriptHashesClient.lean")
COMPILED = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean")
IMPORT = re.compile(r"(?m)^\s*(?:(?:public|meta|private)\s+)?import(?:[ \t]+all)?[ \t]+([\w.]+)")
TRUST = re.compile(r"\bnative_decide\b|\bimplemented_by\b|@\[extern|^\s*axiom\s|\bsorry\b|\badmit\b", re.M)
AXIOM_ROW = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PRODUCER_FILES = ("inputs.json", "lean.json", "lean.stderr", "p2sh-input.json", "p2sh.json", "p2sh.stderr",
                  "openssl.json", "algorithm-controls.json", "algorithm-controls-v2.json", "axioms.txt", "axioms.stderr",
                  "public.txt", "public.stderr", "toolchain.txt")


def load(path):
    def unique(pairs):
        result = dict(pairs)
        require(len(result) == len(pairs), f"duplicate JSON keys in {path.name}")
        return result
    return json.loads(path.read_text(), object_pairs_hook=unique)


def dump(path, document):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(document, sort_keys=True, indent=2) + "\n")


def sha256(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def git_oid(kind, contents):
    return hashlib.sha1(f"{kind} {len(contents)}\0".encode() + contents).hexdigest()


def tree_entries(data):
    result = {}
    while data:
        head, data = data.split(b"\0", 1)
        _, name = head.split(b" ", 1)
        result[name.decode()] = data[:20].hex()
        data = data[20:]
    return result


def git_binding(target, identity, locate, files, get_tree=None):
    commit = (target / "commit").read_bytes()
    require(git_oid("commit", commit) == identity and commit.startswith(b"tree "), "git commit identity")
    first = commit.split(b"\n", 1)[0].split()[1].decode()
    trees = {}
    for path in files:
        oid = first
        for name in Path(path).parts:
            if oid not in trees:
                tree_path = target / "trees" / oid
                if get_tree is not None:
                    tree_path.parent.mkdir(parents=True, exist_ok=True)
                    tree_path.write_bytes(get_tree(oid))
                data = tree_path.read_bytes()
                require(git_oid("tree", data) == oid, "git tree identity")
                trees[oid] = tree_entries(data)
            oid = trees[oid][name]
        require(git_oid("blob", locate(path).read_bytes()) == oid, f"git blob: {path}")
    require({p.name for p in (target / "trees").iterdir()} == set(trees), "git tree reachability")


def upstream(root, shared=None):
    target = root / "upstream"
    directory = target / "original"
    get_tree = None
    if shared is not None:
        copy(shared / "ethlib.commit", target / "commit")
        for path in UPSTREAM:
            copy(shared / f"EthLib-{PIN}" / path, directory / path)
        get_tree = lambda oid: (shared / "ethlib-trees" / oid).read_bytes()
    git_binding(target, PIN, lambda path: directory / path, UPSTREAM, get_tree)


def closure(base):
    seen, modules, dependencies = set(), set(), set()
    todo = list(ROOTS)
    while todo:
        file = todo.pop()
        if file in seen:
            continue
        seen.add(file)
        for name in IMPORT.findall((base / file).read_text()):
            module = name.replace(".", "/")
            if name.startswith("Zcash."):
                modules.add(module)
                todo.append(f"lean/{module}.lean")
            else:
                require(name.split(".", 1)[0] in {"Init", "Lean", "Std"}, f"non-toolchain import {name}")
                dependencies.add(name)
    return sorted(seen), sorted(modules), sorted(dependencies)


def copy(src, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dest)


EXTRA_SOURCE = ("lean/lean-toolchain", "Cargo.lock", "crates/offline-native/src/historical/script_primitives.rs",
                "lean/Zcash/Primitives/ChaCha20Poly1305/EthLib/LICENSE-CC0")
READERS = ("tools/qualify_script_hash_component.py", "tests/script_hash_cases.py", "tests/script_hash_reference.py")


def source_path(root, path):
    return (root if path in READERS else root / "source") / path


def select(repo, shared, root, source_commit):
    sources, modules, core = closure(repo)
    for path in (*sources, *EXTRA_SOURCE):
        copy(repo / path, root / "source" / path)
    for module in modules:
        for suffix in COMPILED:
            file = module + suffix
            copy(repo / "lean/.lake/build/lib/lean" / file, root / "logical" / file)
    for path in READERS:
        copy(repo / path, root / path)
    source_git = root / "source-git"
    source_git.mkdir(parents=True, exist_ok=True)
    (source_git / "commit").write_bytes(subprocess.check_output(["git", "cat-file", "commit", source_commit], cwd=repo))
    tree = lambda oid: subprocess.check_output(["git", "cat-file", "tree", oid], cwd=repo)
    git_binding(source_git, source_commit, lambda p: source_path(root, p), (*sources, *EXTRA_SOURCE, *READERS), tree)
    upstream(root, shared)
    dump(root / "selection.json", {"base": BASE, "sourceCommit": source_commit, "upstream": PIN, "compiler": COMPILER,
                                   "sources": sources, "modules": modules, "coreImports": core,
                                   "artifacts": list(COMPILED), "role": "script-hash-component"})


def inventory(root):
    result = {}
    native_magic = {bytes.fromhex(m) for m in ("feedfacf", "cffaedfe", "feedface", "cefaedfe", "cafebabe", "bebafeca",
                                               "cafebabf", "bfbafeca", "7f454c46")}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), f"symlink {path}")
        if path.is_dir() or path == root / "manifest.json":
            continue
        require(path.is_file(), f"non-file {path}")
        with path.open("rb") as stream:
            prefix = stream.read(4)
        require(prefix not in native_magic and not prefix.startswith(b"MZ"), f"native executable {path}")
        result[path.relative_to(root).as_posix()] = {"size": path.stat().st_size, "sha256": sha256(path)}
    return result


def seal(root):
    dump(root / "manifest.json", inventory(root))


def check_proof_index(root):
    source = (root / "source" / ROOTS[1]).read_text()
    expected = re.findall(r"(?m)^#print axioms (\S+)$", source)
    text = (root / "producer/axioms.txt").read_text()
    rows = AXIOM_ROW.findall(text)
    prefixes = {
        "Ripemd160": "Zcash.Primitives.ScriptHash.", "Sha1": "Zcash.Primitives.ScriptHash.",
        "Sha256": "Zcash.Primitives.",
    }
    qualified = [prefixes.get(name.split(".")[0], "Zcash.Validation.Historical.ScriptHashes.") + name for name in expected]
    require(len(expected) == 32 and [name for name, _ in rows] == qualified, "indexed proof roots")
    require(all(set(raw.replace(",", " ").split()) <= ALLOWED_AXIOMS for _, raw in rows),
            "non-standard axioms at indexed root")
    return len(expected)


def selected_observations(root):
    producer = root / "producer"
    require({p.name for p in producer.iterdir()} == set(PRODUCER_FILES), "original producer file set")
    initial = load(producer / "inputs.json")
    corrected = load(producer / "p2sh-input.json")
    original = load(producer / "lean.json")
    p2sh = load(producer / "p2sh.json")
    baseline = corpus()
    require(len(initial["scripts"]) == len(original["scripts"]) == len(baseline["scripts"]) == 8 and
            len(corrected["scripts"]) == len(p2sh["scripts"]) == 1 and not corrected["primitives"] and
            not p2sh["primitives"], "producer split coverage")
    index = next(i for i, row in enumerate(baseline["scripts"]) if row["id"] == "p2sh-redeem")
    original_input = initial["scripts"][index]
    script = baseline["scripts"][index]
    require(same(corrected["scripts"][0], script) and original_input["id"] == script["id"] and
            original_input["unlock"] == script["unlock"] and original_input["lock"] != script["lock"],
            "P2SH corrected fixture must preserve the unlocking bytes")
    old = original["scripts"][index]
    payload = bytes.fromhex(script["unlock"])[1:]
    correct_digest = digest("hash160", payload, False).hex()
    require(original_input["lock"].startswith("a914") and original_input["lock"].endswith("87") and
            len(original_input["lock"]) == 46 and original_input["lock"][4:-2] != correct_digest,
            "original P2SH fixture is a false lock comparison")
    require(same(old, {"id": script["id"], "status": "falseTop", "controls": {}, "observed": {
        "meaning": True, "replay": "falseTop", "events": [{"algorithm": "hash160", "input": payload.hex(),
        "kind": "hash", "opcode": 169, "ordinal": 0, "output": correct_digest, "pc": 0, "phase": "lock",
        "program": original_input["lock"]}]}}), "original failed P2SH continuation")
    initial["scripts"][index] = corrected["scripts"][0]
    original["scripts"][index] = p2sh["scripts"][0]
    return initial, original


def read_semantics(root):
    selection = load(root / "selection.json")
    sources, modules, core = closure(root / "source")
    require(selection["base"] == BASE and selection["compiler"] == COMPILER and selection["upstream"] == PIN and
            re.fullmatch("[0-9a-f]{40}", selection["sourceCommit"]) is not None and
            selection["role"] == "script-hash-component", "source selection identities")
    require(selection["sources"] == sources and selection["modules"] == modules and selection["coreImports"] == core and
            selection["artifacts"] == list(COMPILED), "selected source or artifact closure")
    require({p.relative_to(root / "logical").as_posix() for p in (root / "logical").rglob("*") if p.is_file()} ==
            {m + suffix for m in modules for suffix in COMPILED}, "public/private logical artifact closure")
    git_binding(root / "source-git", selection["sourceCommit"], lambda p: source_path(root, p),
                (*sources, *EXTRA_SOURCE, *READERS))
    upstream(root)
    for path in sources:
        if any(fragment in path for fragment in ("/ScriptHash", "/Sha256/", "/EthLib/Base.lean")):
            require(TRUST.search((root / "source" / path).read_text()) is None, f"unreviewed trust root in {path}")
    proofs = check_proof_index(root)
    producer = root / "producer"
    require("4.37.1, arm64-apple-darwin" in (producer / "toolchain.txt").read_text() and
            COMPILER in (producer / "toolchain.txt").read_text(), "original toolchain observation")
    require((producer / "public.txt").read_text() == "RIPEMD-160, SHA-1 and HASH160 literal abc vectors: ok\n" and
            (producer / "public.stderr").stat().st_size == (producer / "axioms.stderr").stat().st_size == 0,
            "public or kernel producer result")
    inputs, observation = selected_observations(root)
    counts = read_observations(inputs, observation, load(producer / "openssl.json"), load(producer / "algorithm-controls-v2.json"))
    return {"primitiveCases": counts[0], "vmCases": counts[1], "algorithmMutations": counts[2],
            "vmMutations": 8, "originalFailedP2SH": 1, "indexedProofs": proofs, "sourceModules": len(modules)}


def consume(root):
    require(same(load(root / "manifest.json"), inventory(root)), "bundle membership or digest")
    return read_semantics(root)


def controls(root):
    results = {}
    modifications = (
        ("missing-family", "producer/openssl.json", lambda doc: doc[-1]["outputs"].pop("sha1"), "required algorithm family"),
        ("contradictory-digest", "producer/lean.json", lambda doc: doc["primitives"][0]["outputs"].update(ripemd160="00" * 20),
         "local primitive output"),
        ("foreign-vm-site", "producer/p2sh.json", lambda doc: doc["scripts"][0]["observed"]["events"][1].update(pc=0), "VM site"),
        ("wrong-meaning-type", "producer/lean.json", lambda doc: doc["scripts"][0]["observed"].update(meaning=1), "VM site"),
        ("wrong-continuation", "producer/lean.json", lambda doc: doc["scripts"][1].update(status="falseTop"), "VM site"),
        ("wrong-axiom", "producer/axioms.txt", lambda text: text.replace("propext", "foreignAxiom", 1), "non-standard axioms"),
    )
    import os
    with tempfile.TemporaryDirectory(prefix="script-hashes-controls-", dir=root.resolve().parent) as temp:
        for name, file, mutate, reason in modifications:
            staging = Path(temp) / name
            shutil.copytree(root, staging, copy_function=os.link, ignore=shutil.ignore_patterns("manifest.json"))
            path = staging / file
            if path.suffix == ".json":
                document = load(path)
                path.unlink()
                mutate(document)
                dump(path, document)
            else:
                text = path.read_text()
                path.unlink()
                path.write_text(mutate(text))
            seal(staging)
            try:
                consume(staging)
            except ValueError as error:
                require(reason in str(error), f"wrong control stage {name}: {error}")
                results[name] = {"classification": str(error), "resealed": True}
            else:
                raise ValueError(f"control accepted: {name}")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    for action in ("select", "seal", "read", "controls"):
        command = commands.add_parser(action)
        command.add_argument("root", type=Path)
        if action == "select":
            command.add_argument("--repo", required=True, type=Path)
            command.add_argument("--shared", required=True, type=Path)
            command.add_argument("--source-commit", required=True)
    args = parser.parse_args()
    if args.action == "select":
        select(args.repo, args.shared, args.root, args.source_commit)
    elif args.action == "seal":
        seal(args.root)
    else:
        print(json.dumps(consume(args.root) if args.action == "read" else controls(args.root), sort_keys=True))


if __name__ == "__main__":
    main()
