"""Frozen independent observations for isolated executable and proof mutations."""
from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path

from historical_mutation import Edit, isolated_lean
from historical_note_tree_reference import EMPTY_ROOT, observe_native, raw_node, small_cases
from lean_artifacts import module_files, search_path
from lean_header import read_header
from observations import identity
from qualification import require, run_process
from v5_wire_mutations import compilation_order, mutation_closure, seed_overlay

EXEC = "Zcash/Pools/Orchard/NoteTree/Exec.lean"
MUTATIONS = (
    ("carry-child-order", Edit(EXEC, "def Tip.push (", "⟨h, by omega⟩ earlier carry",
                               "⟨h, by omega⟩ carry earlier"), ((0, 2), (2,))),
    ("strict-capacity", Edit(EXEC, "def appendMany (", "if count + leaves.length ≤ capacity d then",
                             "if count + leaves.length < capacity d then"), ((0, 2, 0, 2),)),
)
PROOF_CONSUMER = "Tests/NoteTreeDependencies.lean"
OPAQUE_MEANING = Edit(
    "Zcash/Chain/Historical/NoteTreeProofs.lean", "theorem finish_preserves_noteTree ",
    "scope.prepared.before).current) :\n    SourceTreeExtension",
    "scope.prepared.before).current)\n"
    "    (_opaque : ∃ (primitives : HistoricalPrimitives) (context : NativeBlockContext),\n"
    "      CheckedHistory.ExactRemainingNativeMeanings primitives context scope.prepared scope.prepared.jobs receipts) :\n"
    "    SourceTreeExtension",
)
COUPLED_EMPTY = Edit(
    "Zcash/Pools/Orchard/NoteTree/Spec.lean", "def uncommitted : Node",
    "⟨2, by decide⟩", "⟨0, by decide⟩",
)
DROPPED_OUTPUTS = Edit(
    "Zcash/Validation/Historical/NoteTreeOccurrences.lean", "def fromBlockView ",
    "fromViews pool 0 parentCount view.transactions",
    "(fromViews pool 0 parentCount view.transactions).filter (fun entry => entry.flags.toNat &&& 2 != 0)",
)


def prepare_overlay(root, sandbox, *paths):
    baseline_cache = root / "lean/.lake/build/lib/lean"
    overlay = sandbox / ".lake/build/lib/lean"
    overlay.mkdir(parents=True)
    seed_overlay(baseline_cache, overlay, {Path(path).with_suffix(".olean") for path in paths})
    return overlay, {**os.environ, "LEAN_PATH": search_path(root / "lean", overlay)}


def compile_module(sandbox, overlay, out, path, lean, launches, env, *, check=True):
    compiled = overlay / Path(path).with_suffix(".olean")
    compiled.parent.mkdir(parents=True, exist_ok=True)
    # A rejected recovery proof elaborates the full private closure and renders
    # large unsolved goals. A timeout is never a successful proof rejection.
    report, _, status = run_process(sandbox, out, "compile-" + Path(path).with_suffix("").as_posix().replace("/", "-"),
                                    [str(lean), f"--root={sandbox}", "-o", str(compiled), str(sandbox / path)],
                                    launches, timeout=10 if check else 60, env=env, check=check)
    return compiled, report, status


def retain_overlay(sandbox, overlay, out, paths):
    retained = out / "compiled"
    for relative in paths:
        olean = (overlay / relative).with_suffix(".olean")
        files = module_files(olean) if read_header((sandbox / relative).read_text()).is_module else {".olean": olean}
        for path in files.values():
            require(not path.is_symlink() and path.is_file(), f"missing or symlinked compiled artifact: {path}")
            target = retained / path.relative_to(overlay)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)


def build_overlay(root, sandbox, out, edit, lean, launches, *rebuild, consumer=None):
    selected = {Path(edit.path), *(Path(path) for path in rebuild)}
    roots = selected | ({Path(consumer)} if consumer else set())
    affected = mutation_closure(sandbox, selected, roots)
    if consumer:
        affected.discard(Path(consumer))
    overlay, env = prepare_overlay(root, sandbox, *affected, *([consumer] if consumer else []))
    for path in compilation_order(sandbox, affected):
        compile_module(sandbox, overlay, out, path, lean, launches, env)
    retain_overlay(sandbox, overlay, out, affected)
    compiled = (overlay / edit.path).with_suffix(".olean")
    retained = out / compiled.name
    shutil.copyfile(compiled, retained)
    if read_header((sandbox / edit.path).read_text()).is_module:
        for suffix, path in module_files(compiled).items():
            if suffix != ".olean":
                shutil.copyfile(path, out / path.name)
    return env, identity(retained)


def store(out, binding, files, launches, outcome):
    record = out / "mutation.json"
    binding.update(executions=1, outcome=outcome, launches=launches)
    compiled = Path(binding["mutantModule"]["path"])
    companions = [identity(path) for suffix, path in module_files(compiled).items()
                  if suffix != ".olean" and path.is_file()]
    binding["mutantCompanions"] = companions
    binding["compiledArtifacts"] = [identity(path) for path in sorted((out / "compiled").rglob("*"))
                                    if path.is_file()]
    record.write_text(json.dumps(binding, indent=2) + "\n", encoding="utf-8")
    return [identity(record), *files, binding["patch"], binding["mutantModule"], *companions,
            *binding["compiledArtifacts"],
            *(entry[key] for entry in launches for key in ("stdout", "stderr"))]


def check_opaque_meaning(root, out, lean, compiler):
    out.mkdir()
    launches = []
    package = root / "lean"
    baseline = {**os.environ, "LEAN_PATH": search_path(package, package / ".lake/build/lib/lean")}
    source = package / PROOF_CONSUMER
    run_process(package, out, "original-consumer", [str(lean), str(source)], launches, timeout=10, env=baseline)
    binding = {"id": out.name, "compiler": compiler, "consumer": identity(source)}
    with isolated_lean(root, out, (OPAQUE_MEANING,), binding) as sandbox:
        env, binding["mutantModule"] = build_overlay(root, sandbox, out, OPAQUE_MEANING, lean, launches,
                                                     consumer=PROOF_CONSUMER)
        report, _, status = run_process(sandbox, out, "mutant-consumer", [str(lean), str(sandbox / PROOF_CONSUMER)],
                                       launches, timeout=10, env=env, check=False)
        require(status == 1 and
                "regained opaque meaning Zcash.Primitives.Historical.HistoricalPrimitives.orchardAppend" in report,
                "reintroduced whole-append truth was not detected at the proof consumer")
    return binding, store(out, binding, [], launches, "integrity detection")


def check_coupled_empty(root, out, worker, executable, lean, compiler):
    out.mkdir()
    request = {"pool": "orchard", "parentCount": 0, "parentFrontier": "00", "parentRoot": EMPTY_ROOT,
               "leaves": [raw_node(5).hex()]}
    wanted = observe_native(executable, {"leaves": request["leaves"]})
    query = out / "requests.jsonl"
    query.write_text(json.dumps(request) + "\n", encoding="utf-8")
    expected = out / "expected.json"
    expected.write_text(json.dumps(wanted) + "\n", encoding="utf-8")
    launches = []
    baseline, _, _ = run_process(root, out, "original", [str(worker), str(executable)], launches,
                                 timeout=5, stdin=query)
    require(json.loads(baseline)["result"] == wanted, "coupled-empty unchanged native control failed")
    binding = {"id": out.name, "compiler": compiler, "input": identity(query), "expected": identity(expected)}
    with isolated_lean(root, out, (COUPLED_EMPTY,), binding) as sandbox:
        env, binding["mutantModule"] = build_overlay(root, sandbox, out, COUPLED_EMPTY, lean, launches,
                                                    "Zcash/Validation/Historical/NoteTreeValidation.lean",
                                                    consumer="Tests/NoteTreeComponent.lean")
        report, _, _ = run_process(sandbox, out, "execute-mutant",
                                    [str(lean), "--run", str(sandbox / "Tests/NoteTreeComponent.lean"), str(executable)],
                                    launches, timeout=10, env=env, stdin=query)
        actual = json.loads(report)
        trace = actual["trace"]
        require("result" not in actual and "parentRoot" in actual.get("error", "") and len(trace) == 32 and
                trace[0]["request"]["left"] == raw_node(0).hex() and trace[0]["request"]["right"] == raw_node(0).hex() and
                trace[-1]["replies"][0]["result"] != bytes.fromhex(EMPTY_ROOT)[::-1].hex(),
                "coupled-empty mutant did not reach independent selected-root disagreement")
    return binding, store(out, binding, [identity(query), identity(expected)], launches, "behavioral distinction")


def check_dropped_outputs(root, out, lean, compiler):
    out.mkdir()
    launches = []
    witness = out.parent / "original-occurrences.expected.jsonl"
    rows = [json.loads(row) for row in witness.read_text().splitlines()]
    require(any(entry["flags"] & 2 == 0 for row in rows for entry in row["result"]["ironwood"]),
            "dropped outputs has no unchanged late Ironwood witness")
    binding = {"id": out.name, "compiler": compiler, "witness": identity(witness)}
    with isolated_lean(root, out, (DROPPED_OUTPUTS,), binding) as sandbox:
        consumer = "Zcash/Validation/Historical/NoteTreeReadbackProofs.lean"
        affected = mutation_closure(sandbox, {Path(DROPPED_OUTPUTS.path)}, {Path(consumer)})
        overlay, env = prepare_overlay(root, sandbox, *affected)
        compiled_paths = affected - {Path(consumer)}
        for path in compilation_order(sandbox, compiled_paths):
            compile_module(sandbox, overlay, out, path, lean, launches, env)
        retain_overlay(sandbox, overlay, out, compiled_paths)
        compiled = (overlay / DROPPED_OUTPUTS.path).with_suffix(".olean")
        retained = out / compiled.name
        shutil.copyfile(compiled, retained)
        if read_header((sandbox / DROPPED_OUTPUTS.path).read_text()).is_module:
            for suffix, path in module_files(compiled).items():
                if suffix != ".olean":
                    shutil.copyfile(path, out / path.name)
        binding["mutantModule"] = identity(retained)
        _, report, status = compile_module(sandbox, overlay, out, consumer, lean, launches, env, check=False)
        require(status == 1 and "fromViews_order" in report and "Type mismatch" in report and
                "fromOriginal pool parentCount projection = orderedSource" in report,
                "output elision did not invalidate the ordered-source proof")
    return binding, store(out, binding, [], launches, "expected semantic proof failure")


def run(root, output, worker, executable, expectation, *, lake=None):
    lake = lake or os.environ.get("ZPOON_LAKE", "lake")
    llvm = subprocess.run([lake, "env", "lean", "--print-prefix"], cwd=root / "lean",
                          text=True, capture_output=True, timeout=5, check=True)
    lean = Path(llvm.stdout.strip()) / "bin/lean"
    compiler = identity(lean, executable=True)
    artifact_set, results = [], []
    for name, edit, batches in MUTATIONS:
        out = output / name
        out.mkdir()
        original = next(row for row in small_cases() if row.depth == 2 and row.batches == batches)
        wanted = expectation(original)
        query = out / "requests.jsonl"
        query.write_text(json.dumps({"depth": original.depth, "batches": batches}) + "\n", encoding="utf-8")
        expected = out / "expected.json"
        expected.write_text(json.dumps(wanted) + "\n", encoding="utf-8")
        launches = []
        baseline, _, _ = run_process(root, out, "original", [str(worker)], launches, timeout=5, stdin=query)
        require(json.loads(baseline) == wanted, f"{name}: unchanged independent positive did not pass")
        binding = {"id": name, "compiler": compiler, "input": identity(query), "expected": identity(expected)}
        with isolated_lean(root, out, (edit,), binding) as sandbox:
            env, binding["mutantModule"] = build_overlay(root, sandbox, out, edit, lean, launches,
                                                         consumer="Tests/NoteTreeComponent.lean")
            transcript, _, _ = run_process(sandbox, out, "execute-mutant",
                                            [str(lean), "--run", str(sandbox / "Tests/NoteTreeComponent.lean")],
                                            launches, timeout=10, env=env, stdin=query)
            actual = json.loads(transcript)
            if name == "carry-child-order":
                require(set(actual) == {"result", "trace"} and actual["trace"] == [] and
                        actual["result"][0] == wanted["result"][0] and
                        actual["result"][1]["count"] == wanted["result"][1]["count"] and
                        actual["result"][1]["siblings"] != wanted["result"][1]["siblings"],
                        "child-order mutant did not change the stored complete subtree at the intended carry")
            else:
                require(actual == {"error": "model capacity", "trace": []},
                        "strict-capacity mutant did not reach the exact-boundary check")
        artifact_set.extend(store(out, binding, [identity(query), identity(expected)], launches, "behavioral distinction"))
        results.append(binding)
    record, proof_files = check_opaque_meaning(root, output / "opaque-append-truth", lean, compiler)
    results.append(record)
    artifact_set.extend(proof_files)
    record, coupled_files = check_coupled_empty(root, output / "coupled-uncommitted", worker, executable, lean, compiler)
    results.append(record)
    artifact_set.extend(coupled_files)
    record, output_files = check_dropped_outputs(root, output / "dropped-disabled-outputs", lean, compiler)
    results.append(record)
    artifact_set.extend(output_files)
    require(compiler == identity(lean, executable=True), "note-tree mutation compiler identity changed")
    return results, artifact_set
