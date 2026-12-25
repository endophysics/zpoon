"""Validate hash-bound V6 mutation evidence from the ordinary runner.

The runner records process evidence; it is not a cryptographic proof that a
compiler executed the recorded commands.  This verifier binds the selected
compiler, source patches, overlay outputs, commands, and compiler diagnostics
that a trustworthy runner can check after the fact.
"""
from __future__ import annotations

from collections import Counter
import difflib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from typing import Any

from observations import identity
from qualification import QualificationError, require, run_process
from lean_artifacts import module_files, search_path
from lean_header import read_header
from v5_wire_mutations import compilation_order, mutation_closure, seed_overlay


# This consumer-owned registry prevents the campaign producer from selecting
# its own mutation classifications or semantic witnesses.
MUTATIONS = {
    "v6-unchanged-literals": ("unchanged-positive", "accepted", (
        "v6SeparatePools", "v6WordOrder", "v6MandatoryIronwoodCount",
        "v6IronwoodCrossAddress", "v6LateV6Retained", "v6CrossPoolProofBudgetAssociation",
        "v6IronwoodBudgetAssociation", "v6AssembledSaplingBalance",
        "v6AssembledTransparentOrder", "v6AssembledPoolPayloads")),
    "v6-coupled-pool-substitution": ("coupled-source-execution-nonproof-preserving", "semantic-mismatch", (
        "v6SeparatePools",)),
    "v6-coupled-field-order": ("coupled-source-execution-nonproof-preserving", "semantic-mismatch", (
        "v6WordOrder",)),
    "v6-missing-ironwood-count": ("implementation-only", "semantic-mismatch", (
        "v6MandatoryIronwoodCount",)),
    "v6-ironwood-cross-address-erasure": ("implementation-only", "semantic-mismatch", (
        "v6IronwoodCrossAddress",)),
    "v6-omit-late-v6": ("implementation-only", "semantic-mismatch", (
        "v6LateV6Retained",)),
    "v6-coupled-cross-pool-proof-budget-association": ("coupled-source-execution-proof-preserving", "semantic-mismatch", (
        "v6CrossPoolProofBudgetAssociation",)),
    "v6-coupled-ironwood-budget-association": ("coupled-source-execution-proof-preserving", "semantic-mismatch", (
        "v6IronwoodBudgetAssociation",)),
    "v6-assembled-sapling-balance-erasure": ("implementation-only", "semantic-mismatch", (
        "v6AssembledSaplingBalance",)),
    "v6-assembled-transparent-order-reversal": ("implementation-only", "semantic-mismatch", (
        "v6AssembledTransparentOrder",)),
    "v6-assembled-pool-payload-substitution": ("implementation-only", "semantic-mismatch", (
        "v6AssembledPoolPayloads",)),
}
MUTATION_IDS = tuple(MUTATIONS)

# Keep the rebuilt sources and patches independent of the experiment producer.
# A proof root alone would let a producer leave stale intermediate imports.
PROOF_ROOTS = ("Zcash/Validation/Historical/V6ProjectionProofs.lean",)
PRODUCER_PROOF_ROOTS = ("Zcash.Validation.Historical.V6ProjectionProofs",)
REQUIRED_PROOF_ROOTS = {
    "v6-coupled-cross-pool-proof-budget-association": PROOF_ROOTS,
    "v6-coupled-ironwood-budget-association": PROOF_ROOTS,
}
WITNESS_PATH = Path("Tests/WireV6Mutations.lean")


def _lean_modules(directory: str, *names: str) -> frozenset[Path]:
    return frozenset(Path(directory) / f"{name}.lean" for name in names)


V6_CODEC = _lean_modules("Zcash/Transaction/V6", "Spec", "Exec")
V6_COUPLED_PATCH = V6_CODEC | _lean_modules("Zcash/Transaction/V6", "Proofs")
V5_CODEC = _lean_modules("Zcash/Transaction/V5", "Spec", "Exec")
PROJECTION_SPEC = _lean_modules("Zcash/Validation/Historical", "V6ProjectionSpec")
MIXED_PROJECTION = _lean_modules("Zcash/Validation/Historical", "MixedBlockProjectionExec")
COUPLED_REBUILD = (
    V6_COUPLED_PATCH | PROJECTION_SPEC
    | _lean_modules("Zcash/Transaction/V6", "ValueReadbackProofs", "LocalityProofs", "LayoutProofs")
    | _lean_modules("Zcash/Transaction/Supported", "Spec", "Exec", "Proofs")
    | _lean_modules("Zcash/Block/Supported", "Spec", "Exec", "Proofs")
    | _lean_modules("Zcash/Validation/Historical", "V6ProjectionExec", "V6ProjectionProofs")
)
PATCH_AND_REBUILD = {
    "v6-coupled-pool-substitution": (V6_CODEC, V6_CODEC),
    "v6-coupled-field-order": (V5_CODEC, V5_CODEC | V6_CODEC),
    "v6-missing-ironwood-count": (_lean_modules("Zcash/Transaction/V6", "Exec"),) * 2,
    "v6-omit-late-v6": (MIXED_PROJECTION, MIXED_PROJECTION),
    **{identifier: (V6_COUPLED_PATCH, COUPLED_REBUILD) for identifier in REQUIRED_PROOF_ROOTS},
    **{identifier: (PROJECTION_SPEC, PROJECTION_SPEC) for identifier in (
        "v6-ironwood-cross-address-erasure", "v6-assembled-sapling-balance-erasure",
        "v6-assembled-transparent-order-reversal", "v6-assembled-pool-payload-substitution",
    )},
}


class _DuplicateJsonKey(ValueError):
    pass


def _json_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise _DuplicateJsonKey(key)
        result[key] = value
    return result


def _reject_json_constant(value: str) -> None:
    raise ValueError(f"non-finite JSON constant: {value}")


def _failure(label: str, error: Exception) -> QualificationError:
    return QualificationError(f"{label}: {error}")


def select_tools(lean: Path) -> tuple[str, dict]:
    """Select and bind the actual compiler before the mutation producer runs."""
    lake = os.environ.get("ZPOON_LAKE", "lake")
    try:
        prefix = subprocess.check_output([lake, "env", "lean", "--print-prefix"], cwd=lean,
                                         text=True).strip()
        require(prefix and "\n" not in prefix, "V6 mutation Lake returned an invalid Lean prefix")
        compiler = identity(Path(prefix) / "bin/lean", executable=True)
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        raise _failure("V6 mutation compiler selection", error) from error
    return lake, compiler


def _require(condition: bool, message: str) -> None:
    require(condition, message)


def _inventory(rows: list[dict]) -> None:
    _require(type(rows) is list and all(type(row) is dict for row in rows),
             "V6 compiled mutations are not mutation rows")
    identifiers = [row.get("id") for row in rows]
    _require(all(type(identifier) is str for identifier in identifiers),
             "V6 compiled mutations have malformed IDs")
    seen = Counter(identifiers)
    expected = set(MUTATION_IDS)
    missing = expected - seen.keys()
    extra = seen.keys() - expected
    duplicates = {identifier for identifier, count in seen.items() if count > 1}
    _require(not (missing or extra or duplicates), "V6 compiled mutations inventory differs: "
             f"missing={sorted(missing)}, duplicate={sorted(duplicates)}, unexpected={sorted(extra)}")
    _require(tuple(identifiers) == MUTATION_IDS, "V6 compiled mutations order differs")


def _bound_identity(path: Path, recorded: object, label: str) -> None:
    _require(type(recorded) is dict and type(recorded.get("bytes")) is int, f"{label}: missing file identity")
    try:
        _require(not path.is_symlink(), f"{label}: symlinked evidence file")
        current = identity(path)
    except (OSError, ValueError) as error:
        raise _failure(label, error) from error
    _require(current["path"] == str(path) and current == recorded, f"{label}: hash-bound file identity differs")


def _bound_file(path: Path, recorded: object, artifacts: list[dict], label: str) -> None:
    _bound_identity(path, recorded, label)
    _require(recorded in artifacts, f"{label}: evidence file is absent from artifacts")


def _bound_context_compiler(compiler: object) -> dict:
    _require(type(compiler) is dict and type(compiler.get("path")) is str,
             "V6 mutation compiler context is malformed")
    try:
        current = identity(Path(compiler["path"]), executable=True)
    except (OSError, ValueError) as error:
        raise _failure("V6 mutation compiler context", error) from error
    _require(current == compiler, "V6 mutation compiler context changed")
    return compiler


def _strict_step(step: object, *, label: str, command: list[str], exit_code: int,
                 timeout: int, case: Path, artifacts: list[dict], row_label: str) -> None:
    _require(type(step) is dict, f"{row_label}: malformed {label} command")
    expected_keys = {"label", "command", "exitCode", "timedOut", "timeoutSeconds", "stdout", "stderr"}
    _require(set(step) == expected_keys, f"{row_label}: {label} command fields differ")
    _require(type(step["exitCode"]) is int and type(step["timedOut"]) is bool
             and type(step["timeoutSeconds"]) in (int, float), f"{row_label}: {label} command status differs")
    _require(step["label"] == label and step["command"] == command and step["exitCode"] == exit_code
             and step["timedOut"] is False and step["timeoutSeconds"] == timeout,
             f"{row_label}: {label} command differs")
    for stream in ("stdout", "stderr"):
        _bound_file(case / f"{label}.{stream}.log", step[stream], artifacts,
                    f"{row_label}: {label}.{stream}")


def _lean_stdout(stdout: Path, stderr: Path, label: str, phase: str) -> bytes:
    try:
        raw = stdout.read_bytes()
        _require(stderr.stat().st_size == 0, f"{label}: unexpected {phase} stderr")
    except OSError as error:
        raise _failure(label, error) from error
    return raw


def _json_errors(raw: bytes, label: str, *, allow_warnings: bool = False) -> list[str]:
    if not raw:
        return []
    severities = {"error", "information", "warning"} if allow_warnings else {"error", "information"}
    errors: list[str] = []
    lines = raw.splitlines()
    _require(lines and all(line for line in lines), f"{label}: blank diagnostic JSON line")
    for number, raw_line in enumerate(lines, start=1):
        try:
            line = raw_line.decode("utf-8")
            event = json.loads(line, object_pairs_hook=_json_object, parse_constant=_reject_json_constant)
        except (UnicodeDecodeError, json.JSONDecodeError, _DuplicateJsonKey, ValueError) as error:
            raise _failure(f"{label}: malformed diagnostic JSON line {number}", error) from error
        _require(type(event) is dict and type(event.get("severity")) is str and type(event.get("data")) is str,
                 f"{label}: malformed diagnostic event {number}")
        severity = event["severity"]
        _require(severity in severities,
                 f"{label}: unsupported diagnostic severity {severity!r}")
        if severity == "error":
            errors.append(event["data"])
    _require(raw.endswith(b"\n"), f"{label}: unterminated diagnostic JSON line")
    return errors


def _strict_json_diagnostics(stdout: Path, stderr: Path, label: str, *, baseline: bool) -> list[str]:
    raw = _lean_stdout(stdout, stderr, label, "witness")
    if baseline:
        _require(raw == b"", f"{label}: accepted baseline witness emitted diagnostics")
    else:
        _require(raw, f"{label}: empty semantic witness stdout")
    return _json_errors(raw, label)


def _successful_lean_build(case: Path, name: str, label: str) -> None:
    raw = _lean_stdout(case / f"{name}.stdout.log", case / f"{name}.stderr.log", label, "build")
    errors = _json_errors(raw, label, allow_warnings=True)
    _require(not errors, f"{label}: compiler error in a claimed successful build: {errors}")


_LAKE_COMPLETION = re.compile(r"Build completed successfully \([0-9]+ jobs?\)\.")
_LAKE_FAILURE = re.compile(r"^(?:✖ \[|(?:error|fatal|panic):|PANIC(?:[ :]|$)|Some required targets logged failures:$)")
_SGR = re.compile(r"\x1b\[[0-9;]*m")


def _successful_lake_build(case: Path, label: str) -> None:
    # Lake's pinned summary is plaintext, unlike direct Lean diagnostics.
    # Do not strip indentation or search inside warnings/quoted source text.
    try:
        stdout, stderr = (
            _SGR.sub("", (case / f"unchanged-literals.{stream}.log").read_text(encoding="utf-8")).splitlines()
            for stream in ("stdout", "stderr")
        )
    except (OSError, UnicodeError) as error:
        raise _failure(label, error) from error
    _require(not any(_LAKE_FAILURE.match(line) for lines in (stdout, stderr) for line in lines),
             f"{label}: baseline Lake build reports failure")
    last = next((line for line in reversed(stdout) if line.strip()), "")
    _require(_LAKE_COMPLETION.fullmatch(last.rstrip()) is not None, f"{label}: missing Lake build completion")


def _load_overlay(root: Path, case: Path, output: Path, compiler: dict, modules: list[Path], artifacts: list[dict]) -> dict:
    identifier = case.name
    label = f"{identifier}: compiled overlay"
    imports = [module.with_suffix("").as_posix().replace("/", ".") for module in modules]
    stdin = output / f"{identifier}.lean"
    stdin.write_text("".join(f"import {name}\n" for name in imports), encoding="utf-8")
    overlay = search_path(root / "lean", case / "oleans")
    launches: list[dict] = []
    # Pinned Lean searches LEAN_PATH before its standard library and commits
    # to the first root for each package. Each named output is bound in this
    # overlay; neither a corrupt file nor a missing one can select a Lake copy.
    _, stdout, code = run_process(case, output, identifier, [compiler["path"], "--json", "--stdin"],
                                  launches, check=False, timeout=35, stdin=stdin,
                                  env=os.environ | {"LEAN_PATH": overlay})
    _require(code == 0, f"{label}: compiled overlay import failed ({code}); see {stdout}")
    _successful_lean_build(output, identifier, label)
    launch = launches[0]
    artifacts.extend(launch[key] for key in ("stdin", "stdout", "stderr"))
    return {"id": f"{identifier}-compiled-overlay", "mutation": identifier, "executions": 1,
            "compiler": compiler, "cwd": str(case), "leanPath": overlay, "imports": imports, "launch": launch}


def _recompile_overlay(root: Path, case: Path, output: Path, compiler: dict,
                       modules: list[Path], artifacts: list[dict]) -> None:
    """Bind every output part to a fresh compilation of the prescribed source graph."""
    with tempfile.TemporaryDirectory(prefix="v6-recompile-") as directory:
        overlay = Path(directory).resolve() / "oleans"
        overlay.mkdir()
        seed_overlay(root / "lean/.lake/build/lib/lean", overlay,
                     {path.with_suffix(".olean") for path in modules})
        for relative in modules:
            dest = (overlay / relative).with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            label = f"{case.name}-recompile-" + relative.with_suffix("").as_posix().replace("/", "-")
            launches: list[dict] = []
            run_process(root / "lean", output, label,
                        [compiler["path"], "--json", "--root=" + str(case / "source"),
                         "-o", str(dest), str(case / "source" / relative)],
                        launches, timeout=35, env=os.environ | {"LEAN_PATH": search_path(root / "lean", overlay)})
            artifacts.extend(launches[0][stream] for stream in ("stdout", "stderr"))
            _successful_lean_build(output, label, f"{case.name}: {label}")
            actual = (case / "oleans" / relative).with_suffix(".olean")
            expected_files = module_files(dest) if read_header((case / "source" / relative).read_text()).is_module \
                else {".olean": dest}
            actual_files = module_files(actual)
            for suffix, expected in expected_files.items():
                _require(identity(expected)["sha256"] == identity(actual_files[suffix])["sha256"],
                         f"{case.name}: compiled artifact provenance differs for {relative.as_posix()} {suffix}")


def _diagnostic(witness: str) -> str:
    return f"Expression\n  {witness}\ndid not evaluate to `true`"


def _producer_plan() -> tuple[Path, tuple[str, ...], dict[str, tuple[str, dict[Path, Any], set[Path], tuple[str, ...]]]]:
    # Import only here: the production transforms remain the sole definition of
    # every actual patch, while this file owns the qualification inventory.
    from v6_wire_mutations import BASELINE_TARGETS, REQUIRED_PROOF_ROOTS as producer_proof_roots, WITNESS, experiments

    plan = tuple(experiments())
    _require(tuple(identifier for identifier, *_ in plan) == MUTATION_IDS[1:],
             "V6 mutation producer experiment inventory differs")
    by_id: dict[str, tuple[str, dict[Path, Any], set[Path], tuple[str, ...]]] = {}
    for identifier, category, transforms, rebuild, witnesses in plan:
        expected_category, outcome, expected_witnesses = MUTATIONS.get(identifier, (None, None, None))
        _require(category == expected_category and outcome == "semantic-mismatch" and witnesses == expected_witnesses,
                 f"{identifier}: production experiment classification differs")
        patch_modules, build_modules = PATCH_AND_REBUILD[identifier]
        _require(type(transforms) is dict and set(transforms) == patch_modules,
                 f"{identifier}: production mutation patch plan differs")
        _require(rebuild == build_modules, f"{identifier}: production rebuild closure differs")
        by_id[identifier] = (category, transforms, rebuild, witnesses)
    _require(WITNESS == WITNESS_PATH and BASELINE_TARGETS == (*PRODUCER_PROOF_ROOTS, "Tests.WireV6Mutations")
             and producer_proof_roots == PRODUCER_PROOF_ROOTS,
             "V6 mutation producer baseline or proof roots differ")
    return WITNESS, BASELINE_TARGETS, by_id


def _expected_sources(lean: Path, transforms: dict[Path, Any], order: list[Path]) -> tuple[dict[Path, str], str]:
    sources: dict[Path, str] = {}
    patch: list[str] = []
    for relative in order:
        try:
            original = (lean / relative).read_text(encoding="utf-8")
        except OSError as error:
            raise _failure(f"V6 mutation source {relative.as_posix()}", error) from error
        candidate = transforms[relative](original) if relative in transforms else original
        _require(type(candidate) is str, f"{relative.as_posix()}: mutation transform did not produce source text")
        sources[relative] = candidate
        if relative in transforms:
            _require(candidate != original, f"{relative.as_posix()}: production mutation did not change source")
            patch.extend(difflib.unified_diff(original.splitlines(keepends=True), candidate.splitlines(keepends=True),
                                              f"a/lean/{relative}", f"b/lean/{relative}"))
    return sources, "".join(patch)


def _string_list(value: object, label: str) -> list[str]:
    _require(type(value) is list and all(type(item) is str for item in value), f"{label}: malformed string list")
    return value


def _validate_baseline(row: dict, *, root: Path, output: Path, lake: str, compiler: dict,
                       witness: Path, targets: tuple[str, ...], artifacts: list[dict]) -> None:
    identifier = MUTATION_IDS[0]
    category, outcome, checks = MUTATIONS[identifier]
    _require(row.get("class") == category and row.get("outcome") == outcome
             and type(row.get("executions")) is int and row["executions"] == 1
             and row.get("compiler") == compiler, f"{identifier}: wrong baseline context")
    _require(_string_list(row.get("independentWitnesses"), f"{identifier}.independent witnesses") == list(checks),
             f"{identifier}: independent witnesses differ")
    _bound_identity(root / "lean" / witness, row.get("witness"), f"{identifier}: witness")
    _require(type(row.get("compiledModules")) is int and row["compiledModules"] == len(targets),
             f"{identifier}: baseline target count differs")
    commands = row.get("commands")
    _require(type(commands) is list and len(commands) == 2, f"{identifier}: baseline command count differs")
    case = output / "baseline"
    _strict_step(commands[0], label="unchanged-literals", command=[lake, "build", *targets], exit_code=0,
                 timeout=120, case=case, artifacts=artifacts, row_label=identifier)
    _successful_lake_build(case, identifier)
    _strict_step(commands[1], label="unchanged-literal-evaluation",
                 command=[compiler["path"], "--json", str(witness)], exit_code=0, timeout=30,
                 case=case, artifacts=artifacts, row_label=identifier)
    derived = _strict_json_diagnostics(case / "unchanged-literal-evaluation.stdout.log",
                                       case / "unchanged-literal-evaluation.stderr.log", identifier, baseline=True)
    claimed = _string_list(row.get("diagnostics"), f"{identifier}.diagnostics")
    _require(not derived and claimed == [], f"{identifier}: baseline diagnostics differ")


def _validate_mutant(row: dict, *, root: Path, output: Path, compiler: dict, witness: Path,
                     plan: tuple[str, dict[Path, Any], set[Path], tuple[str, ...]], artifacts: list[dict]) -> list[Path]:
    identifier = row["id"]
    category, transforms, rebuild, witnesses = plan
    expected_category, outcome, expected_witnesses = MUTATIONS[identifier]
    _require(row.get("class") == category == expected_category and row.get("outcome") == outcome
             and type(row.get("executions")) is int and row["executions"] == 1 and row.get("compiler") == compiler,
             f"{identifier}: wrong mutation classification or compiler")
    _require(_string_list(row.get("independentWitnesses"), f"{identifier}.independent witnesses")
             == list(witnesses) == list(expected_witnesses), f"{identifier}: independent witnesses differ")
    _bound_identity(root / "lean" / witness, row.get("witness"), f"{identifier}: witness")
    rebuild = mutation_closure(root / "lean", rebuild, rebuild | {witness}) - {witness}
    ordered = compilation_order(root / "lean", rebuild)
    recorded_rebuild = _string_list(row.get("rebuildModules"), f"{identifier}.rebuild modules")
    roots = set(REQUIRED_PROOF_ROOTS.get(identifier, ()))
    _require(roots <= set(recorded_rebuild), f"{identifier}: required proof-root build omitted")
    sorted_rebuild = [relative.as_posix() for relative in sorted(rebuild)]
    _require(recorded_rebuild == sorted_rebuild, f"{identifier}: rebuilt module inventory differs")
    _require(type(row.get("compiledModules")) is int and row["compiledModules"] == len(ordered),
             f"{identifier}: compiled module count differs")
    case = output / identifier
    expected_sources, expected_patch = _expected_sources(root / "lean", transforms, ordered)
    patch = case / "mutation.diff"
    _bound_file(patch, row.get("patch"), artifacts, f"{identifier}: patch")
    try:
        patch_text = patch.read_text(encoding="utf-8")
    except OSError as error:
        raise _failure(f"{identifier}: patch", error) from error
    _require(patch_text == expected_patch and patch_text, f"{identifier}: production mutation patch differs")

    modules = row.get("modules")
    _require(type(modules) is list and len(modules) == len(ordered), f"{identifier}: module evidence count differs")
    for relative, module in zip(ordered, modules, strict=True):
        _require(type(module) is dict and set(module) == {"module", "source", "olean", "companions"}
                 and module["module"] == relative.as_posix(), f"{identifier}: module evidence order differs")
        source = case / "source" / relative
        olean = (case / "oleans" / relative).with_suffix(".olean")
        _bound_file(source, module["source"], artifacts, f"{identifier}: {relative.as_posix()} source")
        _require(not olean.is_symlink(), f"{identifier}: symlinked overlay for {relative.as_posix()}")
        _bound_file(olean, module["olean"], artifacts, f"{identifier}: {relative.as_posix()} overlay")
        _require(module["olean"]["bytes"] > 0, f"{identifier}: empty compiled overlay for {relative.as_posix()}")
        companions = module["companions"]
        expected_companions = {suffix: path for suffix, path in module_files(olean).items() if suffix != ".olean"}
        if not read_header(expected_sources[relative]).is_module:
            expected_companions = {}
        _require(type(companions) is dict and companions.keys() == expected_companions.keys(),
                 f"{identifier}: companion inventory differs for {relative.as_posix()}")
        for suffix, path in expected_companions.items():
            _require(not path.is_symlink(), f"{identifier}: symlinked companion for {relative.as_posix()}")
            _bound_file(path, companions[suffix], artifacts, f"{identifier}: {relative.as_posix()} {suffix}")
            _require(companions[suffix]["bytes"] > 0, f"{identifier}: empty companion for {relative.as_posix()}")
        try:
            actual_source = source.read_text(encoding="utf-8")
        except OSError as error:
            raise _failure(f"{identifier}: {relative.as_posix()} source", error) from error
        _require(actual_source == expected_sources[relative],
                 f"{identifier}: prescribed source mutation differs for {relative.as_posix()}")

    commands = row.get("commands")
    _require(type(commands) is list and len(commands) == len(ordered) + 1,
             f"{identifier}: build and witness command count differs")
    for relative, step in zip(ordered, commands[:-1], strict=True):
        label = "build-" + relative.with_suffix("").as_posix().replace("/", "-")
        source = case / "source" / relative
        olean = (case / "oleans" / relative).with_suffix(".olean")
        _strict_step(step, label=label,
                     command=[compiler["path"], "--json", "--root=" + str(case / "source"),
                              "-o", str(olean), str(source)],
                     exit_code=0, timeout=35, case=case, artifacts=artifacts, row_label=identifier)
        _successful_lean_build(case, label, f"{identifier}: {label}")
    _strict_step(commands[-1], label="literal-witness",
                 command=[compiler["path"], "--json", str(witness)], exit_code=1, timeout=20,
                 case=case, artifacts=artifacts, row_label=identifier)
    derived = _strict_json_diagnostics(case / "literal-witness.stdout.log", case / "literal-witness.stderr.log",
                                       identifier, baseline=False)
    intended = [_diagnostic(name) for name in expected_witnesses]
    claimed = _string_list(row.get("diagnostics"), f"{identifier}.diagnostics")
    _require(Counter(derived) == Counter(intended), f"{identifier}: witness diagnostic multiset differs")
    _require(Counter(claimed) == Counter(derived), f"{identifier}: claimed witness diagnostics differ")
    return ordered


def consume_mutations(root: Path, output: Path, rows: list[dict], artifacts: list[dict], *, lake: str,
                      compiler: dict) -> list[dict]:
    """Consume the campaign and independently import the bound compiled overlays."""
    _require(type(lake) is str and lake, "V6 mutation Lake context is malformed")
    _require(type(artifacts) is list and all(type(item) is dict for item in artifacts),
             "V6 mutation artifacts are malformed")
    root = root.resolve()
    output = output.resolve()
    compiler = _bound_context_compiler(compiler)
    _inventory(rows)
    witness, targets, plans = _producer_plan()
    _validate_baseline(rows[0], root=root, output=output, lake=lake, compiler=compiler, witness=witness,
                       targets=targets, artifacts=artifacts)
    overlays = [(output / row["id"], _validate_mutant(
        row, root=root, output=output, compiler=compiler, witness=witness,
        plan=plans[row["id"]], artifacts=artifacts)) for row in rows[1:]]
    validation = Path(tempfile.mkdtemp(prefix="overlay-imports.", dir=output))
    results = []
    for case, modules in overlays:
        results.append(_load_overlay(root, case, validation, compiler, modules, artifacts))
        _recompile_overlay(root, case, validation, compiler, modules, artifacts)
    return results
