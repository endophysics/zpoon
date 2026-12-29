"""Bounded pinned Lean diagnostics and readback of ordinary Lake build logs."""

import argparse
from collections import Counter
from functools import cache
from hashlib import file_digest
import json
from pathlib import Path
import re
import sys


DEFAULT_FILES = ("Zcash/Upgrades/Historical.lean", "Zcash/Validation/Historical/ActionAuthorizationSpec.lean")
WARNING = "linter.unusedSimpArgs"
PUBLIC_BINDERS = {
    "Zcash/Chain/Historical/AcceptanceProofs.lean": {
        ("Zcash.Chain.Historical.acceptedStep_nsm_recurrence", "preparation"): "retains source association",
    },
    "Zcash/Transaction/SignatureDigest/V5/Proofs.lean": {
        ("Zcash.Transaction.SignatureDigest.V5.SelectedInputRawAgreement", "context"): "preserves the public named argument",
    },
    "Zcash/Transaction/SignatureDigest/V6/NoninterferenceProofs.lean": {
        ("Zcash.Transaction.SignatureDigest.V6.shielded_special_transparent", "valid"): "retains the checked shielded scope",
        ("Zcash.Transaction.SignatureDigest.V6.shielded_special_transparent", "target"): "retains the checked shielded scope",
    },
}
PRIVATE_IMPORTS = {"Mathlib.Tactic.SwapVar", "ProofWidgets.Data.Html.Jsx"}
PRIVATE_AUDITS = {
    "Tests/ConcreteBlakeRuntime.lean", "Tests/Lifecycle.lean", "Tests/SaplingRecovery.lean",
    "Tests/ScriptLocalDependencies.lean", "Tests/SeedDependencies.lean", "Tests/SelectionDependencies.lean",
    "Tests/ConcreteShaDependencies.lean", "Tests/NU8BatchDependencies.lean",
    "Tests/NU8EconomicsDependencies.lean", "Tests/ShieldedLifecycleDependencies.lean",
    "Tests/NU8LocalRecoveryDependencies.lean", "Tests/NU8ScriptDependencies.lean", "Tests/V7DigestDependencies.lean",
    "Tests/TypedCoinDependencies.lean", "Tests/V7BlockDependencies.lean",
    "Tests/V7LegacyDependencies.lean", "Tests/V7StateDependencies.lean",
}
CONTROL = """import Lean

theorem warningControl (n : Nat) : n = n := by
  simp [Nat.zero_add]

theorem suggestionControl (n : Nat) : 0 + n = n := by
  simp?
"""
FIXED = CONTROL.replace("simp [Nat.zero_add]", "simp")
QUIET = "theorem quietControl (n : Nat) : n = n := rfl\n"
KINDS = (
    ("This simp argument is unused:", WARNING),
    ("Variable name ", "linter.unusedVariables"),
    ("Unused tactic linter:", "unused-tactic"),
    ("this tactic is never executed", "unreachable-tactic"),
    ("The syntax is now `structure", "old-structure-syntax"),
    ("Try this:", "tactic-suggestion"),
)
LAKE_MESSAGE = re.compile(r"^(warning|error|info): (?:(.+?\.lean):(\d+):(\d+): )?(.*)$")
LAKE_JOB = re.compile(r"\[\d+/\d+\] (Built|Replayed|Ran) (\S+)")
DECLARATION = re.compile(r"^(?:(?:public|private|protected) )?(?:def|theorem) ([\w.']+)\b", re.M)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def category(message, kind=None):
    if kind and kind != "[anonymous]":
        return kind
    for prefix, name in KINDS:
        if message.startswith(prefix):
            return name
    for fragment, name in ((" has been deprecated:", "Lean.Linter.deprecatedAttr"),
                           ("already closes the goal", "redundant-tactic"),
                           ("resembles constructor", "constructor-name"),
                           ("does not change the goal", "redundant-tactic"),
                           ("would suffice", "simpler-tactic"),
                           ("uses 'sorry'", "admitted-proof")):
        if fragment in message:
            return name
    return "unclassified"


def lake_messages(text):
    lines = text.splitlines()
    job = {}
    for index, line in enumerate(lines):
        if match := LAKE_JOB.search(line):
            job = {"job": match[2], "materialization": match[1].lower()}
        if match := LAKE_MESSAGE.match(line):
            severity, path, lineno, column, message = match.groups()
            owner = (path.split("/", 2)[1] if path.startswith("vendor/") else
                     "upstream" if path.startswith(".lake/") else "workspace") if path else "infrastructure"
            row = {"severity": severity, "category": category(message), "owner": owner,
                   "path": path, "line": int(lineno) if lineno else None,
                   "column": int(column) if column else None, "example": message, **job}
            if severity == "warning" and index + 1 < len(lines):
                if match := re.match(r"^'([^']+)' has been deprecated: please replace this import", lines[index + 1]):
                    row.update(category="deprecated-import", dependency=match[1])
            yield row


def exception(path, source, kind, lineno, column, message):
    if not 0 <= lineno < len(lines := source.splitlines()):
        return None
    line = lines[lineno]
    if kind == "linter.unusedVariables" and path in PUBLIC_BINDERS:
        binding = re.match(r"Variable name `([^`]+)`", message)
        if binding and re.match(rf"{re.escape(binding[1])}\b", line[column:]):
            prefix = "\n".join(lines[:lineno] + [line[:column]])
            names = list(DECLARATION.finditer(prefix))
            namespace = re.findall(r"^namespace ([\w.']+)\b", prefix, re.M)
            if len(namespace) == 1 and names and ":=" not in prefix[names[-1].start():]:
                name = (f"{namespace[0]}.{names[-1][1]}", binding[1])
                if name in PUBLIC_BINDERS[path]:
                    return f"{'.'.join(name)}: {PUBLIC_BINDERS[path][name]}"
    if kind.startswith("deprecated-import:") and kind.partition(":")[2] in PRIVATE_IMPORTS:
        module = kind.partition(":")[2]
        if (path in PRIVATE_AUDITS and line.strip() == f"import all {module}"
                and any(prev.startswith("-- BEGIN generated private audit imports") for prev in lines[:lineno])
                and not any(prev.startswith("-- END generated private audit imports") for prev in lines[:lineno])):
            return f"{module}: generated private audit edge; keep the exact private artifact dependency"
    return None


@cache
def pinned_port_source(root, path):
    pins = json.loads((root.parent / "requirements/sha256-upstream.json").read_text(encoding="utf-8"))
    pinned = pins["extraction"].get(f"Hash/Sha256/{path.name}", {}).get("localSha256")
    return pinned and digest(root / path) == pinned


def pinned_port(root, path, row):
    port = Path(path)
    if (str(port.parent) != "Zcash/Primitives/Sha256/Fips" or
            row["category"] != "Lean.Linter.deprecatedAttr"):
        return None
    spelling = re.match(r"^`(if_pos|dif_pos|dif_neg)` has been deprecated:", row["example"])
    if not spelling:
        return None
    if pinned_port_source(root, port):
        return f"{spelling[1]}: SHA-256 port retains the pinned source bytes for mutation and provenance readback"
    return None


def load_jsonl(text):
    return [json.loads(line) for line in text.splitlines() if line.strip()]


def lsp_versions(log, saved, expected_uri):
    """Read the pin's server-native wire log, not a first/last-notification heuristic."""
    uri, version, progress = None, 0, None
    diagnostics, barriers, actions, pending, saves = [], {}, {}, {}, set()
    for entry in load_jsonl(log):
        msg = entry["msg"]
        method, p, req = msg.get("method"), msg.get("params", {}), msg.get("id")
        outgoing = entry["direction"] == "clientToServer"
        if outgoing and method == "shutdown":
            break
        if outgoing and method == "textDocument/didOpen":
            document = p["textDocument"]
            require(uri is None and p["dependencyBuildMode"] == "never", "not an isolated LSP open")
            uri, version = document["uri"], document["version"]
            require(uri == expected_uri and version == 1 and document["text"] == saved[version],
                    "wrong saved LSP source")
        elif outgoing and method == "textDocument/didChange":
            document = p["textDocument"]
            require(document["uri"] == uri and document["version"] == version + 1 and version in barriers,
                    "edited LSP document before its previous barrier")
            version = document["version"]
            require(p["contentChanges"] == [{"text": saved[version]}], "wrong saved LSP replacement")
            diagnostics, progress = [], None
        elif outgoing and method in ("textDocument/didSave", "textDocument/waitForDiagnostics",
                                     "textDocument/codeAction", "codeAction/resolve"):
            if method == "textDocument/didSave":
                require(p["textDocument"]["uri"] == uri and p["text"] == saved[version], "wrong didSave bytes")
                saves.add(version)
            elif method == "textDocument/waitForDiagnostics":
                require(p == {"uri": uri, "version": version} and version not in barriers
                        and (version == 1 or version in saves), "wrong diagnostics barrier or unsaved version")
                pending[req] = (version, method)
            else:
                params = p if method == "textDocument/codeAction" else p["data"]["params"]
                require(version in barriers and params["textDocument"]["uri"] == uri,
                        "code action does not match the settled document")
                pending[req] = (version, method)
        elif not outgoing and method == "textDocument/publishDiagnostics":
            if p["uri"] != uri or p.get("version") != version:
                continue
            updated = diagnostics + p["diagnostics"] if p.get("isIncremental") else p["diagnostics"]
            require(version not in barriers or updated == barriers[version],
                    "diagnostics changed after the pinned barrier")
            diagnostics = updated
        elif not outgoing and method == "$/lean/fileProgress":
            if p["textDocument"] == {"uri": uri, "version": version}:
                progress = p["processing"]
                require(not any(item.get("kind") == 2 for item in progress), "fatal LSP file setup/progress")
        elif not outgoing and entry["kind"] in ("response", "responseError") and req in pending:
            seen_version, request_method = pending.pop(req)
            require(version == seen_version and "result" in msg, "stale or failed LSP response")
            if request_method == "textDocument/waitForDiagnostics":
                require(progress == [], "LSP file did not finish processing")
                barriers[version] = diagnostics
            elif request_method == "textDocument/codeAction":
                actions.setdefault(version, []).extend(msg["result"])
    require(not pending and barriers.keys() == saved.keys(), "missing versioned LSP diagnostics barrier")
    return barriers, actions


def warning_keys(rows, source, *, server=False):
    """Use severity, category and same-source occurrence (Lean columns vs LSP UTF-16)."""
    result = Counter()
    lines = source.splitlines()
    for row in rows:
        if server:
            if row.get("severity") not in (1, 2):
                continue
            start = row.get("fullRange", row["range"])["start"]
            lineno, column = start["line"], start["character"]
            key = row["severity"], comparable_category(row["message"])
        else:
            if row["severity"] not in ("error", "warning"):
                continue
            start = row["pos"]
            lineno, column = start["line"] - 1, start["column"]
            if 0 <= lineno < len(lines):
                column = len(lines[lineno][:column].encode("utf-16-le")) // 2
            key = {"error": 1, "warning": 2}[row["severity"]], comparable_category(row["data"])
        result[(*key, lineno, column)] += 1
    return result


def comparable_category(message):
    # The pinned LSP omits most compiler kind IDs. Prefer the shared semantic
    # labels; for an unknown class compare its headline only on the same bytes.
    if match := re.search(r"^'([^']+)' has been deprecated: please replace this import", message, re.M):
        return "deprecated-import:" + match[1]
    name = category(message)
    return message.splitlines()[0] if name == "unclassified" and message else name


def setup_options(cli_log, server_setup):
    prefix = "trace: module setup: "
    setup, = [json.loads(line[len(prefix):]) for line in cli_log.splitlines() if line.startswith(prefix)]
    keys = ("name", "isModule", "options", "plugins", "dynlibs")
    options = {key: setup.get(key) for key in keys}
    require(options == {key: server_setup.get(key) for key in keys}, "compiler and server module options differ")
    # The server may need additional private IR. Ordinary imported olean
    # paths must nevertheless resolve to the same artifacts for both lanes.
    server_imports = server_setup["importArts"]
    require(all(module in server_imports and artifacts[0][0] == server_imports[module][0][0]
                for module, artifacts in setup["importArts"].items()), "compiler and server resolve different imports")
    return options


def _scope_commands(lake, lean, helper, source, out, replacement):
    flags = [lake, "--no-build", "--no-cache", "--no-ansi"]
    compiler = [*flags, "--verbose", "lean", str(source), "--", "--json"]
    yield "compiler", compiler
    yield "server-setup", [*flags, "setup-file", str(source)]
    yield "lsp", [lean, "--run", str(helper), lake, str(out), str(source),
                  *([str(replacement)] if replacement else [])]
    if replacement:
        yield "compiler-fixed", compiler


def scoped(run, workspace, source, out, *, replacement=None, clean=True):
    out.mkdir()
    before = out / "before.lean.txt"
    before.write_bytes(source.read_bytes())
    if replacement:
        (out / "after.lean.txt").write_bytes(replacement.read_bytes())
    helper = Path(__file__).with_name("LeanDiagnosticLsp.lean").resolve()
    for label, command in _scope_commands(run.lake, run.lean, helper, source, out, replacement):
        run(workspace, out, label, command)
    require(source.read_bytes() == (replacement or before).read_bytes(), "source changed during diagnostic capture")
    return read_scope(out, source, source.relative_to(workspace).as_posix(), clean=clean, repaired=bool(replacement))


def read_scope(out, source, file, *, clean, repaired=False):
    text = (out / "before.lean.txt").read_text(encoding="utf-8")
    saved = {1: text}
    if repaired:
        saved[2] = (out / "after.lean.txt").read_text(encoding="utf-8")
        require(text == CONTROL and saved[2] == FIXED, "wrong saved warning control sources")
    wire, = out.glob("LSP_*.log")
    options = setup_options((out / "compiler.stderr.log").read_text(encoding="utf-8"),
                            json.loads((out / "server-setup.stdout.log").read_text(encoding="utf-8")))
    rows = load_jsonl((out / "compiler.stdout.log").read_text(encoding="utf-8"))
    require(all(Path(row["fileName"]) == source for row in rows), "foreign compiler diagnostic source")
    diagnostics, actions = lsp_versions(wire.read_text(encoding="utf-8"), saved, source.as_uri())
    observed = warning_keys(rows, text)
    require(observed == warning_keys(diagnostics[1], text, server=True),
            f"compiler and server disagree: {source}: {observed}")
    exceptions = []
    for row in rows:
        if row["severity"] != "warning":
            continue
        pos = row["pos"]
        kind = comparable_category(row["data"])
        justification = exception(file, text, kind, pos["line"] - 1, pos["column"], row["data"])
        if justification:
            exceptions.append(justification)
        elif clean:
            raise ValueError(f"{file}:{pos['line']}: unexpected warning: {kind}")
    if clean:
        require(not any(key[0] == 1 for key in observed), f"{file}: compiler error")
    if repaired:
        final = warning_keys(diagnostics[2], saved[2], server=True)
        require([key[:2] for key in observed.elements()] == [(2, WARNING)] and not final,
                "expected warning control did not disappear after the saved repair")
        require(any(row.get("kind") == "quickfix" and row.get("edit") for row in actions.get(1, ())),
                "missing quickfix for intentional actionable warning")
        require(any(row.get("severity") == 3 and category(row["message"]) == "tactic-suggestion"
                    for row in diagnostics[2]), "intentional informational suggestion was lost")
        fixed = load_jsonl((out / "compiler-fixed.stdout.log").read_text(encoding="utf-8"))
        require(all(Path(row["fileName"]) == source for row in fixed) and not warning_keys(fixed, saved[2]),
                "fixed control still warns or observes a foreign compiler source")
    return {"file": str(source), "relativeFile": file, "options": options, "exceptions": exceptions,
            "versions": [{"version": version, "actionTitles": [row["title"] for row in actions.get(version, ())],
                          "warningKinds": [key[1] for key in warning_keys(items, saved[version], server=True).elements()]}
                         for version, items in diagnostics.items()]}


def clean_warm(control):
    expected = [("warning", WARNING, "Warning.lean")]
    for phase in ("clean", "warm"):
        text = "".join((control / f"{phase}.{stream}.log").read_text(encoding="utf-8")
                       for stream in ("stdout", "stderr"))
        require([(row["severity"], row["category"], row["path"]) for row in lake_messages(text)
                 if row["severity"] != "info"] == expected, "clean/warm warning control classification mismatch")
        if phase == "clean":
            require(re.search(r"\] Built Warning\b", text) and re.search(r"\] Built Quiet\b", text),
                    "clean control did not elaborate both targets")
        else:
            require(re.search(r"\] Replayed Warning\b", text) and not re.search(r"\] Built (Warning|Quiet)\b", text),
                    "warm control was not a replay")


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def artifacts(output):
    inventory = {}
    for path in sorted(output.rglob("*")):
        require(not path.is_symlink(), f"indirect diagnostic artifact: {path}")
        if path.is_file() and path != output / "diagnostics.json":
            inventory[path.relative_to(output).as_posix()] = digest(path)
    return inventory


def _check_commands(output, report):
    """Treat original absolute paths as coordinates, never as local input paths."""
    inputs = report["workspaceInputs"]
    workspace = Path(inputs[-1]["path"]).parent
    helper = Path(inputs[2]["path"])
    prefix = Path((output / "prefix.stdout.log").read_text(encoding="utf-8").strip())
    lake, lean = str(prefix / "bin/lake"), str(prefix / "bin/lean")
    require(workspace.is_absolute() and inputs[-1]["path"] == str(workspace / "lake-manifest.json")
            and helper == Path(inputs[1]["path"]).with_name("LeanDiagnosticLsp.lean")
            and helper.is_absolute() and prefix.is_absolute() and report["lake"]["path"] == lake
            and report["compiler"]["path"] == lean, "foreign diagnostic workspace or toolchain")
    commands = iter(report["commands"])
    origin = Path(report["commands"][0]["stdout"]["path"]).parent
    require(origin.is_absolute(), "missing diagnostic output directory")

    def check(cwd, folder, label, argv):
        row = next(commands, None)
        require(row and row["cwd"] == str(cwd) and row["label"] == label and row["command"] == argv
                and row["exitCode"] == 0 and not row["timedOut"] and row["timeoutSeconds"] == 35,
                f"wrong diagnostic invocation: {folder}/{label}")
        for side in ("stdout", "stderr"):
            name = folder / f"{label}.{side}.log"
            require(row[side] == {"path": str(origin / name), "bytes": (output / name).stat().st_size,
                                  "sha256": report["artifacts"][name.as_posix()]},
                    f"wrong diagnostic stream: {name}")

    def scope(cwd, folder, row, replacement=None):
        relative = Path(row["relativeFile"])
        source = cwd / relative
        require(not relative.is_absolute() and ".." not in relative.parts and source.suffix == ".lean"
                and str(source) == row["file"], "foreign diagnostic scope")
        for label, argv in _scope_commands(lake, lean, helper, source, origin / folder, replacement):
            check(cwd, folder, label, argv)

    check(workspace, Path(), "prefix", [report.get("bootstrapLake", "lake"), "--no-cache", "env", "lean", "--print-prefix"])
    check(workspace, Path(), "version", [lake, "--no-cache", "env", "lean", "--version"])
    scopes = report["scopes"]
    require(scopes and len({row["file"] for row in scopes}) == len(scopes), "empty or duplicate diagnostic scope")
    for index, row in enumerate(scopes):
        scope(workspace, Path(f"scope-{index}"), row)
    if report["status"] == "passed":
        control = report["controls"]
        fixture = Path(control["file"]).parent
        require(fixture.is_absolute() and control["relativeFile"] == "Warning.lean"
                and report["infrastructureControl"] == {"command": [str(fixture / "missing-lean"), "--version"],
                    "cwd": str(fixture), "errno": 2, "status": "refused"}, "wrong infrastructure control")
        build = ["--no-cache", "--no-ansi", "build", "+Warning", "+Quiet"]
        check(fixture, Path("controls"), "clean", [lake, *build])
        check(fixture, Path("controls"), "warm", [lake, "--no-build", *build])
        scope(fixture, Path("controls/saved-fix"), control, fixture / "Fixed.lean")
    require(next(commands, None) is None, "surplus diagnostic invocation")


def read_record(output, seal):
    record = output / "diagnostics.json"
    require(not record.is_symlink() and digest(record) == seal, "wrong diagnostic receipt identity")
    report = json.loads(record.read_text(encoding="utf-8"))
    require(report["status"] in ("passed", "observed") and report["artifacts"] == artifacts(output)
            and report["commands"] and len(report["workspaceInputs"]) >= 6,
            "failed diagnostic commands or missing/changed artifacts")
    clean = report["status"] == "passed"
    _check_commands(output, report)
    require((output / "version.stdout.log").read_text(encoding="utf-8").strip() == report["toolchain"],
            "foreign diagnostic toolchain")
    require(all(row["snapshot"] == f"workspace-inputs/{i}-{Path(row['path']).name}.txt"
                and report["artifacts"].get(row["snapshot"]) == row["sha256"]
                and (output / row["snapshot"]).stat().st_size == row["bytes"]
                for i, row in enumerate(report["workspaceInputs"])), "workspace input digest mismatch")
    for index, row in enumerate(report["scopes"]):
        actual = read_scope(output / f"scope-{index}", Path(row["file"]), row["relativeFile"], clean=clean)
        require(actual == {key: value for key, value in row.items() if key != "imports"}, "scope summary disagrees with raw diagnostics")
    if clean:
        control, row = output / "controls", report["controls"]
        clean_warm(control)
        require(read_scope(control / "saved-fix", Path(row["file"]), row["relativeFile"],
                           clean=False, repaired=True) == row, "warning control summary disagrees with raw diagnostics")
    return report["status"]


def run_check(root, workspace, output, sources, *, observe=False, client_dependency=None):
    import os
    import tempfile
    from lean_artifacts import (checked_lean_toolchain, git_checkout_command, guard_project_roots,
                                require_package, selected_lake)
    from lean_header import read_header
    from observations import identity
    from qualification import run_process

    package = root / "lean"
    require_package(package)
    guard_project_roots(package)
    output.mkdir(parents=True)
    cases = []
    env = {key: val for key, val in os.environ.items() if key not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    env["LEAN_NUM_THREADS"] = "2"

    def run(cwd, out, label, command):
        _, stdout, code = run_process(cwd, out, label, list(map(str, command)), cases,
                                      timeout=35, env=env, check=False)
        cases[-1]["cwd"] = str(cwd)
        require(code == 0, f"{label}: compiler/Lake/server infrastructure failure; see {out}")
        return Path(stdout).read_text(encoding="utf-8"), (out / f"{label}.stderr.log").read_text(encoding="utf-8")

    report = {"status": "failed", "commands": cases, "scopes": [], "bootstrapLake": selected_lake()}
    try:
        prefix, _ = run(workspace, output, "prefix", [report["bootstrapLake"], "--no-cache", "env", "lean", "--print-prefix"])
        run.lake, run.lean = str(Path(prefix.strip()) / "bin/lake"), str(Path(prefix.strip()) / "bin/lean")
        version, _ = run(workspace, output, "version", [run.lake, "--no-cache", "env", "lean", "--version"])
        checked_lean_toolchain(root, version.strip())
        inputs = [root / "toolchains.lock.toml", Path(__file__).resolve(),
                  Path(__file__).with_name("LeanDiagnosticLsp.lean").resolve()]
        configs = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
        if workspace != package:
            # The public workflow can stage the admitted local package under a new path.
            from public_consumer import local_dependency
            dependency = client_dependency or package
            local_dependency(workspace, dependency)
            require(all((dependency / name).read_bytes() == (package / name).read_bytes() for name in configs),
                    "consumer dependency configuration does not match the selected branch")
            inputs.extend(dependency / name for name in configs if dependency != package)
        inputs.extend(base / name for base in dict.fromkeys((package, workspace)) for name in configs)
        snapshots = output / "workspace-inputs"
        snapshots.mkdir()
        bindings = []
        for index, path in enumerate(inputs):
            target = snapshots / f"{index}-{path.name}.txt"
            target.write_bytes(path.read_bytes())
            bindings.append(identity(path) | {"snapshot": target.relative_to(output).as_posix()})
        report.update(toolchain=version.strip(), compiler=identity(Path(run.lean), executable=True),
                      lake=identity(Path(run.lake), executable=True), leanThreads=2, workspaceInputs=bindings,
                      revision=git_checkout_command(root, "rev-parse", "HEAD") if (root / ".git").exists() else None)
        for index, name in enumerate(sources):
            source = (workspace / name).resolve(strict=True)
            require(source.is_relative_to(workspace) and source.suffix == ".lean", "source outside the requested workspace")
            header = read_header(source.read_text(encoding="utf-8"))
            report["scopes"].append(scoped(run, workspace, source, output / f"scope-{index}", clean=not observe)
                                    | {"imports": [edge.module for edge in header.imports]})
        if not observe:
            control = output / "controls"
            control.mkdir()
            with tempfile.TemporaryDirectory(prefix="zpoon-diagnostics-") as temporary:
                fixture = Path(temporary).resolve()
                (fixture / "lean-toolchain").write_bytes((package / "lean-toolchain").read_bytes())
                (fixture / "lakefile.toml").write_text(
                    'name = "diagnosticControls"\n[[lean_lib]]\nname = "Warning"\n[[lean_lib]]\nname = "Quiet"\n')
                warning, quiet, fixed = (fixture / name for name in ("Warning.lean", "Quiet.lean", "Fixed.lean"))
                for path, text in ((warning, CONTROL), (quiet, QUIET), (fixed, FIXED)):
                    path.write_text(text, encoding="utf-8")
                build = [run.lake, "--no-cache", "--no-ansi", "build", "+Warning", "+Quiet"]
                for path in (fixture / "lean-toolchain", fixture / "lakefile.toml", quiet):
                    (control / (path.name + ".txt")).write_bytes(path.read_bytes())
                run(fixture, control, "clean", build)
                run(fixture, control, "warm", [run.lake, "--no-build", *build[1:]])
                clean_warm(control)
                report["controls"] = scoped(run, fixture, warning, control / "saved-fix", replacement=fixed, clean=False)
                # Invoke the same runner, not an empty or fabricated compiler transcript.
                try:
                    run(fixture, control, "missing-compiler", [fixture / "missing-lean", "--version"])
                except FileNotFoundError as error:
                    report["infrastructureControl"] = {"status": "refused", "command": [error.filename, "--version"],
                                                       "errno": error.errno, "cwd": str(fixture)}
                else:
                    raise ValueError("a missing compiler did not fail")
        report["status"] = "observed" if observe else "passed"
    finally:
        report["artifacts"] = artifacts(output)
        (output / "diagnostics.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


def check_arguments(parser):
    parser.add_argument("--output", type=Path, required=True, help="fresh directory for diagnostics and raw logs")
    parser.add_argument("--workspace", default="lean", choices=("lean", "examples/public", "examples/downstream"))
    parser.add_argument("--client-workspace", type=Path, help="already provisioned disposable local consumer workspace")
    parser.add_argument("--client-dependency", type=Path, help="staged copy of the exact selected Lean package")
    parser.add_argument("--file", action="append", default=[], help="saved file relative to the workspace (repeatable)")
    parser.add_argument("--observe", action="store_true", help="inventory warnings without giving clean-check credit")


def command(root, args):
    workspace = args.client_workspace.resolve(strict=True) if args.client_workspace else root / args.workspace
    require(args.file or workspace == root / "lean", "public/downstream diagnostics need explicit --file selection")
    require(not args.client_dependency or workspace != root / "lean", "--client-dependency needs a separate client workspace")
    dependency = args.client_dependency.resolve(strict=True) if args.client_dependency else None
    run_check(root, workspace, args.output.resolve(), args.file or DEFAULT_FILES, observe=args.observe,
              client_dependency=dependency)
    print(f"{'diagnostic observations' if args.observe else 'bounded diagnostic check'}: {args.output}")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    run = sub.add_parser("check")
    run.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    check_arguments(run)
    inventory = sub.add_parser("inventory", help="classify an original complete Lake build log, without building")
    inventory.add_argument("log", type=Path)
    inventory.add_argument("--lean-root", type=Path, help="exact source directory matching this log (for named exceptions)")
    inventory.add_argument("--require-explained", action="store_true", help="fail on any error or unexplained workspace warning")
    read = sub.add_parser("read", help="recompare relocated raw diagnostic evidence without Lean or Lake")
    read.add_argument("output", type=Path)
    read.add_argument("--receipt-sha256", required=True)
    args = parser.parse_args()
    try:
        if args.action == "check":
            return command(args.root.resolve(), args)
        if args.action == "read":
            print(f"diagnostic readback: {read_record(args.output, args.receipt_sha256)}")
            return 0
        sources = {}
        require(not args.require_explained or args.lean_root, "--require-explained requires the exact --lean-root")
        unresolved = 0
        transcript = args.log.read_text(encoding="utf-8")
        if args.require_explained:
            require(re.search(r"^Build completed successfully\b", transcript, re.M),
                    "no successful fresh Lake build completion in the log")
        for row in lake_messages(transcript):
            path = row["path"]
            if args.lean_root and path and row["severity"] == "warning" and row["owner"] == "workspace":
                if path not in sources:
                    candidate = (args.lean_root / path).resolve()
                    sources[path] = candidate.read_text(encoding="utf-8") if (
                        candidate.is_relative_to(args.lean_root.resolve()) and candidate.is_file()) else ""
                kind = row["category"] + (":" + row["dependency"] if "dependency" in row else "")
                justification = (exception(path, sources[path], kind, row["line"] - 1, row["column"], row["example"])
                                 or pinned_port(args.lean_root, path, row))
                if justification:
                    row["exception"] = justification
            if row["severity"] == "error" or (
                    row["severity"] == "warning" and row["owner"] in ("workspace", "infrastructure")
                    and "exception" not in row):
                unresolved += 1
            print(json.dumps(row, sort_keys=True))
        if args.require_explained:
            require(unresolved == 0, f"{unresolved} unresolved warnings/errors; inspect the inventory")
        return 0
    except (OSError, ValueError, KeyError) as error:
        print(f"diagnostics: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
