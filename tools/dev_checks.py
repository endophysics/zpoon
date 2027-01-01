"""Plan and run the cached development checks; qualification is a separate lane."""
from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass, field
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess as sp
import sys
import tomllib

from lean_artifacts import PROJECT_MODULES, require_package, selected_lake
from lean_header import read_header
import offline_config
import upgrade_identities


CLIENTS = ("examples/public", "examples/downstream")
LEAN_CONFIG = {"lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain"}
CLIENT_CONFIG = {f"{d}/{name}" for d in CLIENTS for name in ("lakefile.toml", "lean-toolchain")}
INCLUDE = re.compile(r'\binclude_str\s+("(?:[^"\\]|\\.)*")')
LEAN_REGRESSIONS = {
    "Tests.HistoricalTransitionCases", "Tests.HistoricalMonetaryCases", "Tests.LocalHeaderCommitmentControls",
    "Tests.HistoricalOutcomes",
    "Tests.NU8FailedCharges", "Tests.NU8ValidatorOutcomes", "Tests.NU8SaplingLifecycle",
    "Tests.NU8QuantifiedBatch", "Tests.NU8PolicySelection", "Tests.Sha256Vectors", "Tests.Blake2s256",
    "Tests.ScriptSigopsControls",
}
INTEGRATION_AUDITS = {
    "Tests.ShieldedLifecycleDependencies", "Tests.OrchardActionConsumers", "Tests.SelectionDependencies",
    "Tests.NU8BatchDependencies", "Tests.V7AuthorizationDependencies",
}
HISTORICAL_REPORT = "tests/test_historical_stream_reports.py"
NU8_REPORT = "tests/test_nu8_stream_reports.py"
PUBLIC_TEST = "tests/test_public_consumer.py"
PLAN_TEST = "tests/test_dev_checks.py"
CONFIG_INPUTS = {offline_config.DESCRIPTION, offline_config.PROVENANCE, offline_config.PROFILE,
                 offline_config.ROUTING_SCHEMA, offline_config.REFERENCE, offline_config.LEAN_NETWORK,
                 offline_config.LEAN_EXCHANGE, offline_config.RUST_EXCHANGE, offline_config.PYTHON_EXCHANGE,
                 "tools/offline_config.py", "profiles/profile.schema.json", "requirements/vendor-zebra.json",
                 "vendor/zebra", ".gitmodules"}
UPGRADE_INPUTS = set(map(str, (*upgrade_identities.SOURCE_PATHS, upgrade_identities.PROJECTION_PATH,
                                upgrade_identities.EXPORTER_PATH))) | {"tools/upgrade_identities.py"}
DEFERRED = ("full consumer sweep, check/integrity and compiler exports, generated coverage views, "
            "witness/SHA qualification, setup certification, replays and adversarial campaigns")


def git(root: Path, *args: str) -> bytes:
    result = sp.run(["git", *args], cwd=root, capture_output=True)
    if result.returncode:
        raise ValueError(f"git {shlex.join(args)}: {result.stderr.decode(errors='replace').strip()}")
    return result.stdout


def git_paths(output: bytes) -> set[str]:
    return {os.fsdecode(p) for p in output.split(b"\0") if p}


def compare(root: Path, revision: str | None, paths: list[str] | None) -> tuple[str, set[str]]:
    if revision is None:
        upstream = "origin/experimental/nu8" if (root / "lean/Zcash/Experimental/NU8.lean").is_file() else "origin/main"
        base = git(root, "merge-base", "HEAD", upstream).decode().strip()
    else:
        base = git(root, "rev-parse", "--verify", "--end-of-options", revision + "^{commit}").decode().strip()
    # Deliberately disable rename detection: both the old name and new name seed the graph.
    changed = (git_paths(git(root, "diff", "--no-ext-diff", "--no-renames", "--name-only", "--ignore-submodules=dirty",
                             "-z", base, "--"))
               | git_paths(git(root, "ls-files", "--others", "--exclude-standard", "-z")))
    if paths:
        selected = set(paths)
        if extra := selected - changed:
            raise ValueError("--path must name an actual changed path: " + ", ".join(sorted(extra)))
        changed = selected
    return base, changed


def inventory(root: Path) -> set[str]:
    return {p for p in git_paths(git(root, "ls-files", "--cached", "--others", "--exclude-standard", "-z"))
            if (root / p).is_file()}


def module_id(path: str) -> tuple[str, str] | None:
    if not path.endswith(".lean"):
        return None
    for package in ("lean/vendor", "lean", *CLIENTS):
        if path.startswith(package + "/"):
            mod = path[len(package) + 1:-5].replace("/", ".")
            return ("lean" if package == "lean/vendor" else package, mod)
    return None


@dataclass
class Graph:
    imports: dict[str, set[str]] = field(default_factory=dict)
    embedded: dict[str, set[str]] = field(default_factory=dict)
    mathlib: dict[str, set[str]] = field(default_factory=dict)
    missing: dict[str, str] = field(default_factory=dict)
    callers: dict[str, set[str]] = field(default_factory=lambda: defaultdict(set))


def lean_graph(root: Path, files: set[str], deleted: set[str]) -> Graph:
    graph = Graph()
    modules: dict[tuple[str, str], str] = {}
    for path in sorted(files | deleted):
        if (key := module_id(path)) is not None:
            if key in modules and path in files and modules[key] in files:
                raise ValueError(f"duplicate Lean module: {path} and {modules[key]}")
            if path in files or key not in modules:
                modules[key] = path
    for path in sorted(files):
        key = module_id(path)
        if key is None and not (path.startswith("tools/") and path.endswith(".lean")):
            continue
        package, _ = key if key else ("lean", "")
        text = (root / path).read_text(encoding="utf-8")
        try:
            header = read_header(text)
        except ValueError as error:
            raise ValueError(f"Lean header in {path}: {error}") from error
        edges = graph.imports[path] = set()
        for edge in header.imports:
            name = edge.module
            prefix = name.partition(".")[0]
            dependency = modules.get((package, name)) or modules.get(("lean", name))
            if dependency is None and prefix in PROJECT_MODULES:
                source_dir = PROJECT_MODULES[prefix]
                dependency = (Path("lean", source_dir, *name.split(".")).with_suffix(".lean")).as_posix()
            if dependency is not None:
                edges.add(dependency)
                graph.callers[dependency].add(path)
                if dependency not in files:
                    graph.missing[dependency] = name
            elif prefix == "Mathlib":
                graph.mathlib.setdefault(path, set()).add(name)
        for match in INCLUDE.finditer(text):
            source = os.path.normpath(os.path.join(os.path.dirname(path), json.loads(match[1])))
            graph.embedded.setdefault(path, set()).add(source)
            graph.callers[source].add(path)
    return graph


@dataclass
class Plan:
    base: str
    paths: set[str]
    modules: dict[str, dict[str, str]] = field(default_factory=lambda: defaultdict(dict))
    tasks: dict[tuple[str, ...], str] = field(default_factory=dict)
    embedded: dict[str, set[str]] = field(default_factory=dict)
    mathlib: set[str] = field(default_factory=set)
    notes: set[str] = field(default_factory=set)
    zebra: bool = False

    @property
    def lean(self) -> bool:
        return bool(self.modules) or any(t[0] in {"lean-script", "upgrade"} for t in self.tasks)

    @property
    def cargo(self) -> bool:
        return any(t[0] == "cargo" for t in self.tasks)

    def add(self, task: tuple[str, ...], why: str) -> None:
        self.tasks.setdefault(task, why)


def is_doc(path: str) -> bool:
    name = Path(path).name
    return (path.endswith((".md", ".rst", ".adoc")) and not path.startswith("atlas/")) or name.startswith(("LICENSE", "COPYING")) or name == "NOTICE"


def client_modules(root: Path, package: str) -> dict[str, str]:
    config = tomllib.loads((root / package / "lakefile.toml").read_text())
    return {module: item["name"] for key in ("lean_exe", "lean_lib") for item in config.get(key, [])
            for module in ((item.get("root", item["name"]),) if key == "lean_exe" else item.get("roots", [item["name"]]))}


def cargo_plan(root: Path, plan: Plan, files: set[str], paths: set[str]) -> None:
    if not paths:
        return
    manifests = {str(Path(p).parent): p for p in files if Path(p).name == "Cargo.toml"}
    configs = {d: tomllib.loads((root / path).read_text()) for d, path in manifests.items()}
    root_members = configs.get(".", {}).get("workspace", {}).get("members", [])
    workspace = {d for d in configs if any(Path(d).match(pattern) for pattern in root_members)}
    global_input = {"Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "toolchains.lock.toml", ".cargo/config.toml",
                    ".gitmodules", "vendor/zebra"}
    selected: dict[str, str] = {}
    for path in sorted(paths):
        if path in global_input:
            selected.update((d, path) for d in workspace | {"."})
            if path in {"rust-toolchain.toml", "toolchains.lock.toml", ".cargo/config.toml"}:
                selected.update((d, path) for d in ("crates/offline-native", "crates/shielded-native", "tools/nu8_spend_batch")
                                if d in configs)
            elif path in {".gitmodules", "vendor/zebra"}:
                selected["vendor/zebra"] = path
        else:
            parent = next((str(d) for d in Path(path).parents if str(d) in manifests and str(d) != "."), None)
            if parent is None:
                raise ValueError(f"no Cargo manifest for {path}; select the supported native build explicitly")
            selected.setdefault(parent, path)
    # A local dependency may have callers in other workspaces. Traverse path dependencies,
    # including target-specific sections; Cargo still checks their pinned dependency graph.
    def dependencies(config: dict):
        for key, value in config.items():
            if key in {"dependencies", "build-dependencies", "dev-dependencies"}:
                yield from (row["path"] for row in value.values() if isinstance(row, dict) and "path" in row)
            elif key == "target":
                for section in value.values():
                    yield from dependencies(section)

    inputs = {d: {os.path.normpath(os.path.join(d, p)) for p in dependencies(cfg)} for d, cfg in configs.items()}
    shared = configs.get(".", {}).get("workspace", {}).get("dependencies", {})
    for directory in workspace:
        for key in ("dependencies", "dev-dependencies", "build-dependencies"):
            for name, binding in configs[directory].get(key, {}).items():
                inherited = shared.get(name)
                if (isinstance(binding, dict) and binding.get("workspace") and
                        isinstance(inherited, dict) and "path" in inherited):
                    inputs[directory].add(os.path.normpath(inherited["path"]))
    again = True
    while again:
        again = False
        for directory, deps in inputs.items():
            why = {p for p in deps if p in selected or
                   (p.startswith("vendor/zebra/") and "vendor/zebra" in selected)}
            if directory not in selected and why:
                selected[directory] = "local Rust dependency " + ", ".join(sorted(why))
                again = True
    for directory, reason in sorted(selected.items()):
        if directory == "vendor/zebra":
            continue
        if directory == ".":
            plan.add(("cargo", "check", "--locked", "--all-targets", "--workspace", "--manifest-path", "Cargo.toml"), reason)
        elif directory in workspace:
            if "." not in selected:
                plan.add(("cargo", "check", "--locked", "--all-targets", "--package", configs[directory]["package"]["name"]), reason)
        elif "workspace" in configs[directory]:
            manifest = manifests[directory]
            plan.add(("cargo", "check", "--locked", "--all-targets", "--manifest-path", manifest), reason)
            if directory == "tools/nu8_spend_batch":
                plan.add(("cargo", "test", "--locked", "--manifest-path", manifest, "a_draw_cannot_be_reused_in_a_later_chunk"), reason)
        elif not any(directory in deps and caller in selected for caller, deps in inputs.items()):
            raise ValueError(f"cannot identify the Cargo workspace for {directory}")
        # Unregistered vendored packages are compiled by their selected path
        # callers, using those callers' lockfiles, not a new floating lock.
    # Pin provisioning, not a floating SDK checkout.
    plan.zebra |= any(any(p.startswith("vendor/zebra/") for p in deps) for d, deps in inputs.items() if d in selected)


def plan_changes(root: Path, base: str, paths: set[str], *, dependency_audits: bool = False) -> Plan:
    plan = Plan(base, paths)
    if not paths:
        plan.notes.add("no tracked or unignored changes relative to the selected base")
        return plan
    files = inventory(root)
    active = {p for p in paths if not is_doc(p) or p in CONFIG_INPUTS}
    if not active:
        plan.notes.add("documentation/notice only; no executable work")
        return plan

    # Tooling-only changes must not load a Lean graph or start Lake. This
    # named Python input is the one embedded in shipped Lean workers.
    lean_inputs = LEAN_CONFIG | CLIENT_CONFIG | UPGRADE_INPUTS | {"tools/nu8_transport_exchange.py"}
    scan = any(p in lean_inputs or p.endswith((".lean", ".c", ".cpp", ".h", ".hpp")) or
               p.startswith(("profiles/", "decisions/", "fixtures/", "crates/historical-native/")) for p in active)
    graph = lean_graph(root, files, paths - files) if scan else Graph()
    embedded_inputs = set().union(*graph.embedded.values())
    seed: dict[str, str] = {}
    rust: set[str] = set()

    def test(path: str, why: str) -> None:
        if path not in files or ("test", path) in plan.tasks or ("unittest", path) in plan.tasks:
            return
        # Some modules only define TestCases: executing them as scripts would
        # report success without collecting a single assertion.
        try:
            tree = ast.parse((root / path).read_bytes(), filename=path)
        except SyntaxError as error:
            raise ValueError(f"cannot collect {path}: {error}") from error
        suite = any((isinstance(node, ast.ImportFrom) and node.module == "unittest") or
                       (isinstance(node, ast.Import) and any(n.name == "unittest" for n in node.names))
                       for node in tree.body)
        plan.add(("unittest" if suite else "test", path), why)

    def lean_if_present(path: str, why: str) -> None:
        if path in files:
            seed.setdefault(path, why)

    def historical(why: str) -> None:
        test(HISTORICAL_REPORT, why)
        lean_if_present("lean/Zcash/Runtime/Historical/Main.lean", why)

    for path in sorted(active):
        if path in CONFIG_INPUTS:
            plan.add(("config",), path)
            plan.zebra = True
        if path in UPGRADE_INPUTS:
            plan.add(("upgrade",), path)
            lean_if_present("lean/Zcash/Network/Public.lean", path)
        if path in LEAN_CONFIG:
            for module in ("Zcash", "Zcash/Validator/Historical", "Zcash/Validator/NU8"):
                lean_if_present(f"lean/{module}.lean", f"bounded package configuration check: {path}")
            test(PUBLIC_TEST, path)
        elif path in CLIENT_CONFIG:
            client = str(Path(path).parent)
            targets = client_modules(root, client)
            if not targets:
                raise ValueError(f"no client modules configured: {client}")
            for module in targets:
                if module not in {"NU8Consumer", "SaplingSetupCertificateClient", "SaplingSetupCertificateAccelerated"}:
                    seed[f"{client}/{module.replace('.', '/')}.lean"] = path
        elif module_id(path) is not None or (path.startswith("tools/") and path.endswith(".lean")):
            seed[path] = "changed source"
            if path.startswith(("lean/Zcash/Runtime/Historical/", "lean/Zcash/Validator/Historical")):
                test(HISTORICAL_REPORT, path)
            elif path.startswith(("lean/Zcash/Runtime/NU8", "lean/Zcash/Validator/NU8", "lean/Zcash/Experimental/NU8/")):
                test(NU8_REPORT, path)
        elif (path in {"Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "toolchains.lock.toml", ".cargo/config.toml",
                       ".gitmodules", "vendor/zebra"} or Path(path).name in {"Cargo.toml", "Cargo.lock"}
              or path.endswith(".rs")):
            rust.add(path)
            if path.startswith(("crates/offline-native/", "crates/validation-")) or path in {"Cargo.lock", "vendor/zebra"}:
                test(HISTORICAL_REPORT, path)
            if path.startswith(("crates/shielded-native/", "crates/modern-oracle/", "crates/bonsai-native/",
                                "tools/nu8_spend_batch/", "tools/nu8_suffix_miner/")):
                test(NU8_REPORT, path)
        elif path.startswith("crates/historical-native/") or path.endswith((".c", ".cpp", ".h", ".hpp")):
            historical(path)
            test("tests/test_native_semantics.py", path)
            plan.notes.add(f"{path}: SDK/native linkage is an explicit native integration check; focused checks cover callers/contracts")
        elif path.startswith("tools/ironwood/locks/") and path.endswith(".json"):
            if path not in files:
                raise ValueError(f"missing reviewed lock: {path}")
            plan.add(("json", path), "changed review lock")
            plan.notes.add("Ironwood closure matching and certificate review require the explicit audit lane")
        elif path.startswith(("profiles/", "decisions/", "fixtures/", "requirements/", "atlas/")):
            if path in files and path.endswith(".json") and path not in {"requirements/current-contract.json", "requirements/model.json"}:
                plan.add(("json", path), "changed configuration or fixture data")
            if path.startswith(("profiles/", "decisions/", "fixtures/historical/")):
                test(HISTORICAL_REPORT, path)
                lean_if_present("lean/Tests/HistoricalPolicy.lean", path)
            if "nu8" in path.lower():
                test(NU8_REPORT, path)
                lean_if_present("lean/Tests/NU8PolicySelection.lean", path)
            if path.startswith(("requirements/", "atlas/")) and path not in CONFIG_INPUTS | UPGRADE_INPUTS:
                plan.add(("catalog",), path)
                plan.zebra = True
        elif path.startswith("tests/") and path.endswith(".py"):
            if path in files:
                test(path, "changed test")
            else:
                test(PLAN_TEST, f"test removed or moved: {path}")
        elif path.endswith(".py") and path.startswith(("tools/", "scripts/", "examples/")):
            if path in files:
                plan.add(("syntax", path), "changed Python tool")
            else:
                test(PLAN_TEST, f"tool removed or moved: {path}")
            stem = Path(path).stem
            test(f"tests/test_{stem}.py", path)
            test(f"tests/{stem}_regressions.py", path)
            if stem in {"zpoon", "dev_checks", "lean_header", "lean_artifacts"}:
                test(PLAN_TEST, path)
            if stem in {"public_consumer", "lean_header", "lean_artifacts"}:
                test(PUBLIC_TEST, path)
            if stem in {"report_transport", "historical_reports", "historical_stream_controls"}:
                test(HISTORICAL_REPORT, path)
            if stem in {"report_transport", "nu8_reports", "nu8_stream_growth", "nu8_transport_exchange"}:
                test(NU8_REPORT, path)
            if stem == "module_audits":
                plan.add(("audit-imports",), "changed private import generator; verify its actual outputs")
                plan.zebra = True
        elif path.endswith(".sh") or path == ".githooks/pre-commit":
            if path in files:
                plan.add(("shell", path), "changed shell entrypoint")
            if "adapter" in path or "native" in path or "legacy" in path:
                test("tests/test_native_semantics.py", path)
        elif path.startswith(".github/") or path in {".gitignore", ".dockerignore", "Dockerfile"}:
            test(PLAN_TEST, path)
        elif path not in graph.callers and path not in CONFIG_INPUTS | UPGRADE_INPUTS:
            raise ValueError(f"no focused selection rule for {path}; add a bounded check or split this input into its explicit lane")
        if path in embedded_inputs:
            seed[path] = "changed compile-time file input"
    cargo_plan(root, plan, files, rust)
    for deleted in sorted(active & graph.missing.keys()):
        if callers := graph.callers[deleted] & files:
            raise ValueError(f"{min(callers)} imports missing local module {graph.missing[deleted]} ({deleted})")

    # Reverse edges select existing proof/code callers. Tests that are expensive
    # qualification roots and opt-in client aggregates don't become implicit gates.
    chosen = set(seed)
    seen = set(seed)
    queue = deque(sorted(seed))
    reason = seed.copy()
    while queue:
        dep = queue.popleft()
        for caller in sorted(graph.callers.get(dep, ())):
            if caller in chosen or (ident := module_id(caller)) is None:
                # Standalone tools are selected explicitly, not via every import.
                continue
            _, name = ident
            if name in {"Tests", "NU8Consumer"}:
                continue
            if name.startswith("Tests.") and name not in LEAN_REGRESSIONS:
                audit = name in INTEGRATION_AUDITS
                test_helper = (dep in chosen and dep.startswith("lean/Tests/") and
                               name != "Tests.PrivateHistory" and not audit and
                               not any(part in name for part in ("Adversarial", "Mutation", "Qualification")))
                if not test_helper and not (dependency_audits and audit):
                    if dependency_audits and caller not in seen:
                        # Follow generated private edges to a named audit without
                        # admitting intermediate qualification roots as targets.
                        seen.add(caller)
                        queue.append(caller)
                    continue
            reason[caller] = f"depends on {dep}"
            chosen.add(caller)
            seen.add(caller)
            queue.append(caller)

    closure = set()
    selected_clients = {}
    for path in sorted(chosen):
        ident = module_id(path)
        if path not in files:
            if path not in active:
                raise ValueError(f"configured client source missing: {path}")
            if ident and ident[0] in CLIENTS and ident[1] in client_modules(root, ident[0]):
                raise ValueError(f"removed client is still configured in {ident[0]}/lakefile.toml: {path}")
            plan.notes.add(f"removed {path}; check surviving dependents only")
            continue
        if ident is not None:
            package, module = ident
            if package in CLIENTS:
                if package not in selected_clients:
                    selected_clients[package] = client_modules(root, package)
                if module not in selected_clients[package]:
                    # Standalone clients are typechecked against the same built imports.
                    plan.add(("lean-script", path), reason[path])
                else:
                    plan.modules[package][module] = reason[path]
            else:
                plan.modules[package][module] = reason[path]
                if module == "Zcash":
                    plan.add(("umbrella",), f"ordinary public import boundary: {path}")
        elif path.endswith(".lean"):
            plan.add(("lean-script", path), reason[path])
        else:
            continue
        queue.append(path)
        while queue:
            current = queue.popleft()
            if current in closure:
                continue
            closure.add(current)
            plan.mathlib.update(graph.mathlib.get(current, ()))
            for dep in graph.imports.get(current, ()):
                if dep in graph.missing:
                    raise ValueError(f"{current} imports missing local module {graph.missing[dep]} ({dep})")
                queue.append(dep)
            if inputs := graph.embedded.get(current):
                if missing := {p for p in inputs if p not in files}:
                    raise ValueError(f"{current} embeds missing file(s): {', '.join(sorted(missing))}")
                if module_id(current):
                    plan.embedded[current] = inputs
        if any(t[:2] == ("lean-script", path) for t in plan.tasks):
            for dep in graph.imports[path]:
                if (key := module_id(dep)) is not None and key[0] == "lean":
                    plan.modules["lean"].setdefault(key[1], f"import of {path}")
    if not plan.tasks and not plan.modules and not plan.notes:
        raise ValueError("non-documentation changes did not select a check")
    return plan


def run(root: Path, args: list[str], cwd: str = ".", *, env: dict | None = None) -> None:
    print(f"+ ({cwd}) {shlex.join(args)}", flush=True)
    sp.run(args, cwd=root / cwd, env=env, check=True)


def _build_lean(root: Path, args: list[str], env: dict) -> None:
    print(f"+ (lean) {shlex.join(args)}", flush=True)
    # Lake replays diagnostics of unchanged dependencies on a cache hit.
    # Reject admitted proofs on both paths without making existing linter
    # suggestions in a transitive import fail every downstream build.
    from lean_diagnostics import LAKE_MESSAGE, category
    admitted = False
    with sp.Popen(args, cwd=root / "lean", env=env, stdout=sp.PIPE, stderr=sp.STDOUT,
                  text=True, errors="replace") as process:
        for line in process.stdout:
            print(line, end="", flush=True)
            if match := LAKE_MESSAGE.match(line):
                if match[1] == "warning" and category(match[5]) == "admitted-proof":
                    admitted = True
        if process.wait():
            raise sp.CalledProcessError(process.returncode, args)
    if admitted:
        raise ValueError("Lean build reported an admitted proof")


def build(root: Path, plan: Plan, *, fetch_mathlib: bool) -> None:
    if not plan.lean:
        return
    from public_consumer import local_dependency

    package = root / "lean"
    require_package(package)
    lake = selected_lake()
    env = os.environ | {"MATHLIB_NO_CACHE_ON_UPDATE": "1", "LAKE_ARTIFACT_CACHE": "false"}
    package_cache = package / ".lake/packages"
    if fetch_mathlib:
        cache = package_cache / "mathlib/.lake/build/lib/lean"
        absent = [m for m in sorted(plan.mathlib) if not (cache / (m.replace(".", "/") + ".olean")).is_file()]
        if absent:
            run(root, [lake, "exe", "cache", "get", *absent], "lean", env=env)
        elif not (package_cache / "mathlib").is_dir():
            # Even a core-only build needs the pinned workspace directories.
            run(root, [lake, "env", "lean", "--version"], "lean", env=env)
        else:
            print("Pinned dependency cache available for the selected Mathlib roots.", flush=True)
    # Lean 4.37's include_str elaborator does not register file dependencies
    # with Lake. Invalidate only the owning module's trace on an input change.
    stamps = {}
    for source, inputs in plan.embedded.items():
        directory, module = module_id(source)
        artifact = root / directory / ".lake/build/lib/lean" / module.replace(".", "/")
        digest = hashlib.sha256()
        for path in sorted(inputs):
            digest.update(os.fsencode(path) + b"\0" + hashlib.sha256((root / path).read_bytes()).digest())
        stamp = artifact.with_suffix(".dev-inputs")
        value = digest.hexdigest()
        if not stamp.is_file() or stamp.read_text() != value:
            artifact.with_suffix(".trace").unlink(missing_ok=True)
            stamps[stamp] = value
    for directory in sorted(plan.modules, key=lambda p: (p != "lean", p)):
        modules = plan.modules[directory]
        command = [lake, "--offline", "--no-ansi", "--fail-fast"]
        if directory != "lean":
            client = root / directory
            command += ["-d", "../" + directory]
            if not (client / "lake-manifest.json").exists():
                deps = client / ".lake/packages"
                if not deps.exists():
                    deps.parent.mkdir(parents=True, exist_ok=True)
                    deps.symlink_to(os.path.relpath(package_cache, deps.parent), target_is_directory=True)
                run(root, [*command, "--keep-toolchain", "update"], "lean", env=env)
            local_dependency(client, package)
        _build_lean(root, [*command, "build", *(f"+{m}:olean" for m in sorted(modules))], env)
    for stamp, value in stamps.items():
        stamp.parent.mkdir(parents=True, exist_ok=True)
        stamp.write_text(value)


def task_command(task: tuple[str, ...]) -> tuple[str, list[str]]:
    kind, *args = task
    py = [sys.executable, "-B"]
    lake = selected_lake()
    if kind == "unittest":
        path = Path(args[0])
        return ".", [*py, "-m", "unittest", "discover", "-s", str(path.parent), "-p", path.name]
    if kind == "test":
        return ".", [*py, *args]
    if kind == "syntax":
        return ".", [*py, "-c", "import sys, tokenize; p = sys.argv[1]; compile(tokenize.open(p).read(), p, 'exec')", *args]
    if kind == "json":
        return ".", [*py, "-c", "import json, sys; json.load(open(sys.argv[1], encoding='utf-8'))", *args]
    if kind == "shell":
        return ".", ["bash", "-n", *args]
    if kind == "config":
        return ".", [*py, "tools/zpoon.py", "config", "check"]
    if kind == "upgrade":
        return ".", [*py, "tools/upgrade_identities.py", "--lake", lake, "verify-lean"]
    if kind == "catalog":
        return ".", [*py, "-c", "from pathlib import Path; from tools import catalog; catalog.load(Path.cwd())"]
    if kind == "audit-imports":
        return ".", [*py, "tools/module_audits.py"]
    if kind == "umbrella":
        return "tools", [*py, "-c", "from pathlib import Path; from public_consumer import _check_ordinary_umbrella; "
                            "_check_ordinary_umbrella(Path('../lean').resolve())"]
    if kind == "lean-script":
        return "lean", [lake, "--offline", "env", "lean", "-DwarningAsError=true", "../" + args[0]]
    if kind == "cargo":
        return ".", list(task)
    raise ValueError(f"unknown focused task: {kind}")


def arguments(parser) -> None:
    parser.add_argument("--base", metavar="REV", help="compare directly with REV (default: merge base with the track's origin branch)")
    parser.add_argument("--path", action="append", metavar="PATH", help="explicitly restrict the changed paths for a focused rerun; repeatable")
    parser.add_argument("--plan", action="store_true", help="print the selection without running tools")
    parser.add_argument("--fetch-mathlib", action="store_true", help="provision missing locked Mathlib artifacts for selected imports")
    parser.add_argument("--dependency-audits", action="store_true", help="also build affected lifecycle, Action and selection dependency audits (integration only)")
    parser.add_argument("--github-output", action="store_true", help="write Lean, Cargo and Zebra setup decisions to GITHUB_OUTPUT")


def command(root: Path, args) -> int:
    try:
        base, paths = compare(root, args.base, args.path)
        plan = plan_changes(root, base, paths, dependency_audits=args.dependency_audits)
        heading = "Explicitly restricted comparison" if args.path else "Comparison"
        print(f"{heading}: {base}; {len(paths)} changed path(s)")
        for path in sorted(paths):
            print(f"  {path}")
        for directory, modules in sorted(plan.modules.items()):
            print(f"  Lake {directory}: {len(modules)} module target(s), olean only")
            grouped = defaultdict(list)
            for module, reason in sorted(modules.items()):
                grouped[reason].append(module)
            for reason, selected in grouped.items():
                print(f"    {', '.join(selected)} [{reason}]")
        for task, reason in plan.tasks.items():
            cwd, argv = task_command(task)
            print(f"  ({cwd}) {shlex.join(argv)} [{reason}]")
        for note in sorted(plan.notes):
            print(f"  Note: {note}")
        if not args.dependency_audits:
            print("  Named integration dependency audits are opt-in (--dependency-audits).")
        print(f"  Not selected: {DEFERRED}", flush=True)
        if args.github_output:
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
                for key in ("lean", "cargo", "zebra"):
                    print(f"{key}={str(getattr(plan, key)).lower()}", file=output)
        if not args.plan:
            build(root, plan, fetch_mathlib=args.fetch_mathlib)
            for task in plan.tasks:
                cwd, argv = task_command(task)
                env = os.environ | {"CARGO_TARGET_DIR": str(root / "target/zpoon-dev")} if task[0] == "cargo" else None
                run(root, argv, cwd, env=env)
    except (OSError, ValueError, sp.CalledProcessError) as error:
        print(f"focused checks failed: {error}", file=sys.stderr)
        return 1
    return 0
