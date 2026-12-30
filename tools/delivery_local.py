"""Join two native worker captures to selected build inputs and compare their semantic views."""

import hashlib
from pathlib import Path, PurePosixPath
import runpy
import shlex
import sys
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
from delivery_historical import architecture, linked, platform
from delivery_read import REVISION, decode, identity, load, require, selected_path

HOSTS = {"darwin-arm64": ("Darwin", "arm64", "macOS-"),
         "linux-x86_64": ("Linux", "x86_64", "Linux-")}
MACHINES = {"arm64": {"arm64", "aarch64"}, "x86_64": {"x86_64", "x86-64", "amd64"}}
MAIN_WORKERS = {"history": "redjubjub_history", "branch": "pedersen_branch"}
NU8_WORKERS = {"acceptance": "nu8_acceptance", "selection": "nu8_selection"}
BINARIES = dict(sha="sha256-batch", blake="blake2b256-batch", native="historical-canopy-reference",
                pq="bonsai-native", shielded="shielded-native")
PROVIDERS = {"hash": {"sha", "blake"}, "native": {"native"}, "pq": {"pq"}, "shielded": {"shielded"}}
RUST_PINS = {"rust-toolchain.toml", ".cargo/config.toml"}
ZEBRA_PINS = {"requirements/vendor-zebra.json", "crates/validation-core/Cargo.toml"}
PROVIDER_PINS = {
    "hash": ZEBRA_PINS | {"Cargo.toml", "Cargo.lock", "crates/zebra-oracle/Cargo.toml",
                         "crates/zebra-oracle/src/bin/sha256-batch.rs",
                         "crates/zebra-oracle/src/bin/blake2b256-batch.rs"},
    "native": ZEBRA_PINS | {"crates/offline-native/Cargo.toml", "crates/offline-native/Cargo.lock",
                           "crates/offline-native/src/historical/main.rs"},
    "pq": {"crates/bonsai-native/" + name for name in
           ("Cargo.toml", "Cargo.lock", "src/main.rs", "vendor/bonsai/Cargo.toml", "vendor/bonsai/src/lib.rs")},
    "shielded": {"crates/offline-native/src/historical/ironwood_recovery.rs"} |
                {"crates/shielded-native/" + name for name in ("Cargo.toml", "Cargo.lock", "src/main.rs",
                 "src/protocol.rs", "src/recovery.rs", "src/sapling.rs", "src/strict_json.rs", "src/types.rs")},
}


def keys(row, names, message):
    require(type(row) is dict and row.keys() == names, message)


def sha(value):
    return isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def seal(row, label):
    keys(row, {"bytes", "sha256"}, label + ": file identity fields")
    require(type(row["bytes"]) is int and row["bytes"] > 0 and sha(row["sha256"]), label + ": file identity")


def launch_path(value, name=None):
    require(isinstance(value, str), "non-string producer launch path")
    path = PurePosixPath(value)
    require(path.is_absolute() and path.as_posix() == value and ".." not in path.parts and
            not any(c in value for c in "\0\r\n") and (name is None or path.name == name),
            "different producer launch path: " + value)
    return path


def check_arch(description, host):
    require(" executable" in description and platform(description) == host["system"] and
            architecture(description) == architecture(host["arch"]), "different native host/executable architecture")


def provider_sources(root, delivery):
    source_ledgers = {}
    checked = {}

    def verify(track, blobs):
        if track not in source_ledgers:
            ledger = selected_path(root, f"assurance/{track}/source.json")
            require(identity(ledger) == delivery["sourceLedgers"][track], "different provider selected source ledger")
            source_ledgers[track] = load(ledger)
        selection = source_ledgers[track]
        require(blobs.keys() <= selection.keys(), "unselected provider build inputs")
        for name, blob in blobs.items():
            key = track, name
            if key not in checked:
                path = selected_path(root / "source" / track, name)
                size = path.stat().st_size
                git_blob = hashlib.sha1(b"blob %d\0" % size)
                content = hashlib.sha256()
                with path.open("rb") as stream:
                    while chunk := stream.read(128 * 1024):
                        git_blob.update(chunk)
                        content.update(chunk)
                require(selection[name] == dict(bytes=size, sha256=content.hexdigest()),
                        "different selected provider source: " + name)
                checked[key] = git_blob.hexdigest()
            require(checked[key] == blob, "different provider build input: " + name)

    return verify


def providers(builds, track, host, delivery, verify_sources):
    required = PROVIDERS.keys() if track == "nu8" else {"hash", "native"}
    keys(builds, required, "different native provider build roster")
    outputs = {}
    for group, build in builds.items():
        keys(build, {"track", "revision", "blobs", "outputs"}, group + ": native provider build fields")
        origin = build["track"]
        require(origin in delivery["revisions"] and (group in ("hash", "native") or origin == "nu8") and
                REVISION.fullmatch(build["revision"]), group + ": native provider source cut")
        blobs = build["blobs"]
        require(type(blobs) is dict and (RUST_PINS | PROVIDER_PINS[group]) <= blobs.keys(),
                group + ": missing pinned provider build inputs")
        verify_sources(origin, blobs)
        keys(build["outputs"], PROVIDERS[group], group + ": different native executable roster")
        for role, row in build["outputs"].items():
            keys(row, {"path", "bytes", "sha256", "architecture"}, role + ": native executable fields")
            seal({k: row[k] for k in ("bytes", "sha256")}, role)
            launch_path(row["path"], BINARIES[role])
            check_arch(row["architecture"], host)
            outputs[role] = row
    return outputs


def action_actors(run, outputs):
    actors = load(run / "identities.json")["actors"]
    keys(actors, MAIN_WORKERS.keys() | outputs.keys(), "different combined Action executable roster")
    for role, actor in actors.items():
        keys(actor, {"path", "sha256"}, role + ": Action launch identity fields")
        launch_path(actor["path"], (MAIN_WORKERS | BINARIES)[role])
        require(sha(actor["sha256"]), role + ": Action launch identity")
        if role in outputs:
            require(all(actor[key] == outputs[role][key] for key in actor),
                    role + ": Action invocation used a different native executable")
    # The producer's reader checks all three exact argv against these identities.
    return {role: actors[role] for role in MAIN_WORKERS}


def relay(log, launched, role, binary, local):
    text = log.read_text()
    require(text.startswith("#!/bin/sh\n"), "different NU8 provider relay interpreter")
    command = shlex.split(text.removeprefix("#!/bin/sh\n"))
    require(len(command) == 10 + local, "different NU8 provider relay argument count")
    exec_, python, *args, expansion = command
    launch_path(python)
    script = launch_path(args[3], "nu8_local_sapling_provider.py")
    require(script.parent.name == "tools" and exec_ == "exec" and expansion == "$@" and
            args == ["-I", "-S", "-B", str(script), role, binary, str(launched.with_name("providers.jsonl")),
                     *(["--refuse"] if local else [])] and
            text == "#!/bin/sh\nexec " + shlex.join([python, *args]) + ' "$@"\n',
            "different NU8 provider relay: " + role)
    return script


def nu8_actors(packet, run, source, reader, host, outputs):
    inputs = packet / "inputs"
    pins = {role: {k: row[k] for k in ("bytes", "sha256")} for role, row in outputs.items()}
    lock = identity(selected_path(source, reader["LOCK"]))["sha256"]
    workers = {}
    claimed = {}
    origins = set()
    setups = set()
    scripts = set()
    for lane, (role, mode, options) in reader["MODES"].items():
        folder = run / lane
        launch = load(folder / "launch.json")
        invocation = "commands" if lane == "stop" else "argv"
        keys(launch, {"platform", "arch", invocation, "actors", "sources", "inputs"}, lane + ": NU8 launch fields")
        require(launch["platform"] == host["system"] and launch["arch"] == host["arch"],
                lane + ": different NU8 launch host")
        actors = launch["actors"]
        if lane == "stop":
            # This is the deployment capability reporter, not a worker session.
            keys(actors, {role}, "different deployment actor roster")
            same_worker = workers[role]
            require(actors[role] == claimed[role], "different deployment actor")
            for height, command in zip((599, 600, 601), launch["commands"], strict=True):
                profile = launch_path(command["argv"][2], "stopped-profile.json")
                require(profile.parent.name == "legacy" and profile.parent.parent in setups and
                        command == {"argv": [same_worker["path"], "--deployment", str(profile), str(height)], "exit": 0},
                        "different deployment-profile invocation")
            continue
        require(type(actors) is dict and (outputs.keys() | {role}) <= actors.keys() <=
                (outputs.keys() | NU8_WORKERS.keys()),
                lane + ": different NU8 launch executable roster")
        for name, stamp in actors.items():
            seal(stamp, lane + ": " + name)
            if name in pins:
                require(stamp == pins[name], lane + ": different executable: " + name)
            else:
                require(stamp == claimed.setdefault(name, stamp), lane + ": different worker identity: " + name)
        flags = [*options, *reader["FLAGS"][mode]]
        if role == "acceptance":
            flags.append("--legacy-h600")
        _, startup = reader["launch_inputs"](inputs, lane)
        argv = launch["argv"]
        end_flags = 1 + len(flags)
        end_inputs = end_flags + len(startup)
        require(type(argv) is list and len(argv) == end_inputs + 7 + (role == "selection"),
                lane + ": different NU8 launch argument count")
        executable = launch_path(argv[0], NU8_WORKERS[role])
        actor = actors[role] | {"path": str(executable)}
        require(workers.setdefault(role, actor) == actor, lane + ": different launched worker")
        paths = argv[end_flags:end_inputs]
        for path, expected in zip(paths, startup, strict=True):
            relative = expected.relative_to(inputs)
            path = launch_path(path)
            require(path.parts[-len(relative.parts):] == relative.parts, lane + ": different launched input")
            setups.add(path.parents[len(relative.parts) - 1])
        tail = argv[end_inputs:]
        history, shielded = (launch_path(tail[i], "relay-" + name)
                             for i, name in ((2, "historical"), (6, "shielded")))
        require(history.parent == shielded.parent and history.parent.name == lane,
                lane + ": different provider relay folder")
        origins.add(history.parent.parent)
        expected = [str(executable), *flags, *paths, outputs["sha"]["path"], outputs["blake"]["path"], str(history),
                    outputs["pq"]["path"], pins["pq"]["sha256"], lock, str(shielded)]
        if role == "selection":
            expected.append("505")
        require(argv == expected, lane + ": different NU8 provider/worker invocation")
        for name, path, provider in (("historical", history, "native"), ("shielded", shielded, "shielded")):
            scripts.add(relay(selected_path(folder, path.name), path, name, outputs[provider]["path"], mode == "local"))
    require(workers.keys() == NU8_WORKERS.keys() and len(origins) == len(setups) == len(scripts) == 1,
            "inconsistent NU8 worker, input or relay paths")
    return workers


def batch_transcripts(run, modes):
    records = {}
    for lane in ("conditional", "audit"):
        cap, width, quota = map(int, modes[lane][2][-3:])
        path = selected_path(run, f"{lane}/replies.jsonl")
        size = 0
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            for line in stream:
                size += len(line)
                digest.update(line)
                reply = decode(line)
                report = reply["batch"]
                require((report["session"], report["mode"], report["entropy"], report["cap"], report["width"], report["quota"]) ==
                        (reply["session"], lane, "os-after-freeze", cap, width, quota),
                        lane + ": different owned production batch ledger")
        require(size > 0, lane + ": missing production batch transcript")
        records[lane] = dict(bytes=size, sha256=digest.hexdigest())
    return records


def _clean_origin(log, build, targets, pins, modules):
    """Upstream caches are allowed; every project module and object must be built here."""
    header, *events = log.splitlines()
    stamp = decode(header)
    info = build["build"]
    env = stamp["env"]
    require(stamp["before"] == [] and stamp["seeded"] == ["packages"] and stamp["packages"] == pins,
            "clean worker: only pinned upstream packages may be seeded")
    require(env.keys() <= {"HOME", "PATH", "TMPDIR", "LEAN_NUM_THREADS", "LAKE_ARTIFACT_CACHE",
                           "GIT_CONFIG_GLOBAL", "GIT_CONFIG_NOSYSTEM", "LC_ALL"} and
            env["LAKE_ARTIFACT_CACHE"] == "false" and env["LEAN_NUM_THREADS"] == info["env"]["LEAN_NUM_THREADS"],
            "clean worker: inherited Lean paths or artifact cache")
    require(stamp["revision"] == build["revision"] and stamp["host"] == info["host"] and
            stamp["cwd"] == info["cwd"] and stamp["exit"] == 0 and sha(stamp["logSha256"]) and
            0 < stamp["startedNs"] < stamp["finishedNs"] and stamp["argv"] == info["argv"] ==
            ["lake", "--offline", "--no-ansi", "--fail-fast", "--verbose", "build", *targets],
            "clean worker: different invocation")
    expected = modules | {mod + ":c.o" for mod in modules} | {build["target"] + ":exe"}
    for event in events:
        _, separator, task = event.partition("] ")
        if not separator:
            continue
        action, name, *_ = task.split()
        if name in expected:
            require(action == "Built", "clean worker: reused project output: " + name)
            expected.remove(name)
    require(not expected, "clean worker: missing project build events: " + repr(sorted(expected)[:3]))
    return stamp["logSha256"]


def _clean_worker(folder, source, actor, runtime, targets, pins):
    original = load(actor / "build.json")
    target = original["target"]
    fresh = selected_path(folder, "clean/" + target, directory=True)
    build = load(selected_path(fresh, "build.json"))
    info = build["build"]
    require(build["inputs"] == original["inputs"] and build["toolchain"] == original["toolchain"] and
            all(info[k] == original["build"][k] for k in ("host", "module", "linker")),
            "clean worker: different source, compiler, host or entry point")
    # The original launch and this rebuild must name byte-identical executables.
    checked = linked(fresh, source, {"actor": runtime}, identity, lanes=(), target=target)
    observed = load(selected_path(fresh, "link/link-inputs.json"))
    issued = load(actor / "link/link-inputs.json")
    modules = {mod for mod, row in observed.items() if not row["source"].startswith("lean/.lake/packages/")}
    # Diagnostic paths can change serialized Lean environments. Compare
    # the inputs to native execution, not checkout-dependent .olean bytes.
    require(issued.keys() == observed.keys() and
            all(issued[mod][key] == observed[mod][key] for mod in modules
                for key in ("source", "sha256", "c", "object")),
            "clean worker: different first-party link inputs")
    environments = {}
    for mod in modules:
        left, right = issued[mod]["groups"], observed[mod]["groups"]
        require(left.keys() == right.keys() and ".olean" in left, "clean worker: different Lean artifact roster")
        different = sorted(key for key in left if left[key] != right[key])
        if different:
            require(set(different) <= {".olean", ".olean.private", ".olean.server"},
                    "clean worker: different compiler IR")
            environments[mod] = different
    log = selected_path(fresh, "link/link.log").read_text(encoding="utf-8")
    full = _clean_origin(log, build, targets, pins, modules)
    return dict(revision=checked["revision"], build=checked["identity"], logSha256=full, modules=len(modules),
                environmentDifferences=environments)


def check(root, packet, source):
    root = Path(root).resolve()
    packet, source = root / packet, root / source
    track = source.name
    require(source == root / "source" / track and track in ("main", "nu8"), "unselected worker source track")
    delivery = load(root / "DELIVERY.json")
    require(track in delivery["revisions"], "missing selected worker revision")
    require({p.name for p in packet.iterdir() if p.is_dir()} == HOSTS.keys() | ({"inputs"} if track == "nu8" else set()),
            "different paired native host roster")
    nu8 = track == "nu8"
    semantic = runpy.run_path(str(selected_path(source, "tools/" +
                    ("nu8_local_sapling_cases.py" if nu8 else "ironwood_local_controls.py"))))
    targets = NU8_WORKERS if nu8 else MAIN_WORKERS
    pins = {row["name"]: row["rev"] for row in load(selected_path(source, "lean/lake-manifest.json"))["packages"]}
    with selected_path(source, "lean/lakefile.toml").open("rb") as stream:
        modules = {r["name"]: r["root"] for r in tomllib.load(stream)["lean_exe"] if r["name"] in targets.values()}
    launch_names = ({f"{name}/launch.json" for name in semantic["MODES"]} if nu8 else
                    {"identities.json", "native/argv.json", "history/argv.json", "branch/argv.json"})
    verify_sources = provider_sources(root, delivery)
    reports = {}
    view = None
    for label, (system, arch, prefix) in HOSTS.items():
        folder = selected_path(packet, label, directory=True)
        ledger = selected_path(folder, "providers.json")
        record = load(ledger)
        keys(record, {"host", "builds", "launches"}, label + ": native ledger fields")
        host = record["host"]
        keys(host, {"system", "arch", "identity"}, label + ": host identity fields")
        require(host["system"] == system and host["arch"] in MACHINES[arch] and
                host["identity"].startswith(prefix) and architecture(host["identity"]) == arch,
                label + ": different producer host")
        run = selected_path(folder, "run", directory=True)
        if nu8:
            require({p.name for p in run.iterdir() if p.is_dir()} == semantic["MODES"].keys(),
                    label + ": incomplete NU8 native lane roster")
        keys(record["launches"], launch_names, label + ": different launch inventory")
        for name, stamp in record["launches"].items():
            require(identity(selected_path(run, name)) == stamp, label + ": different launch record: " + name)
        outputs = providers(record["builds"], track, host, delivery, verify_sources)
        actors = nu8_actors(packet, run, source, semantic, host, outputs) if nu8 else action_actors(run, outputs)
        builds = selected_path(folder, "actors", directory=True)
        require({p.name for p in builds.iterdir()} == set(targets.values()), label + ": different linked worker roster")
        worker_builds = {}
        for role, target in targets.items():
            actor = selected_path(builds, target, directory=True)
            for name in ("link-inputs.json", "link.log", f"{target}.rsp", f"{target}.trace"):
                selected_path(actor, "link/" + name)
            info = load(selected_path(actor, "build.json"))["build"]
            require(info["host"] == host["identity"] and info["module"] == modules[target],
                    label + ": different selected worker build host or entry point: " + target)
            check_arch(info["architecture"], host)
            worker_builds[role] = linked(actor, source, {"actor": actors[role]}, identity, lanes=(), target=target)
            worker_builds[role]["clean"] = _clean_worker(folder, source, actor, actors[role], targets.values(), pins)
        first = packet / "inputs" if nu8 else root
        observed = semantic["check"](first, run, source)
        if view is None:
            view = observed
        else:
            require(view == observed, "complete worker semantic views differ across native hosts: " +
                    ", ".join(name for name in sorted(view.keys() | observed.keys()) if view.get(name) != observed.get(name)))
        reports[label] = dict(host=host, ledger=identity(ledger), workers=worker_builds, providers=outputs,
                              providerSources={k: dict(track=b["track"], revision=b["revision"],
                                  selectedRevision=delivery["revisions"][b["track"]]) for k, b in record["builds"].items()})
        if nu8:
            reports[label]["batchTranscripts"] = batch_transcripts(run, semantic["MODES"])
        else:
            # The historical replay checks the complete on-disk observation.
            reports[label]["observed"] = identity(selected_path(run, "observed.json"))
    darwin, linux = (reports[label] for label in HOSTS)
    for roster in ("workers", "providers"):
        first, second = darwin[roster], linux[roster]
        for role in first:
            a, b = (first[role], second[role]) if roster == "providers" else (first[role]["actor"], second[role]["actor"])
            require(a["sha256"] != b["sha256"], "same executable claimed on both native hosts: " + role)
    if not nu8:
        # Compare full decoded states above, then reference the sealed copies
        # instead of embedding the multi-megabyte histories in the role index.
        for field in ("historical", "branch", "branchTrace"):
            del view[field]
    return dict(hosts=reports, semantic=view)
