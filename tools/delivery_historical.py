"""Read the synchronized historical join-split checkpoint and its actual build inputs."""

import hashlib
import json
from pathlib import Path
import re
import runpy
import shlex
import sys

TARGET = "redjubjub_history"
LINK_CONTROL = {"lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain", "toolchains.lock.toml",
                "tools/LeanArtifactHashes.lean", "tools/JoinSplitLocal.lean"}
# Original capture helper; the amended selected source is the reader, not the producer.
CAPTURE_READER = {"bytes": 37495, "sha256": "34a1a178cd9aa0ec95f4011c6293f29508c164f5f53c8f15e52dd6ebb172c6cf"}
PROVIDER_INPUTS = {"Cargo.toml", "Cargo.lock", "rust-toolchain.toml",
                   "crates/offline-native/Cargo.toml", "crates/offline-native/Cargo.lock",
                   "crates/offline-native/src/historical/main.rs", "crates/validation-core/Cargo.toml",
                   "crates/zebra-oracle/Cargo.toml", "crates/zebra-oracle/src/bin/sha256-batch.rs",
                   "crates/zebra-oracle/src/bin/blake2b256-batch.rs"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(items):
    result = {}
    for key, value in items:
        require(key not in result, "duplicate checkpoint inventory entry: " + key)
        result[key] = value
    return result


def load(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def source_path(source, name):
    path = source / name
    require(not Path(name).is_absolute() and path.resolve() == path and path.is_file(),
            "missing or indirect historical source: " + name)
    return path


def architecture(value):
    if re.search(r"\b(?:arm64|aarch64)\b", value):
        return "arm64"
    if re.search(r"\b(?:x86[-_]64|amd64)\b", value):
        return "x86_64"
    raise ValueError("unsupported historical build architecture: " + value)


def platform(name):
    if name.startswith("Mach-O "):
        return "Darwin"
    if name.startswith("ELF "):
        return "Linux"
    raise ValueError("unrecognized historical executable format: " + name)


def linked(packet, source, runtime, identity, *, lanes=("primitive", "legacy", "modern"), target=TARGET,
           producer_files=None):
    build = load(packet / "build.json")
    info = build["build"]
    # A caller retaining a distinct proof-only predecessor must bind it to
    # the selected source before using its exact bytes to check the link.
    producer_files = producer_files or {}
    require(build["target"] == target and re.fullmatch(r"[0-9a-f]{40}", build["revision"]) and
            build["sha256"] == runtime["actor"]["sha256"] and info["exit"] == 0,
            "historical actor build/source identity")
    require("4.37.1" in build["toolchain"] and "6be762c4573d467cf3159beda61a8e74cc269a36" in build["toolchain"],
            "historical compiler identity")
    members = {"link-inputs.json", "link.log", f"{target}.rsp", f"{target}.trace"}
    require(info["evidence"].keys() == members, "link evidence membership: " + target)
    link = packet / "link"
    for name in members:
        require(identity(link / name) == info["evidence"][name], "link observation: " + name)
    trace = load(link / f"{target}.trace")
    trace_inputs = unique(trace["inputs"])
    command = shlex.split(trace["log"][0]["message"])
    require(trace["synthetic"] is False and command == info["linkCommand"] and
            Path(command[-2]).name == target and Path(command[-1].removeprefix("@")).name == f"{target}.rsp",
            "historical link command identity")
    link_info = unique(trace_inputs[info["module"] + ":linkInfo"])
    objects = unique(link_info["Module.moreLinkObjs"])
    rsp = shlex.split((link / f"{target}.rsp").read_text())
    require(rsp[:len(objects)] == list(objects), "historical link response membership or order")
    modules = set()
    for name in objects:
        _, separator, member = name.rpartition("/.lake/build/ir/")
        require(separator and member.endswith(".c.o.export"), "unsupported historical link input: " + name)
        module = member.removesuffix(".c.o.export").replace("/", ".")
        require(module not in modules, "duplicate historical object module: " + module)
        modules.add(module)
    links = load(link / "link-inputs.json")
    require(links.keys() == modules and len(links) == info["objects"] and info["module"] in links,
            "historical link module membership")
    first_party = {row["source"] for row in links.values() if not row["source"].startswith("lean/.lake/packages/")}
    require(build["inputs"].keys() == first_party | LINK_CONTROL, "historical actor source membership")
    require(producer_files.keys() <= first_party, "unlinked producer source")
    for name, seal in build["inputs"].items():
        require(identity(source_path(producer_files.get(name, source), name)) == seal,
                "historical actor source identity: " + name)
    for module, row in links.items():
        name = row["source"]
        require(name.endswith("/" + module.replace(".", "/") + ".lean"), "displaced historical module source: " + module)
        if name in first_party:
            require(row["sha256"] == build["inputs"][name]["sha256"], "linked historical module: " + module)
    os = platform(info["architecture"])
    arch = architecture(info["architecture"])
    for lane in lanes:
        launch = load(packet / lane / "launch.json")
        require(launch["os"] == os and architecture(launch["arch"]) == arch,
                "historical launch/build platform mismatch: " + lane)
    return dict(revision=build["revision"], architecture=info["architecture"], toolchain=build["toolchain"],
                identity=identity(packet / "build.json"), actor=runtime["actor"])


def providers(root, packet, lane_source, runtime, actor, identity, names):
    folder = packet / "providers"
    build_info = (folder / "build-info").read_text().splitlines()
    supplied = load(folder / "providers.json")
    track = supplied.get("track", lane_source.name)
    require(track in ("main", "nu8"), "invalid historical provider source track")
    source = root / "source" / track
    revision = load(root / "DELIVERY.json")["revisions"][track]
    require(re.fullmatch(r"[0-9a-f]{40}", revision), "invalid historical provider selected source revision")
    source_ledger = root / "assurance" / track / "source.json"
    blobs = supplied["blobs"]
    require(re.fullmatch(r"[0-9a-f]{40}", supplied["revision"]) and supplied["revision"] == build_info[0],
            "historical provider build cut")
    selected = load(source_ledger)
    require(PROVIDER_INPUTS <= blobs.keys() <= selected.keys(), "missing historical provider build source")
    for name, expected in blobs.items():
        path = source_path(source, name)
        size = path.stat().st_size
        git_blob = hashlib.sha1(b"blob %d\0" % size)
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            while chunk := stream.read(128 * 1024):
                git_blob.update(chunk)
                digest.update(chunk)
        require(git_blob.hexdigest() == expected and selected[name] == dict(bytes=size, sha256=digest.hexdigest()),
                "historical provider source identity: " + name)
    pins = unique((name, sha) for sha, name in (line.split("  ", 1) for line in
                  (folder / "SHA256SUMS").read_text().splitlines()))
    architectures = unique((name, arch.strip()) for name, arch in (line.split(":", 1) for line in
                           (folder / "architectures").read_text().splitlines()))
    require(pins.keys() == architectures.keys() and runtime["providers"].keys() == names.keys(),
            "historical provider inventory")
    by_name = unique((Path(name).name, name) for name in pins)
    routes = {slot: by_name[filename] for slot, filename in names.items()}
    for slot, name in routes.items():
        route = Path(name)
        require(not route.is_absolute() and ".." not in route.parts and name == route.as_posix(),
                "nonportable historical provider route: " + name)
        seal = runtime["providers"][slot]
        native, worker = architectures[name], actor["architecture"]
        require(pins[name] == seal["sha256"] and platform(native) == platform(worker) and
                architecture(native) == architecture(worker), "historical provider identity: " + name)
    return dict(revision=supplied["revision"], track=track, sourceRevision=revision,
                sourceLedger=identity(source_ledger), source=identity(folder / "providers.json"),
                architectures={slot: architectures[name] for slot, name in routes.items()},
                executables=runtime["providers"]), routes


def comparisons(packet, source, identity):
    directory = source / "crates/historical-native/eras"
    expected = {p.name for p in directory.iterdir() if p.is_file()}
    actors = {}
    for lane in ("legacy", "modern"):
        folder = packet / "linux" / lane
        build = load(folder / "build.json")
        launch = load(folder / "launch.json")
        require(launch["build"] == identity(folder / "build.json") and
                all(launch[key] == build[key] for key in ("executable", "sourcePin", "firstPartyCommit")) and
                launch["platform"] == "Linux" and launch["architecture"] == "x86_64",
                "historical comparison worker/build identity: " + lane)
        files = build["firstPartyFiles"]
        require(files.keys() == expected and {"Makefile", f"{lane}_era_adapter.cpp"} <= files.keys(),
                "historical comparison source membership: " + lane)
        for name, seal in files.items():
            require(identity(source_path(directory, name)) == seal, "historical comparison source identity: " + name)
        actors[lane] = dict(revision=build["firstPartyCommit"], sdk=build["sourcePin"],
                            architecture=launch["architecture"], build=launch["build"], executable=launch["executable"])
    return actors


def check(root, packet, source):
    original_tools = source / "tools"
    # The semantic checker is loaded only from authenticated selected source.
    # Its copied reader closure is also part of the portable historical packet.
    sys.path.insert(0, str(original_tools))
    semantic = runpy.run_path(str(original_tools / "joinsplit_local.py"))
    identity = semantic["identity"]
    names = {path.name for path in (packet / "tools").iterdir()}
    require(names == set(semantic["TOOLS"]), "historical reader helper membership")
    for name in semantic["TOOLS"]:
        expected = CAPTURE_READER if name == "joinsplit_local.py" else identity(original_tools / name)
        require(identity(packet / "tools" / name) == expected, "historical reader helper identity: " + name)
    runtime = load(packet / "runtime.json")
    actor = linked(packet, source, runtime, identity)
    provider, routes = providers(root, packet, source, runtime, actor, identity, semantic["PROVIDER_NAMES"])
    comparison = comparisons(packet, source, identity)
    observation = semantic["check"](packet, provider_paths=routes)
    return dict(actor=actor, providers=provider, comparisons=comparison, history=observation)
