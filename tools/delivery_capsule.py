#!/usr/bin/env python3
"""Issue or reconsume explicitly selected offline Python reader closures."""
import argparse
from contextlib import nullcontext
import gzip
import hashlib
import io
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import tempfile
import unicodedata

BLOCK = 128 * 1024
META = 4_000_000
MAX_FILES = 32_000
# This bounds inspection of nested, individually opaque packets, not delivery
# size. Top-level extraction is bounded by the authenticated member lengths.
MAX_NESTED_EXPANSION = 8_000_000_000
ROLE_ORDER = ("01", "02", "03", "04", "main", "nu8")
PAIR_ROLES = frozenset(ROLE_ORDER)
TRACKS = ("main", "nu8")
CONSUMER_REVISIONS = ("revision", "audit", "campaign", "clientRevision")
CONSUMER_DIGESTS = ("contract", "selection")
SCHEMA = "zpoon.offline-delivery.v2"
OBJECT_SCHEMA = "zpoon.offline-delivery.v3"
APPROVED_BASE = "cb9dbaa79be9e7ca5c601a35f38e2655bbb76a9ce9da4feea60faf32e9df7a7f"
HEX = re.compile(r"[0-9a-f]{64}\Z")
REVISION = re.compile(r"[0-9a-f]{40}\Z")
LABEL = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]*\Z")
NATIVE = (b"\x7fELF", b"MZ", b"!<arch>\n", b"!<thin>\n", b"\xfe\xed\xfa\xce",
          b"\xce\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe",
          b"\xbe\xba\xfe\xca", b"\xca\xfe\xba\xbf", b"\xbf\xba\xfe\xca")
XZ = b"\xfd7zXZ\x00"
GZIP = b"\x1f\x8b\x08"
OPAQUE = (b"\x1f\x8b", b"PK\x03\x04", b"BZh", b"7z\xbc\xaf\x27\x1c")
BASELINE_DELIVERY = "751cae52ea88bf36d061a4f99e05b39f032cb406d6796bf59740909500fe670f"
BASELINE_DISPATCHER = "e7592fc62e373252083fc760642ad57eb57bd39c91916bcd28e7ce1619cb4b9f"
SOURCE_DATA = {
    "atlas/source/zcash-zips-source/protocol/incremental_merkle.odg":
        "76a48e76ad4022f4ab2cf1441d4d2ba4e6006593d7bc96eb4ba86de5baf1d525",
    "fixtures/historical/note-tree-traces.json.gz":
        "b0ee58c8c67a0f38e7c7443d72c3e1e33814473f375be1d0c55ebf5b61e398a4",
}


class Failure(ValueError):
    def __init__(self, status, message):
        super().__init__(message)
        self.status = status


def require(condition, message, status="integrity"):
    if not condition:
        raise Failure(status, message)


def integer(value, lo, hi):
    return type(value) is int and lo <= value <= hi


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def reject_constant(token):
    raise ValueError("nonfinite JSON value: " + token)


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique, parse_constant=reject_constant)


def encoded(data):
    return (json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def safe(name):
    require(isinstance(name, str) and name.isascii() and len(name) <= 255 and
            not any(c in name for c in "\\:\x00\r\n") and
            all(p not in ("", ".", "..", ".DS_Store", "__pycache__", "__MACOSX") and not p.startswith("._")
                for p in name.split("/")), "unsafe member: " + repr(name))
    return name


def regular(path):
    try:
        st = path.lstat()
    except FileNotFoundError as problem:
        raise Failure("blocked", "missing dependency: " + str(path)) from problem
    require(stat.S_ISREG(st.st_mode) and path.resolve() == path and st.st_nlink == 1,
            "indirect dependency: " + str(path))
    return st.st_size


def read_metadata(path):
    require(regular(path) <= META, "metadata limit: " + str(path))
    return path.read_bytes()


def seal(path):
    return {"bytes": regular(path), "sha256": digest(path)}


def validate_seal(record, limit=None):
    require(type(record) is dict and set(record) == {"bytes", "sha256"} and
            type(record["bytes"]) is int and record["bytes"] >= 0 and
            (limit is None or record["bytes"] <= limit) and hash_id(record["sha256"]), "invalid seal")


def same(path, record):
    require(regular(path) == record["bytes"], "size mismatch: " + path.name)
    require(digest(path) == record["sha256"], "digest mismatch: " + path.name)


class LimitedXz(io.RawIOBase):
    """Bound the decoder dictionary and the expanded stream before tar interprets it."""

    def __init__(self, stream, limit):
        self.stream = stream
        self.decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=128 * 1024 * 1024)
        self.remaining = limit

    def readable(self):
        return True

    def readinto(self, target):
        while not self.decoder.eof:
            incoming = self.stream.read(BLOCK) if self.decoder.needs_input else b""
            require(incoming or not self.decoder.needs_input, "truncated xz stream")
            value = self.decoder.decompress(incoming, min(len(target), self.remaining + 1))
            self.remaining -= len(value)
            require(self.remaining >= 0, "expanded stream limit")
            if value:
                target[:len(value)] = value
                return len(value)
        require(not self.decoder.unused_data and not self.stream.read(1), "trailing xz data")
        return 0


class ScanHeader(tarfile.TarInfo):
    @classmethod
    def frombuf(cls, buf, *args):
        member = super().frombuf(buf, *args)
        require(member.type != tarfile.GNUTYPE_SPARSE, "sparse tar member")
        if member.type in (tarfile.XHDTYPE, tarfile.XGLTYPE, tarfile.GNUTYPE_LONGNAME, tarfile.GNUTYPE_LONGLINK):
            require(0 <= member.size <= META, "oversize tar metadata")
        return member


class RegularHeader(tarfile.TarInfo):
    @classmethod
    def frombuf(cls, buf, *args):
        member = super().frombuf(buf, *args)
        require(member.type in (tarfile.REGTYPE, tarfile.AREGTYPE) and not member.linkname and member.size >= 0,
                "non-regular transport member: " + member.name)
        return member


class LimitedGzip(io.RawIOBase):
    def __init__(self, stream, limit):
        self.stream = gzip.GzipFile(fileobj=stream, mode="rb")
        self.remaining = limit

    def readable(self):
        return True

    def readinto(self, target):
        value = self.stream.read(min(len(target), self.remaining + 1))
        self.remaining -= len(value)
        require(self.remaining >= 0, "expanded gzip stream limit")
        target[:len(value)] = value
        return len(value)


DARWIN_SETUP = "evidence/sapling-ceremony/darwin-arm64/sapling-setup"


def inspect_head(head, name, *, linux=False, darwin=False):
    if head.startswith(NATIVE):
        # Read native actors as data only. The setup lane also retains its
        # arm64 executable; this does not admit arbitrary Mach-O files.
        elf = (linux and len(head) >= 64 and head[:7] == b"\x7fELF\x02\x01\x01" and
               head[16:18] in (b"\x02\x00", b"\x03\x00") and head[18:20] == b"\x3e\x00" and
               head[24:32] != b"\0" * 8)
        macho = (darwin and len(head) >= 32 and head[:8] == b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01"
                 and head[12:16] == b"\x02\x00\x00\x00")
        require(elf or macho, "native executable or object: " + name)
    require(not name.endswith((".pyc", ".pyo", ".so", ".dylib", ".pyd")),
            "precompiled import: " + name)


def headers(raw):
    """Read USTAR framing without seeking or interpreting PAX metadata."""
    zeros = b"\0" * tarfile.BLOCKSIZE
    while True:
        header = raw.read(tarfile.BLOCKSIZE)
        require(len(header) == tarfile.BLOCKSIZE, "truncated tar header")
        if header == zeros:
            require(raw.read(tarfile.BLOCKSIZE) == zeros, "truncated tar terminator")
            while chunk := raw.read(BLOCK):
                require(not any(chunk), "trailing tar data")
            return
        member = RegularHeader.frombuf(header, "utf-8", "strict")
        yield member
        padding = -member.size % tarfile.BLOCKSIZE
        require(raw.read(padding) == zeros[:padding], "nonzero tar padding")


def extract(path, destination, files, *, linux_objects=frozenset(), darwin_setup=None):
    # A two-block terminator can cross into a new record even when all
    # regular members fit in the preceding one.
    block = tarfile.BLOCKSIZE
    framed = 2 * block + sum(block + f["bytes"] + (-f["bytes"] % block) for f in files.values())
    limit = framed + (-framed % tarfile.RECORDSIZE)
    pending = set(files)
    with path.open("rb") as compressed, io.BufferedReader(LimitedXz(compressed, limit)) as raw:
        for member in headers(raw):
            name = safe(member.name)
            require(name in pending, "undeclared or duplicate member: " + name)
            record = files[name]
            require(member.size == record["bytes"], "member size: " + name)
            target = destination / name
            target.parent.mkdir(parents=True, exist_ok=True)
            member_hash = hashlib.sha256()
            with target.open("xb") as out:
                remaining = member.size
                first = True
                while remaining:
                    chunk = raw.read(min(BLOCK, remaining))
                    require(chunk, "truncated member: " + name)
                    if first:
                        inspect_head(chunk, name, linux=name in linux_objects, darwin=name == darwin_setup)
                        first = False
                    remaining -= len(chunk)
                    member_hash.update(chunk)
                    out.write(chunk)
            require(member_hash.hexdigest() == record["sha256"], "member digest: " + name)
            pending.remove(name)
        require(not pending, "missing archive members: " + ", ".join(sorted(pending)), "blocked")


def dispatcher_step(role, steps):
    """The detached plan selects bytes and observations, not the role program."""
    require(type(steps) is list and len(steps) == 1 and type(steps[0]) is dict,
            "noncanonical role dispatcher: " + role)
    step = steps[0]
    require(set(step) <= {"script", "args", "cwd", "expect", "seconds"} and
            step.get("script") == "read_roles.py" and step.get("args") == [role] and
            step.get("cwd", "root") == "root" and integer(step.get("seconds", 420), 1, 900) and
            ("expect" not in step or type(step["expect"]) is dict),
            "noncanonical role dispatcher: " + role)


def consumer_expectations(consumers):
    require(type(consumers) is dict and set(consumers) == set(TRACKS), "incomplete index consumer roster")
    fields = {"track", "currentClient", *CONSUMER_REVISIONS, *CONSUMER_DIGESTS}
    for track, row in consumers.items():
        client = row.get("currentClient") if type(row) is dict else None
        require(type(row) is dict and row.keys() == fields and row["track"] == track and
                all(type(row[key]) is str and REVISION.fullmatch(row[key]) for key in CONSUMER_REVISIONS) and
                all(type(row[key]) is str and HEX.fullmatch(row[key]) for key in CONSUMER_DIGESTS) and
                type(client) is dict and client.keys() == {"path", "sha256"} and
                client["path"] == "observed/clients.json" and type(client["sha256"]) is str and
                HEX.fullmatch(client["sha256"]), "invalid index consumer identity: " + track)
    return {**{track: {"consumer": consumers[track]} for track in TRACKS}, "01": {"consumers": consumers}}


def check_consumer_index(index, groups, routes):
    if "originalDelivery" in index:
        # The independent predecessor predates the final consumer projection.
        original = index["originalDelivery"]
        common = groups.get("common", {})
        files = common.get("files", {})
        require(original == dict(archive="common", manifest="SHA256SUMS", sha256=BASELINE_DELIVERY, members=167)
                and "consumers" not in index and not common.get("mount")
                and files.get("SHA256SUMS", {}).get("sha256") == BASELINE_DELIVERY
                and files.get("read_roles.py", {}).get("sha256") == BASELINE_DISPATCHER
                and all("common" in route["archives"] for route in routes.values()), "wrong original delivery manifest")
        consumers = index["consumer"]
        require(consumers.keys() == set(TRACKS) and
                all(REVISION.fullmatch(source) for source in consumers.values()), "different baseline consumer roster")
        expectations = {track: dict(track=track, source=source) for track, source in consumers.items()}
    else:
        require("consumer" not in index, "legacy consumer metadata in final selection")
        expectations = consumer_expectations(index.get("consumers"))
    for role, expected in expectations.items():
        require(role not in routes or routes[role]["steps"][0].get("expect") == expected,
                "index consumer expectation: " + role)


def inventory(index):
    groups, routes = index["archives"], index["routes"]
    require(type(groups) is dict and len(groups) <= 128 and type(routes) is dict and len(routes) <= 64,
            "manifest extent")
    declared = set()
    names = set()
    for label, group in groups.items():
        require(LABEL.fullmatch(label), "invalid archive label: " + label)
        mount = safe(group["mount"]) + "/" if "mount" in group else ""
        validate_seal(group["archive"])
        members = group["files"]
        require(type(members) is dict and 0 < len(members) <= MAX_FILES, "archive member count: " + label)
        for name, record in members.items():
            target = mount + safe(name)
            key = unicodedata.normalize("NFC", target).casefold()
            require(key not in names, "duplicate member: " + target)
            names.add(key)
            declared.add(target)
            validate_seal(record)
    require(len(declared) <= MAX_FILES, "manifest member count")
    for name in declared:
        require(not any(parent.as_posix().casefold() in names for parent in Path(name).parents),
                "file also used as directory: " + name)
    for role, route in routes.items():
        require(role in PAIR_ROLES, "invalid role: " + role)
        dispatcher_step(role, route["steps"])
        required = route["archives"]
        require(type(required) is list and required and len(required) == len(set(required)) and
                set(required) <= groups.keys(), "missing closure for role: " + role, "blocked")
        files = {str(Path(groups[g].get("mount", "")) / f) for g in required for f in groups[g]["files"]}
        if "required" in route:
            absent = set(route["required"]) - files
            require(not absent, role + ": dependency not selected: " + ", ".join(sorted(absent)), "blocked")
        require("read_roles.py" in files, role + ": missing reader read_roles.py", "blocked")
        if "originalDelivery" not in index and role in ("01", *TRACKS):
            tracks = TRACKS if role == "01" else (role,)
            required_identities = {"DELIVERY.json", "SHA256SUMS"} | {
                name for track in tracks for name in (f"{track}/selection.json", f"{track}/observation.json",
                                                       f"01/{track}-clients.pin.json")}
            absent = required_identities - files
            require(not absent, role + ": consumer dependency not selected: " + ", ".join(sorted(absent)), "blocked")
    if "pair" in index:
        pair = index["pair"]
        require(pair == list(ROLE_ORDER) and PAIR_ROLES <= routes.keys(),
                "incomplete selected-pair role roster", "blocked")
    check_consumer_index(index, groups, routes)
    return groups, routes


def inherited(source, clauses):
    records, archives = {}, {}
    for clause in clauses:
        path = Path(clause["index"]).absolute()
        content = read_metadata(path)
        pin = sha(content)
        require(pin == clause["sha256"], "different inherited detached index")
        prior = decode(content)
        require(prior["schema"] == SCHEMA, "inherited delivery schema")
        groups, _ = inventory(prior)
        requested = clause["archives"]
        require(type(requested) is list and len(requested) == len(set(requested)) and set(requested) <= groups.keys(),
                "invalid inherited archive selection")
        mount = safe(clause["mount"])
        require(LABEL.fullmatch(clause["label"]), "invalid inherited label")
        for group in requested:
            locator = path.parent / (group + ".tar.xz")
            label = clause["label"] + "-" + group
            require(label not in records, "duplicate inherited archive: " + label)
            record = groups[group]
            same(locator, record["archive"])
            dest = str(Path(mount) / record.get("mount", ""))
            for name, member in record["files"].items():
                same(source / dest / name, member)
            records[label] = dict(record, mount=dest, origin=dict(indexSha256=pin, archive=group))
            archives[label] = locator
    return records, archives


def export(source, plan_path, output):
    plan = decode(read_metadata(plan_path))
    groups = plan.pop("groups")
    selected = plan.pop("filesSha256", {})
    records, old_archives = inherited(source, plan.pop("inherit", []))
    checked = set()
    for label, members in groups.items():
        require(label not in records and LABEL.fullmatch(label) and len(members) == len(set(members)),
                "invalid archive roster: " + label)
        files = {safe(name): seal(source / name) for name in members}
        for name in files.keys() & selected.keys():
            require(files[name]["sha256"] == selected[name], "maintained delivery hash: " + name)
            checked.add(name)
        records[label] = {"archive": {"bytes": 0, "sha256": "0" * 64}, "files": files}
    require(checked == selected.keys(), "incomplete maintained delivery inventory")
    launcher = Path(__file__).resolve()
    index = dict(plan, schema=SCHEMA, launcher=seal(launcher), archives=records)
    inventory(index)
    if pinned := index.get("originalDelivery"):
        require(pinned["sha256"] == BASELINE_DELIVERY and
                (member := records[pinned["archive"]]["files"].get(pinned["manifest"])) and
                member["sha256"] == pinned["sha256"], "wrong original delivery manifest")
        original = {name: pin for pin, name in
                    (line.split("  ", 1) for line in (source / pinned["manifest"]).read_text().splitlines())}
        actual = {name: f["sha256"] for group in records.values() for name, f in group["files"].items()
                  if name != pinned["manifest"]}
        require(actual == original and len(actual) == pinned["members"], "original delivery membership")
    require(not output.exists() and not output.is_symlink(), "export output already exists")
    with tempfile.TemporaryDirectory(prefix=".capsule-", dir=output.parent) as temp:
        stage = Path(temp).resolve() / "distribution"
        stage.mkdir()
        for label, group in records.items():
            target = stage / (label + ".tar.xz")
            if label in old_archives:
                shutil.copyfile(old_archives[label], target)
                same(target, group["archive"])
            else:
                write_group(target, source, group["files"], scanned_baseline="originalDelivery" in index)
                group["archive"] = seal(target)
            print(target.name, group["archive"]["bytes"], flush=True)
        (stage / "capsule.py").write_bytes(launcher.read_bytes())
        raw = encoded(index)
        require(len(raw) <= META, "index size limit")
        (stage / "index.json").write_bytes(raw)
        stage.rename(output)
    print("index SHA-256", sha(raw))


def write_group(target, source, files, *, scanned_baseline):
    with tarfile.open(target, "x:xz", format=tarfile.USTAR_FORMAT, preset=0) as archive:
        for name, record in sorted(files.items()):
            header = tarfile.TarInfo(name)
            header.size = record["bytes"]
            with (source / name).open("rb") as stream:
                head = stream.read(BLOCK)
                inspect_head(head, name)
                if not scanned_baseline:
                    kind = packet_kind(name, head)
                    if kind:
                        stream.seek(0)
                        scan_packet(stream, name, [0, 0], kind=kind)
                    elif head.startswith(OPAQUE):
                        require(record["sha256"] == data_pin(name), "opaque file outside parsed packet: " + name)
                stream.seek(0)
                archive.addfile(header, stream)


def data_pin(name):
    for path, pin in SOURCE_DATA.items():
        if name == path or name.endswith("/" + path):
            return pin
    return None


def packet_kind(name, head):
    if head.startswith(XZ):
        require(name.endswith(".tar.xz"), "unrecognized xz role: " + name)
        return "xz"
    if head.startswith(GZIP) and name.endswith((".crate", ".tar.gz")):
        return "gzip"
    if name.endswith(".tar") or head[257:262] == b"ustar":
        require(name.endswith(".tar"), "unrecognized tar role: " + name)
        return "tar"
    return None


def scan_packet(stream, label, usage, *, kind="xz", depth=0):
    """Walk new packet layers without loading or running native data."""
    require(depth <= 3, "unsupported packet nesting: " + label)
    reader = {"gzip": LimitedGzip, "xz": LimitedXz}.get(kind)
    context = nullcontext(stream) if reader is None else io.BufferedReader(reader(stream, MAX_NESTED_EXPANSION))
    with context as raw:
        seen = set()
        with tarfile.open(fileobj=raw, mode="r|", tarinfo=ScanHeader) as archive:
            for member in archive:
                name = member.name.removesuffix("/")
                if name != "." or not member.isdir() or member.size != 0:
                    name = safe(name.removeprefix("./"))
                key = name.casefold()
                usage[0] += 1
                usage[1] += member.size
                require(key not in seen and usage[0] <= MAX_FILES and member.size >= 0 and
                        usage[1] <= MAX_NESTED_EXPANSION and not member.linkname and
                        member.sparse is None and (member.isfile() or member.isdir()),
                        "unsafe or oversize packet membership: " + name)
                seen.add(key)
                if member.isdir():
                    continue
                with archive.extractfile(member) as item:
                    head = item.read(BLOCK)
                    inspect_head(head, name)
                    child_kind = packet_kind(name, head)
                    if child_kind:
                        with tempfile.TemporaryFile() as child:
                            child.write(head)
                            shutil.copyfileobj(item, child, BLOCK)
                            child.seek(0)
                            scan_packet(child, name, usage, kind=child_kind, depth=depth + 1)
                    elif head.startswith(OPAQUE):
                        digest = hashlib.sha256(head)
                        while chunk := item.read(BLOCK):
                            digest.update(chunk)
                        require(digest.hexdigest() == data_pin(name), "opaque nested payload: " + name)
        while raw.read(BLOCK):
            pass


def environment(home):
    # Do not let the evidence readers consult producer tooling, caches, or credentials.
    return {"HOME": str(home), "TMPDIR": str(home), "PATH": "", "LC_ALL": "C.UTF-8"}


def check_report_identity(report, expected):
    for key, value in expected.items():
        require(isinstance(report, dict) and key in report and encoded(report[key]) == encoded(value),
                "reader result identity: " + key)


def command(root, home, role, step, reports=None):
    args = [sys.executable, "-I", "-S", "-B", str(root / "read_roles.py"), role]
    try:
        with subprocess.Popen(args, cwd=root, env=environment(home),
                              stdin=subprocess.DEVNULL if reports is None else subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True) as process:
            try:
                stdout, stderr = process.communicate(
                    None if reports is None else encoded(reports), timeout=step.get("seconds", 420))
            except subprocess.TimeoutExpired as problem:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                process.communicate()
                raise Failure("operational", "reader deadline: " + step["script"]) from problem
            status = process.returncode
    except OSError as problem:
        raise Failure("operational", "reader process: " + str(problem)) from problem
    if status:
        sys.stderr.buffer.write(stdout + stderr)
        raise Failure("readback-failed", f'{step["script"]} exited {status}')
    require(not stderr, "unexpected reader diagnostics: " + stderr[:512].decode(errors="replace"), "operational")
    require(stdout.strip(), "reader returned no observation: " + step["script"], "operational")
    if "expect" in step:
        try:
            report = decode(stdout)
        except (ValueError, UnicodeError) as problem:
            raise Failure("operational", "malformed reader result: " + step["script"]) from problem
        check_report_identity(report, step["expect"])
    return dict(script=step["script"], stdout=stdout.decode(), sha256=sha(stdout))


def detached(path, pin, *, current=True):
    raw = read_metadata(path)
    require(HEX.fullmatch(pin) and sha(raw) == pin, "wrong detached index pin")
    index = decode(raw)
    require(index["schema"] in (SCHEMA, OBJECT_SCHEMA), "delivery schema")
    validate_seal(index["launcher"], META)
    same(Path(__file__).resolve() if current else path.parent / "capsule.py", index["launcher"])
    return index


def read(path, pin, role, base_path=None):
    index = detached(path, pin)
    if index["schema"] == OBJECT_SCHEMA:
        read_objects(path, pin, role, index, base_path)
        return
    require(base_path is None, "unexpected base for standalone legacy selection")
    groups, routes = inventory(index)
    if role == "pair":
        require("pair" in index, "unavailable role: pair", "blocked")
        chosen = ROLE_ORDER
    else:
        require(role in routes, "unavailable role: " + role, "blocked")
        chosen = (role,)
    needed = set().union(*(set(routes[name]["archives"]) for name in chosen))
    for label in sorted(needed):
        same(path.parent / (label + ".tar.xz"), groups[label]["archive"])
    reports = {}
    for name in chosen:
        route = routes[name]
        with tempfile.TemporaryDirectory(prefix="zpoon-review-") as temp:
            home = Path(temp).resolve()
            root = home / "selected"
            root.mkdir()
            for label in route["archives"]:
                group = groups[label]
                extract(path.parent / (label + ".tar.xz"), root / group.get("mount", ""), group["files"])
            reports[name] = {"scope": route["scope"],
                             "readers": [command(root, home, name, route["steps"][0])]}
    print(encoded(dict(result="verified", selection=pin, role=role, reports=reports)).decode(), end="")


SHARED = frozenset(("read_roles.py", "DELIVERY.json", "SHA256SUMS"))


def hash_id(value):
    return isinstance(value, str) and HEX.fullmatch(value) is not None


def role_files(route, *, extra=False):
    paths = route["required"]
    require(type(paths) is list and all(safe(name) for name in paths) and
            paths == sorted(set(paths)), "noncanonical role paths")
    require(extra or SHARED <= set(paths), "incomplete role bootstrap", "blocked")
    return set(paths)


def role_expect(role, route):
    expect = route["expect"]
    reserved = {"role", "result"} if role == "pair" else {"role", "result", "context"}
    require(type(expect) is dict and expect and not (reserved & expect.keys()),
            "missing or ambiguous semantic identity: " + role)
    expected = dict(expect, role=role, result="verified")
    if role != "pair":
        expected["context"] = route["context"]
    return expected


def check_roles(index):
    roles = index["roles"]
    require(type(roles) is dict and 0 < len(roles) <= len(ROLE_ORDER) and roles.keys() <= PAIR_ROLES,
            "noncanonical selected roles")
    for role, route in roles.items():
        require(type(route) is dict and route.keys() == {"required", "scope", "expect", "context"} and
                isinstance(route["scope"], str) and route["scope"].strip(), "invalid role: " + role)
        context = route["context"]
        require(type(context) is dict and set(context) == {"target", "toolchain"} and
                isinstance(context["target"], str) and LABEL.fullmatch(context["target"]) and
                hash_id(context["toolchain"]), "invalid platform/toolchain: " + role)
        role_expect(role, route)
    required = {role: role_files(route) for role, route in roles.items()}
    if "pair" in index:
        pair = index["pair"]
        require(roles.keys() == PAIR_ROLES and type(pair) is dict and pair.keys() == {"required", "expect"},
                "incomplete selected-pair role roster", "blocked")
        role_expect("pair", pair)
        required["pair"] = set().union(*required.values(), role_files(pair, extra=True))
    unavailable = index.get("unavailable", {})
    require(type(unavailable) is dict and unavailable.keys() <= (PAIR_ROLES | {"pair"}) - required.keys(),
            "ambiguous unavailable roles")
    for role, row in unavailable.items():
        require(type(row) is dict and row.keys() == {"status", "reason"} and
                row["status"] in ("retained elsewhere", "blocked/not executed") and
                isinstance(row["reason"], str) and row["reason"].strip(), "invalid availability: " + role)
    return required


def checked_paths(paths):
    require(type(paths) is dict and 0 < len(paths) <= MAX_FILES, "invalid effective path inventory")
    for name in paths:
        safe(name)
        inspect_head(b"", name)
    lower = {name.casefold() for name in paths}
    require(len(lower) == len(paths) and all(
        not any(parent.as_posix().casefold() in lower for parent in Path(name).parents) for name in paths),
        "overlapping effective paths")
    require(all(hash_id(key) for key in paths.values()), "invalid object identity")


def object_inventory(index):
    require(index.keys() <= {"schema", "launcher", "roles", "pair", "unavailable", "files",
                            "archives", "objects", "base", "retained", "materializedFrom"} and
            index["schema"] == OBJECT_SCHEMA, "object index schema")
    required = check_roles(index)
    files, objects, archives = index["files"], index["objects"], index["archives"]
    checked_paths(files)
    require(files.keys() == set().union(*required.values()), "incomplete effective role membership", "blocked")
    require(type(objects) is dict and objects.keys() == set(files.values()) and
            all(type(value) is int and value >= 0 for value in objects.values()),
            "incomplete effective object inventory", "blocked")
    require(type(archives) is dict and len(archives) <= 128, "archive roster limit")
    local = {}
    for label, row in archives.items():
        require(LABEL.fullmatch(label) and type(row) is dict and row.keys() == {"archive", "objects"},
                "invalid object archive: " + label)
        validate_seal(row["archive"])
        keys = row["objects"]
        require(type(keys) is list and keys and all(hash_id(key) for key in keys) and
                keys == sorted(set(keys)) and set(keys) <= objects.keys() and not (set(keys) & local.keys()),
                "duplicate or unknown archive object: " + label)
        local.update({key: label for key in keys})
    retained = index.get("retained", {})
    inherited = {name for name, key in files.items() if key not in local}
    require(type(retained) is dict and retained.keys() <= inherited, "orphan retained occurrence")
    for name, origin in retained.items():
        require(type(origin) is dict and origin.keys() == {"indexSha256", "schema", "role", "path"} and
                origin["indexSha256"] == APPROVED_BASE and origin["schema"] == SCHEMA and
                origin["role"] in PAIR_ROLES and safe(origin["path"]), "invalid retained origin: " + name)
        require(name == "retained/" + origin["path"], "retained occurrence outside original scope: " + name)
    if "base" in index:
        base = index["base"]
        require(type(base) is dict and base.keys() == {"indexSha256", "schema", "files", "removed"} and
                hash_id(base["indexSha256"]) and base["schema"] in (SCHEMA, OBJECT_SCHEMA) and
                type(base["files"]) is dict and base["files"].keys() == inherited,
                "incomplete inherited object inventory", "blocked")
        for name, location in base["files"].items():
            require(type(location) is dict and location.keys() == {"role", "path"} and
                    location["role"] in PAIR_ROLES and safe(location["path"]), "invalid base locator: " + name)
        for name, origin in retained.items():
            require(origin == dict(base["files"][name], indexSha256=base["indexSha256"], schema=base["schema"]),
                    "retained occurrence contradicts base: " + name)
        removed = base["removed"]
        require(type(removed) is list and all(safe(name) for name in removed) and removed == sorted(set(removed)) and
                not (set(removed) & files.keys()), "invalid removal inventory")
    else:
        require(not inherited, "missing base dependency", "blocked")
    if "materializedFrom" in index:
        require(hash_id(index["materializedFrom"]) and "base" not in index, "invalid compaction identity")
    return required, local


class Base:
    """One explicitly supplied, authenticated terminal capsule."""
    def __init__(self, path, pin):
        self.path, self.pin = path, pin
        self.index = detached(path, pin, current=False)
        self.schema = self.index["schema"]
        if self.schema == SCHEMA:
            require(pin == APPROVED_BASE, "unapproved legacy base", "blocked")
            archives, routes = inventory(self.index)
            self.members = {}
            self.paths = {}
            for label, row in archives.items():
                for member, record in row["files"].items():
                    name = str(Path(row.get("mount", "")) / member)
                    self.paths[name] = record
                    self.members[name] = (label, member)
            self.roles = {role: set(route["required"]) for role, route in routes.items()}
        else:
            require("base" not in self.index, "nonterminal base (chain or cycle); compact first", "blocked")
            self.roles, self.members = object_inventory(self.index)
            self.paths = {name: dict(sha256=key, bytes=self.index["objects"][key])
                          for name, key in self.index["files"].items()}

    def record(self, location):
        role, name = location["role"], location["path"]
        require(name in self.roles.get(role, set()), "base path outside claim scope: " + role + ": " + name,
                "blocked")
        return self.paths[name]

    def matching_role(self, name, key, current_roles):
        if self.schema != OBJECT_SCHEMA or self.paths.get(name, {}).get("sha256") != key:
            return None
        for role, context in current_roles.items():
            prior = self.index["roles"].get(role)
            if not prior or prior["context"] != context or name not in self.roles[role]:
                return None
        # A current path consumed only by the join is not a reusable role occurrence.
        return next(iter(current_roles), None)

    def fetch(self, paths, destination):
        archives = self.index["archives"]
        if self.schema == OBJECT_SCHEMA:
            keys = {self.index["files"][name] for name in paths}
            extract_objects(self.path, self.index, self.members, keys, destination)
            return {name: destination / self.index["files"][name] for name in paths}
        groups = {self.members[name][0] for name in paths}
        for label in sorted(groups):
            group = archives[label]
            archive = self.path.parent / (label + ".tar.xz")
            same(archive, group["archive"])
            extract(archive, destination / group.get("mount", ""), group["files"])
        return {name: destination / name for name in paths}


def role_contexts(index, required, name):
    return {role: row["context"] for role, row in index["roles"].items() if name in required[role]}


def verify_base(path, pin, index, required, base_path, names):
    spec = index.get("base")
    if not spec:
        require(base_path is None, "unexpected base for standalone selection")
        return None
    if base_path is None and not (names & spec["files"].keys()):
        return None
    require(base_path is not None, "unavailable base dependency: " + spec["indexSha256"], "blocked")
    require(base_path != path and spec["indexSha256"] != pin, "base cycle", "blocked")
    require(digest_checked(base_path) == spec["indexSha256"], "wrong base dependency: " + spec["indexSha256"], "blocked")
    base = Base(base_path, spec["indexSha256"])
    require(base.schema == spec["schema"], "wrong base schema", "blocked")
    require(spec["removed"] == sorted(base.paths.keys() - index["files"].keys()), "different effective removal inventory")
    for name, location in spec["files"].items():
        key = index["files"][name]
        require(base.record(location) == dict(sha256=key, bytes=index["objects"][key]),
                "different base object: " + name, "blocked")
        if base.schema == OBJECT_SCHEMA:
            candidates = role_contexts(index, required, name)
            require(location["path"] == name and location["role"] in candidates and
                    base.matching_role(name, key, candidates) is not None,
                    "incompatible base platform/toolchain or claim scope: " + name, "blocked")
        else:
            # The approved legacy index has no current role contexts. It may
            # supply only separate historical occurrences in its own role scope.
            require(name in index.get("retained", {}), "legacy base occurrence not retained: " + name, "blocked")
    return base


def digest_checked(path):
    return sha(read_metadata(path))


def extract_objects(path, index, local, keys, destination):
    linux_objects = {key for name, key in index["files"].items() if name.startswith("evidence/")}
    for label in sorted({local[key] for key in keys}):
        row = index["archives"][label]
        archive = path.parent / (label + ".tar.xz")
        same(archive, row["archive"])
        extract(archive, destination,
                {key: dict(bytes=index["objects"][key], sha256=key) for key in row["objects"]},
                linux_objects=linux_objects, darwin_setup=index["files"].get(DARWIN_SETUP))


def portable_object(path, key, names):
    # A content alias does not get to evade packet classification or file type checks.
    with path.open("rb") as stream:
        head = stream.read(BLOCK)
        kinds = set()
        for name in names:
            inspect_head(head, name, linux=name.startswith("evidence/") and name != DARWIN_SETUP,
                         darwin=name == DARWIN_SETUP)
            kind = packet_kind(name, head)
            if kind:
                kinds.add(kind)
            elif head.startswith(OPAQUE):
                require(key == data_pin(name), "opaque file outside parsed packet: " + name)
        for kind in sorted(kinds):
            stream.seek(0)
            scan_packet(stream, names[0], [0, 0], kind=kind)


def bind_objects(path, pin, index, names, base_path, temp):
    required, local = object_inventory(index)
    base = verify_base(path, pin, index, required, base_path, names)
    files = index["files"]
    local_keys = {files[name] for name in names if files[name] in local}
    extract_objects(path, index, local, local_keys, temp / "objects-local")
    supplied = {}
    inherited = index.get("base", {}).get("files", {})
    if base:
        supplied = base.fetch({inherited[name]["path"] for name in names if name in inherited},
                              temp / "objects-base")
    locators = {name: supplied[inherited[name]["path"]] if name in inherited else
                temp / "objects-local" / files[name] for name in sorted(names)}
    # Check every selected alias, but visit packet contents only once per object.
    by_key = {}
    for name in sorted(names):
        by_key.setdefault(files[name], []).append(name)
    for key, aliases in by_key.items():
        portable_object(locators[aliases[0]], key, aliases)
    if "SHA256SUMS" in locators:
        verify_effective_sums(locators["SHA256SUMS"], files)
    return locators


def delivery_sums(raw):
    actual = {}
    for line in raw.decode("ascii").splitlines():
        key, name = line.split("  ", 1)
        require(name not in actual and hash_id(key), "duplicate or malformed maintained delivery seal")
        actual[safe(name)] = key
    return actual


def verify_effective_sums(path, files):
    expected = {name: key for name, key in files.items() if name != "SHA256SUMS"}
    require(delivery_sums(read_metadata(path)) == expected, "different maintained delivery inventory")


def publish_tree(root, names, locators):
    root.mkdir()
    for name in sorted(names):
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(locators[name], target)


def chosen_roles(required, role):
    require(role in required, "unavailable role: " + role, "blocked")
    return ROLE_ORDER if role == "pair" else (role,)


def read_objects(path, pin, role, index, base_path):
    required = check_roles(index)
    chosen = chosen_roles(required, role)
    reports, availability = {}, {}
    with tempfile.TemporaryDirectory(prefix="zpoon-review-") as temp:
        home = Path(temp).resolve()
        locators = bind_objects(path, pin, index, required[role], base_path, home)
        inherited = index.get("base", {}).get("files", {})
        for name in chosen:
            route = index["roles"][name]
            root = home / name / "selected"
            root.parent.mkdir()
            publish_tree(root, required[name], locators)
            step = dict(script="read_roles.py", expect=role_expect(name, route), seconds=600)
            runner = command(root, root.parent, name, step)
            reports[name] = dict(scope=route["scope"], readers=[runner])
            availability[name] = ("reconstructible from supplied verified data"
                                  if required[name] & inherited.keys() else "present")
            shutil.rmtree(root.parent)
        result = dict(result="verified", selection=pin, role=role, reports=reports, availability=availability)
        if role == "pair":
            root = home / "selected"
            publish_tree(root, required["pair"], locators)
            step = dict(script="read_roles.py", expect=role_expect("pair", index["pair"]), seconds=600)
            typed = {name: decode(row["readers"][0]["stdout"]) for name, row in reports.items()}
            result["join"] = command(root, home, "pair", step, typed)
    print(encoded(result).decode(), end="")


class ObjectStream:
    def __init__(self, source):
        self.source = source
        self.hash = hashlib.sha256()

    def read(self, length):
        data = self.source.read(length)
        self.hash.update(data)
        return data


def emit_objects(output, index, locators, keys):
    require(not output.exists() and not output.is_symlink(), "export output already exists")
    launcher = Path(__file__).resolve()
    index["launcher"] = seal(launcher)
    index["archives"] = {}
    required = check_roles(index)
    per_scope, audiences = {}, {}
    for role, names in required.items():
        for key in {index["files"][name] for name in names} & keys:
            audiences.setdefault(key, []).append(role)
    for key in sorted(keys):
        per_scope.setdefault(tuple(sorted(audiences[key])), []).append(key)

    def write(stage, scope, group):
        label = "objects-" + "-".join(scope) + "-01"
        archive = stage / (label + ".tar.xz")
        with tarfile.open(archive, "x:xz", format=tarfile.USTAR_FORMAT, preset=1) as packet:
            for key in group:
                name, length = locators[key], index["objects"][key]
                header = tarfile.TarInfo(key)
                header.size = length
                with name.open("rb") as source:
                    checked = ObjectStream(source)
                    packet.addfile(header, checked)
                    require(checked.hash.hexdigest() == key and not source.read(1),
                            "object changed while packaging: " + name.name)
        index["archives"][label] = dict(archive=seal(archive), objects=group)

    with tempfile.TemporaryDirectory(prefix=".capsule-", dir=output.parent) as temp:
        stage = Path(temp).resolve() / "distribution"
        stage.mkdir()
        for scope, members in sorted(per_scope.items()):
            write(stage, scope, members)
        object_inventory(index)
        shutil.copyfile(launcher, stage / "capsule.py")
        raw = encoded(index)
        require(len(raw) <= META, "index size limit")
        (stage / "index.json").write_bytes(raw)
        stage.rename(output)
    print(encoded(dict(result="issued", selection=sha(raw), launcher=index["launcher"]["sha256"],
                       archives=len(index["archives"]), objects=len(keys))).decode(), end="")


def pack_objects(source, plan, output, base_path):
    index = decode(read_metadata(plan))
    require(index.keys() <= {"roles", "pair", "unavailable", "base"}, "invalid object export plan")
    required = check_roles(index)
    names = set().union(*required.values())
    plan_base = index.pop("base", None)
    if plan_base is None:
        require(base_path is None, "unexpected base for standalone plan")
        base, retained = None, {}
    else:
        require(type(plan_base) is dict and plan_base.keys() <= {"indexSha256", "retained"} and
                hash_id(plan_base["indexSha256"]), "invalid planned base")
        require(base_path is not None, "missing planned base dependency", "blocked")
        require(digest_checked(base_path) == plan_base["indexSha256"], "wrong planned base dependency", "blocked")
        base = Base(base_path, plan_base["indexSha256"])
        retained = plan_base.get("retained", {})
        require(type(retained) is dict and retained.keys() <= names, "unused retained occurrences")
        require(not retained or base.schema == SCHEMA, "retained occurrences require the approved legacy base")
        for name, item in retained.items():
            require(type(item) is dict and item.keys() == {"role", "path"} and
                    item["role"] in PAIR_ROLES and safe(item["path"]), "invalid retained locator: " + name)
            require(name == "retained/" + item["path"], "retained occurrence outside original scope: " + name)
    raw_sums = read_metadata(source / "SHA256SUMS")
    pins = delivery_sums(raw_sums)
    require(pins.keys() == names - {"SHA256SUMS"}, "different maintained delivery inventory")
    sums = dict(sha256=sha(raw_sums), bytes=len(raw_sums))
    pins["SHA256SUMS"] = sums["sha256"]
    files, objects, locators, refs, aliases = {}, {}, {}, {}, {}
    for name in sorted(names):
        path = source / name
        require(path.resolve() == path, "indirect staged dependency: " + name)
        expected = pins[name]
        role = base.matching_role(name, expected, role_contexts(index, required, name)) if base else None
        if name in retained:
            record = base.record(retained[name])
            if path.exists():
                same(path, record)
            refs[name] = retained[name]
        elif role:
            record = base.paths[name]
            if name != "SHA256SUMS" and path.exists():
                same(path, record)
            refs[name] = dict(role=role, path=name)
        else:
            record = sums if name == "SHA256SUMS" else seal(path)
            locators.setdefault(record["sha256"], path)
        key = files[name] = record["sha256"]
        require(expected == key, "maintained delivery hash: " + name)
        require(objects.setdefault(key, record["bytes"]) == record["bytes"], "object length contradiction")
        aliases.setdefault(key, []).append(name)
    checked_paths(files)
    index.update(schema=OBJECT_SCHEMA, files=files, objects=objects)
    if base:
        inherited = {name: row for name, row in refs.items() if files[name] not in locators}
        index["base"] = dict(indexSha256=base.pin, schema=base.schema, files=inherited,
                             removed=sorted(base.paths.keys() - files.keys()))
        if retained:
            historical = {name: dict(location, indexSha256=base.pin, schema=base.schema)
                          for name, location in retained.items() if name in inherited}
            if historical:
                index["retained"] = historical
    for key, path in locators.items():
        portable_object(path, key, aliases[key])
    emit_objects(output, index, locators, locators.keys())


def compose(path, pin, role, index, output, base_path):
    required = check_roles(index)
    chosen_roles(required, role)
    require(not output.exists() and not output.is_symlink(), "compose output already exists")
    with tempfile.TemporaryDirectory(prefix=".capsule-", dir=output.parent) as temp:
        home = Path(temp).resolve()
        names = required[role]
        locators = bind_objects(path, pin, index, names, base_path, home)
        root = home / "selected"
        publish_tree(root, names, locators)
        root.rename(output)
    print(encoded(dict(result="composed", selection=pin, role=role, paths=len(names))).decode(), end="")


def compact(path, pin, index, output, base_path):
    with tempfile.TemporaryDirectory(prefix="zpoon-compact-") as temp:
        files = index["files"]
        locators = bind_objects(path, pin, index, files.keys(), base_path, Path(temp).resolve())
        by_key = {key: locators[name] for name, key in files.items()}
        index.pop("base", None)
        # Retained locators authorize legacy inheritance; the original bytes
        # remain under their separate historical paths after materialization.
        index.pop("retained", None)
        index.update(materializedFrom=pin)
        emit_objects(output, index, by_key, by_key.keys())


def verified_siblings(path, archives, labels):
    siblings = []
    for label in sorted(labels):
        name = label + ".tar.xz"
        same(path.parent / name, archives[label]["archive"])
        siblings.append(name)
    return siblings


def dependency_record(path, pin, index, role, base_path):
    """Check selected archive seals without reconstructing members or running readers."""
    required, local = object_inventory(index)
    chosen_roles(required, role)
    names = required[role]
    inherited = index.get("base", {}).get("files", {})
    selected_base = names & inherited.keys()
    base = verify_base(path, pin, index, required, base_path, names)
    needed = {local[index["files"][name]] for name in names - selected_base}
    siblings = verified_siblings(path, index["archives"], needed)
    external = None
    if base and selected_base:
        paths = {inherited[name]["path"] for name in selected_base}
        if base.schema == OBJECT_SCHEMA:
            base_labels = {base.members[base.index["files"][name]] for name in paths}
        else:
            base_labels = {base.members[name][0] for name in paths}
        external = dict(indexSha256=base.pin, schema=base.schema,
                        archives=verified_siblings(base.path, base.index["archives"], base_labels))
    return dict(result="dependencies", selection=pin, role=role, archives=siblings,
                base=external, effectivePaths=len(names),
                status="archive seals verified; member reconstruction not checked")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    pack = sub.add_parser("pack")
    pack.add_argument("source", type=Path)
    pack.add_argument("plan", type=Path)
    pack.add_argument("output", type=Path)
    check = sub.add_parser("read")
    check.add_argument("index", type=Path)
    check.add_argument("pin")
    check.add_argument("role")
    issue = sub.add_parser("pack-objects")
    issue.add_argument("source", type=Path)
    issue.add_argument("plan", type=Path)
    issue.add_argument("output", type=Path)
    for action in ("compose", "compact", "dependencies"):
        assemble = sub.add_parser(action)
        assemble.add_argument("index", type=Path)
        assemble.add_argument("pin")
        if action != "compact":
            assemble.add_argument("role")
        if action != "dependencies":
            assemble.add_argument("output", type=Path)
        assemble.add_argument("--base", type=Path)
    for command_line in (check, issue):
        command_line.add_argument("--base", type=Path)
    args = parser.parse_args()
    try:
        base_path = args.base.absolute() if getattr(args, "base", None) is not None else None
        if args.action == "pack":
            export(args.source.absolute(), args.plan.absolute(), args.output.absolute())
        elif args.action == "pack-objects":
            pack_objects(args.source.resolve(), args.plan.absolute(), args.output.absolute(), base_path)
        elif args.action == "read":
            read(args.index.absolute(), args.pin, args.role, base_path)
        else:
            path = args.index.absolute()
            index = detached(path, args.pin)
            require(index["schema"] == OBJECT_SCHEMA, "compose/compact/dependencies requires an object delivery")
            if args.action == "compose":
                compose(path, args.pin, args.role, index, args.output.absolute(), base_path)
            elif args.action == "compact":
                compact(path, args.pin, index, args.output.absolute(), base_path)
            else:
                print(encoded(dependency_record(path, args.pin, index, args.role, base_path)).decode(), end="")
    except Failure as problem:
        print(encoded(dict(result=problem.status, detail=str(problem))).decode(), end="", file=sys.stderr)
        return {"blocked": 2, "integrity": 3, "readback-failed": 4, "operational": 5}[problem.status]
    except (ValueError, EOFError, gzip.BadGzipFile, lzma.LZMAError, tarfile.TarError, KeyError, TypeError) as problem:
        print(encoded(dict(result="integrity", detail=str(problem))).decode(), end="", file=sys.stderr)
        return 3
    except OSError as problem:
        print(encoded(dict(result="operational", detail=str(problem))).decode(), end="", file=sys.stderr)
        return 5
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
