#!/usr/bin/env python3
"""Exercise the normal detached launcher on a small transport-only witness."""
import argparse
from copy import deepcopy
import hashlib
import io
import json
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile
import time
import unittest

CAPSULE = Path(__file__).resolve().parents[1] / "tools" / "delivery_capsule.py"
RELOCATE = CAPSULE.with_name("delivery_relocate.py")
ROLES = ("01", "02", "03", "04", "main", "nu8")
COMMON = ["DELIVERY.json", "SHA256SUMS", "read_roles.py"]
ARTIFACT = "04/Audit.olean.private"
NATIVE = "04/nested.tar.xz"
ARTIFACT_BYTES = b"private fixture artifact\n"
TAB = {"target": "aarch64-apple-darwin", "toolchain": "a" * 64}
READER = r'''import hashlib, json, sys
from pathlib import Path

def require(ok, stage):
    if not ok:
        raise ValueError(stage)

role, = sys.argv[1:]
gateway = json.loads(Path('DELIVERY.json').read_bytes())
if role == 'pair':
    observed = json.load(sys.stdin)
    require(list(observed) == sorted(gateway['roles']), 'joined role coverage')
    require(all(observed[name]['source'] == gateway['source'] and observed[name]['role'] == name
                for name in observed), 'joined source mismatch')
    require(Path('pair/approval').read_text() == gateway['source'], 'joined approval mismatch')
    print(json.dumps(dict(role=role, result='verified', source=gateway['source'], coverage=list(observed))))
else:
    record = json.loads(Path(role, 'observation.json').read_bytes())
    require(type(record['next']) is int and record['next'] == record['parent'] + 1 and
            record['failureParent'] == record['parent'], 'causal continuation mismatch')
    require(record['role'] == role, 'different observed route')
    if role == '04':
        leaf, alias = Path('04/Audit.olean.private'), Path('04/isolated/Audit.olean.private')
        require(leaf.is_file() and alias.is_file(), 'missing private companion')
        baseline = hashlib.sha256(leaf.read_bytes()).hexdigest()
        require(baseline == hashlib.sha256(alias.read_bytes()).hexdigest() == record['artifact'],
                'different private companion')
        require(leaf.stat().st_ino != alias.stat().st_ino and not Path('03').exists(), 'ambiguous occurrence')
    result = dict(role=role, result='verified', source=record['source'], next=record['next'],
                  context=record['context'])
    if gateway.get('retained'):
        selected = json.loads(Path('retained/02/index.json').read_bytes())
        packet = Path('retained/02', selected['archive']['name'])
        require(hashlib.sha256(packet.read_bytes()).hexdigest() == selected['archive']['sha256'] and
                packet.stat().st_size == selected['archive']['size'], 'retained producer mismatch')
        result['priorArchive'] = selected['archive']['sha256']
    print(json.dumps(result))
'''


def encoded(data):
    return (json.dumps(data, sort_keys=True, indent=2) + "\n").encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def packet(path, members):
    with tarfile.open(path, "w:xz", format=tarfile.USTAR_FORMAT, preset=0) as archive:
        for name, raw in sorted(members.items()):
            info = tarfile.TarInfo(name)
            info.size = len(raw)
            archive.addfile(info, io.BytesIO(raw))


def source_tree(work, label, *, roles=("04",), source="left", pair=False, previous=None, mutate=None,
                context=TAB, include_removed=False, retained=None, sparse=()):
    src = work / f"{label}-staging"
    src.mkdir()
    plan = {"roles": {}}
    files = {"read_roles.py": READER.encode(), "DELIVERY.json": encoded(dict(roles=roles, source=source))}
    for role in roles:
        path = f"{role}/observation.json"
        row = dict(role=role, parent=11, next=12, failureParent=11, source=source, context=deepcopy(context))
        required = COMMON + [path]
        if role == "04":
            for name in (ARTIFACT, "04/isolated/Audit.olean.private"):
                files[name] = ARTIFACT_BYTES
                required.append(name)
            row["artifact"] = sha(ARTIFACT_BYTES)
        if include_removed:
            name = role + "/retired.txt"
            files[name] = b"retired occurrence\n"
            required.append(name)
        files[path] = encoded(row)
        plan["roles"][role] = dict(required=sorted(required), expect=dict(source=source, next=12),
                                   scope="transport fixture only", context=deepcopy(context))
    if pair:
        approval = "pair/approval"
        files[approval] = source.encode()
        plan["pair"] = dict(required=[approval], expect=dict(source=source, coverage=sorted(roles)))
    if previous:
        plan["base"] = dict(indexSha256=sha((previous / "index.json").read_bytes()))
    if mutate:
        mutate(plan, files)
    all_pins = {name: sha(raw) for name, raw in files.items()}
    if retained:
        all_pins.update(retained)
    files["SHA256SUMS"] = "".join(pin + "  " + name + "\n" for name, pin in sorted(all_pins.items())).encode()
    for name, raw in files.items():
        if name in sparse:
            continue
        path = src / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    plan_path = work / f"{label}-plan.json"
    plan_path.write_bytes(encoded(plan))
    return src, plan_path


def with_base(argv, base):
    return [*argv, "--base", str(base / "index.json")] if base else argv


class Matrix:
    def __init__(self, case, temp, records=None, approved_base=None, isolation=False):
        self.case, self.temp, self.records = case, temp, records
        self.approved_base, self.isolation = approved_base, isolation
        self.observed = {}
        self.home = self.temp / "clean-home"
        self.home.mkdir()
        self.decoys = self.temp / "decoys"
        self.decoys.mkdir()
        (self.decoys / "hashlib.py").write_text("raise RuntimeError('ambient import')\n")
        self.env = {"PATH": "", "HOME": str(self.home), "TMPDIR": str(self.home), "PYTHONPATH": str(self.decoys)}

    def run(self, label, argv, *, cwd=None, status=0, reached=""):
        command = [sys.executable, "-I", "-S", "-B", *map(str, argv)]
        start = time.monotonic()
        result = sp.run(command, cwd=cwd or self.temp, env=self.env, capture_output=True, timeout=8)
        elapsed = time.monotonic() - start
        self.observed[label] = dict(exit=result.returncode, argv=command, seconds=elapsed,
                                    stdoutSha256=sha(result.stdout), stderrSha256=sha(result.stderr))
        if self.records:
            (self.records / f"{label}.stdout").write_bytes(result.stdout)
            (self.records / f"{label}.stderr").write_bytes(result.stderr)
        self.case.assertEqual(result.returncode, status, (label, result.stdout, result.stderr))
        self.case.assertIn(reached.encode(), result.stderr, label)
        if status:
            self.case.assertEqual(result.stdout, b"", label)
            return None
        self.case.assertEqual(result.stderr, b"", label)
        return json.loads(result.stdout)

    def pack(self, label, *, base=None, status=0, reached="", **options):
        src, plan = source_tree(self.temp, label, previous=base, **options)
        output = self.temp / label
        self.run(label + "-pack", with_base([CAPSULE, "pack-objects", src, plan, output], base),
                 status=status, reached=reached)
        return output

    def detached(self, label, bundle, role="04", *, base=None, pin=None, **options):
        anchor = pin or sha((bundle / "index.json").read_bytes())
        return self.run(label, with_base(["capsule.py", "read", "index.json", anchor, role], base),
                        cwd=bundle, **options)

    def dependencies(self, label, bundle, role="04", *, base=None, **options):
        anchor = sha((bundle / "index.json").read_bytes())
        report = self.run(label, with_base(["capsule.py", "dependencies", "index.json", anchor, role], base),
                          cwd=bundle, **options)
        if report is not None:
            self.case.assertEqual(report["status"], "archive seals verified; member reconstruction not checked")
            self.case.assertNotIn("availability", report)
        return report

    def compose(self, label, bundle, role="04", *, base=None, **options):
        anchor = sha((bundle / "index.json").read_bytes())
        output = self.temp / (label + "-tree")
        self.run(label, with_base(["capsule.py", "compose", "index.json", anchor, role, output], base),
                 cwd=bundle, **options)
        if options.get("status"):
            self.case.assertFalse(output.exists())
        return output

    def modified(self, name, original, edit):
        result = self.temp / name
        shutil.copytree(original, result)
        path = result / "index.json"
        index = json.loads(path.read_bytes())
        edit(index)
        path.write_bytes(encoded(index))
        return result

    def member_contradictions(self, base):
        def switch_target(plan, files):
            context = {**TAB, "target": "x86_64-apple-darwin"}
            plan["roles"]["03"]["context"] = context
            path = "03/observation.json"
            files[path] = encoded(dict(json.loads(files[path]), context=context))

        delta = self.pack("independent-member-delta", roles=("03", "04"), base=base, mutate=switch_target)
        self.compose("independent-member-good-inherited", delta, base=base)
        original = json.loads((base / "index.json").read_bytes())
        key = original["files"][ARTIFACT]
        archive_label = next(label for label, row in original["archives"].items() if key in row["objects"])
        sibling = archive_label + ".tar.xz"
        broken_base = self.temp / "resealed-missing-member"

        def omit_member(index):
            path = broken_base / sibling
            with tarfile.open(path, "r:xz") as archive:
                members = {member.name: archive.extractfile(member).read() for member in archive}
            del members[key]
            self.case.assertTrue(members)
            packet(path, members)
            data = path.read_bytes()
            # Reseal the archive bytes without changing the independent declared member roster.
            index["archives"][archive_label]["archive"] = dict(bytes=len(data), sha256=sha(data))

        self.modified(broken_base.name, base, omit_member)
        broken_pin = sha((broken_base / "index.json").read_bytes())

        def reanchor(index):
            index["base"]["indexSha256"] = broken_pin

        broken_delta = self.modified("inherited-missing-member", delta, reanchor)
        self.compose("inherited-missing-member-unaffected-03", broken_delta, "03", base=broken_base)
        for label, bundle, supplied in (("local", broken_base, None), ("inherited", broken_delta, broken_base)):
            report = self.dependencies(label + "-missing-member-dependencies", bundle, base=supplied)
            if supplied:
                self.case.assertEqual(report["base"]["indexSha256"], broken_pin)
                self.case.assertIn(sibling, report["base"]["archives"])
            else:
                self.case.assertIsNone(report["base"])
                self.case.assertIn(sibling, report["archives"])
            self.compose(label + "-missing-member-compose", bundle, base=supplied, status=2,
                         reached="missing archive members: " + key)

    def exercise(self):
        base = self.pack("base", include_removed=True)
        delta = self.pack("delta", base=base, source="right", sparse=(ARTIFACT,))
        nochange = self.pack("no-change", base=base, include_removed=True)
        old = json.loads((base / "index.json").read_bytes())
        current = json.loads((delta / "index.json").read_bytes())
        nop = json.loads((nochange / "index.json").read_bytes())
        self.case.assertEqual(old["files"], nop["files"])
        self.case.assertEqual(old["objects"], nop["objects"])
        self.case.assertEqual(nop["archives"], {})
        self.case.assertEqual(current["base"]["removed"], ["04/retired.txt"])
        self.case.assertEqual(current["files"][ARTIFACT], current["files"]["04/isolated/Audit.olean.private"])
        self.case.assertIn(ARTIFACT, current["base"]["files"])
        self.case.assertNotIn("04/observation.json", current["base"]["files"])
        self.detached("no-change-detached", nochange, base=base)
        self.detached("unavailable-base", delta, status=2, reached="unavailable base dependency")
        self.detached("wrong-base", delta, base=nochange, status=2, reached="wrong base dependency")
        self.detached("cycle", delta, base=delta, status=2, reached="base cycle")
        self.pack("nonterminal", base=delta, source="right", status=2, reached="nonterminal base")
        read = self.detached("delta-detached", delta, base=base)
        self.case.assertEqual(read["availability"], {"04": "reconstructible from supplied verified data"})
        self.dependencies("delta-dependencies", delta, base=base)
        self.dependencies("dependencies-unavailable-base", delta, status=2, reached="unavailable base dependency")

        pin = sha((delta / "index.json").read_bytes())
        compose = self.compose("compose", delta, base=base)
        self.case.assertEqual({p.relative_to(compose).as_posix() for p in compose.rglob("*") if p.is_file()},
                              current["files"].keys())
        compact = self.temp / "compacted"
        self.run("compact", with_base(["capsule.py", "compact", "index.json", pin, compact], base), cwd=delta)
        readback = self.detached("compacted-detached", compact)
        self.case.assertEqual(readback["reports"], read["reports"])
        self.case.assertEqual(readback["availability"], {"04": "present"})
        standalone = json.loads((compact / "index.json").read_bytes())
        self.case.assertEqual(standalone["files"], current["files"])
        self.case.assertEqual(standalone["objects"], current["objects"])
        artifact = current["files"][ARTIFACT]
        self.case.assertEqual(sum(row["objects"].count(artifact) for row in standalone["archives"].values()), 1)

        def cross_context(index):
            index["roles"]["04"]["context"]["target"] = "x86_64-apple-darwin"

        def cross_toolchain(index):
            index["roles"]["04"]["context"]["toolchain"] = "b" * 64

        wrong_context = self.modified("resealed-cross-platform", delta, cross_context)
        self.detached("resealed-cross-platform", wrong_context, base=base, status=2, reached="incompatible base platform")
        wrong_toolchain = self.modified("resealed-cross-toolchain", delta, cross_toolchain)
        self.detached("resealed-cross-toolchain", wrong_toolchain, base=base, status=2, reached="incompatible base platform")

        def spoof_retained(index):
            cross_context(index)
            prior = index["base"]
            index["retained"] = {name: dict(location, indexSha256=prior["indexSha256"], schema=prior["schema"])
                                 for name, location in prior["files"].items()}

        spoofed = self.modified("resealed-retained-cross-platform", delta, spoof_retained)
        self.detached("resealed-retained-cross-platform", spoofed, base=base, status=3, reached="invalid retained origin")
        for kind, change in (("platform", cross_context), ("toolchain", cross_toolchain)):
            label = "resealed-standalone-cross-" + kind
            foreign = self.modified(label, compact, change)
            self.detached(label, foreign, status=3, reached="reader result identity: context")
        self.pack("foreign-platform-no-artifact", base=base, source="right", sparse=(ARTIFACT,),
                  context={**TAB, "target": "x86_64-apple-darwin"}, status=2, reached="missing dependency")
        local = self.pack("new-platform", base=base, source="right", context={**TAB, "target": "x86_64-apple-darwin"})
        self.case.assertEqual(json.loads((local / "index.json").read_bytes())["base"]["files"], {})
        self.detached("new-platform-fresh-content", local)

        def wrong_claim(index):
            index["base"]["files"][ARTIFACT]["role"] = "03"

        wrong_claim_delta = self.modified("resealed-wrong-claim", delta, wrong_claim)
        self.detached("resealed-wrong-claim", wrong_claim_delta, base=base, status=2, reached="outside claim scope")
        if prior := self.approved_base:
            approved = json.loads((prior / "index.json").read_bytes())
            names = ("02/index.json", "02/aead-recovery-component.tar.xz")
            pins = {f"retained/{path}": approved["archives"]["02"]["files"][path]["sha256"] for path in names}

            def retained_legacy(plan, files):
                row = plan["roles"]["04"]
                row["required"] = sorted(set(row["required"]) | pins.keys())
                plan["base"]["retained"] = {f"retained/{path}": dict(role="02", path=path) for path in names}
                row["expect"]["priorArchive"] = pins["retained/" + names[1]]
                meta = json.loads(files["DELIVERY.json"])
                files["DELIVERY.json"] = encoded(dict(meta, retained=True))

            selected = self.pack("approved-legacy-base", base=prior, mutate=retained_legacy, retained=pins)
            verified = self.detached("approved-legacy-base-detached", selected, base=prior)
            report = json.loads(verified["reports"]["04"]["readers"][0]["stdout"])
            self.case.assertEqual(report["priorArchive"], pins["retained/" + names[1]])
            dependencies = self.dependencies("approved-legacy-base-dependencies", selected, base=prior)
            self.case.assertEqual(dependencies["base"]["archives"], ["02.tar.xz"])
            foreign = self.modified("resealed-approved-legacy-foreign-role", selected, cross_context)
            self.detached("resealed-approved-legacy-foreign-role", foreign, base=prior, status=3,
                          reached="reader result identity: context")

            def reassign_retained_role(index):
                name = "retained/" + names[0]
                index["retained"][name]["role"] = "03"
                index["base"]["files"][name]["role"] = "03"

            foreign = self.modified("resealed-approved-legacy-wrong-occurrence", selected, reassign_retained_role)
            self.detached("resealed-approved-legacy-wrong-occurrence", foreign, base=prior, status=2,
                          reached="base path outside claim scope")
            anchor = sha((selected / "index.json").read_bytes())
            materialized = self.temp / "approved-legacy-compacted"
            self.run("approved-legacy-compact", with_base(
                ["capsule.py", "compact", "index.json", anchor, materialized], prior), cwd=selected)
            readback = self.detached("approved-legacy-compacted-detached", materialized)
            self.case.assertEqual(readback["reports"], verified["reports"])
        missing = self.modified("resealed-missing-object", delta, lambda index: index["objects"].pop(artifact))
        self.detached("resealed-missing-object", missing, base=base, status=2, reached="incomplete effective object")
        mutated = self.temp / "foreign-base"
        shutil.copytree(base, mutated)
        member = next(mutated.glob("*.tar.xz"))
        data = bytearray(member.read_bytes())
        data[len(data) // 2] ^= 1
        member.write_bytes(data)
        self.detached("same-size-base-substitution", delta, base=mutated, status=3, reached="digest mismatch")
        self.dependencies("dependencies-same-size-base-substitution", delta, base=mutated, status=3,
                          reached="digest mismatch")
        member.unlink()
        member.symlink_to(base / member.name)
        self.detached("indirect-base-cache-entry", delta, base=mutated, status=3, reached="indirect dependency")
        member.unlink()
        self.detached("missing-base-sibling", delta, base=mutated, status=2, reached="missing dependency")
        self.dependencies("dependencies-missing-base-sibling", delta, base=mutated, status=2,
                          reached="missing dependency")

        def contradiction(plan, files):
            row = json.loads(files["04/observation.json"])
            row["failureParent"] += 1
            files["04/observation.json"] = encoded(row)

        bad = self.pack("rehashed-observation", mutate=contradiction)
        self.detached("rehashed-observation", bad, status=4, reached="causal continuation mismatch")

        def omit_companion(plan, files):
            plan["roles"]["04"]["required"].remove(ARTIFACT)
            del files[ARTIFACT]

        bad = self.pack("rehashed-missing-private", mutate=omit_companion)
        self.detached("rehashed-missing-private", bad, status=4, reached="missing private companion")

        def nested_native(plan, files):
            nested = self.temp / "nested.tar.xz"
            # The Mach-O executable prefix is data only; nothing is executed or compiled.
            packet(nested, {"worker": b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01" + b"\x00" * 24})
            files[NATIVE] = nested.read_bytes()
            plan["roles"]["04"]["required"].append(NATIVE)
            plan["roles"]["04"]["required"].sort()

        self.pack("nested-arm64", mutate=nested_native, status=3, reached="native executable or object: worker")

        def overlap(plan, files):
            alias = ARTIFACT.lower()
            files[alias] = ARTIFACT_BYTES
            plan["roles"]["04"]["required"].append(alias)
            plan["roles"]["04"]["required"].sort()

        self.pack("casefold-overlap", mutate=overlap, status=3, reached="overlapping effective paths")

        whole = self.pack("pair", roles=ROLES, pair=True)
        if self.isolation:
            isolated = self.records / "isolated"
            self.run("pair-isolated", [RELOCATE, whole, sha((whole / "index.json").read_bytes()), isolated])
            pair = json.loads((isolated / "readback.stdout").read_bytes())
        else:
            pair = self.detached("pair-joined", whole, "pair")
        self.case.assertEqual(json.loads(pair["join"]["stdout"])["coverage"], sorted(ROLES))
        dependency = self.dependencies("scoped-dependencies", whole)
        self.member_contradictions(whole)
        index_only = self.temp / "index-only"
        index_only.mkdir()
        for name in ("index.json", "capsule.py"):
            shutil.copyfile(whole / name, index_only / name)
        self.dependencies("index-only-dependencies", index_only, status=2, reached="missing dependency")
        scope = self.temp / "relocated-role"
        scope.mkdir()
        for name in ("index.json", "capsule.py", *dependency["archives"]):
            shutil.copyfile(whole / name, scope / name)
        self.detached("relocated-scoped-positive", scope)
        self.detached("relocated-scoped-no-pair", scope, "pair", status=2, reached="missing dependency")
        member = scope / dependency["archives"][0]
        data = bytearray(member.read_bytes())
        data[len(data) // 2] ^= 1
        member.write_bytes(data)
        self.dependencies("dependencies-same-size-local-substitution", scope, status=3, reached="digest mismatch")
        self.detached("detached-stale-index", whole, "pair", pin="b" * 64, status=3, reached="wrong detached index pin")
        narrowed = self.modified("resealed-narrowed-pair", whole, lambda index: index["roles"].pop("03"))
        self.detached("resealed-narrowed-pair", narrowed, "pair", status=2, reached="incomplete selected-pair role roster")

        def foreign_pair(plan, files):
            row = json.loads(files["nu8/observation.json"])
            row["source"] = "foreign"
            files["nu8/observation.json"] = encoded(row)
            plan["roles"]["nu8"]["expect"]["source"] = "foreign"

        foreign = self.pack("rehashed-pair-join", roles=ROLES, pair=True, mutate=foreign_pair)
        self.detached("rehashed-pair-join", foreign, "pair", status=4, reached="joined source mismatch")
        if self.records:
            (self.records / "observations.json").write_bytes(encoded(dict(
                scope="transport witness only, no compilation or historical campaign", observations=self.observed)))


class ObjectDeliveryTest(unittest.TestCase):
    def test_terminator_crosses_record(self):
        # Header and aligned payload leave one block for a two-block terminator.
        raw = b"x" * (tarfile.RECORDSIZE - 3 * tarfile.BLOCKSIZE + 1)
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "boundary.tar.xz"
            packet(path, {"member": raw})
            out = Path(temp) / "expanded"
            runpy.run_path(str(CAPSULE))["extract"](path, out, {"member": dict(bytes=len(raw), sha256=sha(raw))})
            self.assertEqual((out / "member").read_bytes(), raw)

    def test_only_top_level_linux_x86_64_evidence_can_carry_elf(self):
        # Architecture and entrypoint fields, without any executable code.
        header = bytearray(64)
        header[:7] = b"\x7fELF\x02\x01\x01"
        header[16:20] = b"\x03\x00\x3e\x00"  # ET_DYN, x86_64
        header[24] = 64
        linux = bytes(header)
        header[18:20] = b"\xb7\x00"  # aarch64
        arm = bytes(header)

        def artifact(name, raw):
            def add(plan, files):
                files[name] = raw
                required = plan["roles"]["04"]["required"]
                required.append(name)
                required.sort()
            return add

        path = "evidence/pilot/native-linux-x86_64"
        with tempfile.TemporaryDirectory(prefix="zpoon-linux-data-") as temp:
            matrix = Matrix(self, Path(temp).resolve())
            bundle = matrix.pack("linux", mutate=artifact(path, linux))
            matrix.detached("linux-read", bundle)
            tree = matrix.compose("linux-compose", bundle)
            self.assertEqual((tree / path).read_bytes(), linux)
            self.assertFalse((tree / path).stat().st_mode & 0o111)
            matrix.pack("arm-as-linux", mutate=artifact(path, arm), status=3, reached="native executable or object")
            setup = "evidence/sapling-ceremony/darwin-arm64/sapling-setup"
            mach = b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01" + bytes(4) + b"\x02" + bytes(19)
            setup_bundle = matrix.pack("darwin-setup", mutate=artifact(setup, mach))
            self.assertFalse((matrix.compose("setup-data", setup_bundle) / setup).stat().st_mode & 0o111)
            matrix.pack("darwin-as-linux", mutate=artifact(path, mach), status=3, reached="native executable or object")
            matrix.pack("object-as-setup", mutate=artifact(setup, mach[:12] + b"\x01" + mach[13:]),
                        status=3, reached="native executable or object")
            matrix.pack("linux-as-source", mutate=artifact("source/worker", linux), status=3,
                        reached="native executable or object")
            nested = Path(temp) / "nested.tar.xz"
            packet(nested, {path: linux})
            matrix.pack("nested-linux", mutate=artifact("evidence/nested.tar.xz", nested.read_bytes()), status=3,
                        reached="native executable or object")

    def test_detached_matrix(self):
        with tempfile.TemporaryDirectory(prefix="zpoon-object-controls-") as temp:
            Matrix(self, Path(temp).resolve()).exercise()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path)
    parser.add_argument("--approved-base", type=Path)
    parser.add_argument("--isolation", action="store_true")
    args = parser.parse_args()
    if args.record:
        output = args.record.resolve()
        output.mkdir()
        with tempfile.TemporaryDirectory(prefix="zpoon-object-controls-") as temp:
            Matrix(unittest.TestCase(), Path(temp).resolve(), output,
                   args.approved_base and args.approved_base.resolve(), args.isolation).exercise()
    else:
        unittest.main(argv=[sys.argv[0]])
