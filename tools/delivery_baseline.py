#!/usr/bin/env python3
"""Recover the approved baseline and the actual six-sibling inspection scope."""
import argparse
from pathlib import Path
import runpy
import shutil
import tempfile

# Load the maintained normal transport directly, including under Python -I -S.
CAPSULE = Path(__file__).resolve().with_name("delivery_capsule.py")
c = runpy.run_path(str(CAPSULE))

DETACHED = {
    "index.json": c["APPROVED_BASE"],
    "capsule.py": "1639ca8dd35557b90310e9c4d3833569b1bb96e5d5fedf9e0d14fa9b477ae838",
    "README.md": "4db3e335e454280afc40e0e4f36b047345953f5440c39ba1224e20c2004a72fb",
    "readback.tar.xz": "c931b69624d9856f01b592858458f989075592178666292a2ff9e2edd9afcf57",
    "readback-index.json": "21b39ded70e3745b21c837eb6c360ea12bb35926ba82bfee9ef79cb0b7882ed6",
    "recipe.tar.xz": "83a13e958edd963c18f0805c52c00f8c9a0b1ae6cceee85c6ddcc27b438a142c",
    "recipe-index.json": "abd2514a311578053a1b5585d3fbdc293cfe26da3299c4e82efbf9ffe073144e",
}
SUBSET = frozenset(("01", "02", "03", "04", "consumer-identities", "root"))
MISSING = frozenset(("main", "nu8", "nu8-2", "prior-common", "prior-history", "prior-main",
                     "prior-nu8", "prior-nu8-prefix", "prior-nu8-runtime"))


def retained_readback(base, index, temporary):
    members = c["decode"](c["read_metadata"](base / "readback-index.json"))
    for row in members.values():
        c["validate_seal"](row, c["CAP"])
    c["extract"](base / "readback.tar.xz", temporary, members)
    receipt = c["decode"](c["read_metadata"](temporary / "relocation.json"))
    selected = DETACHED["index.json"]
    c["require"](receipt["index"] == selected and receipt["networkAndWorkspaceDenied"] is True,
                 "different original relocation")
    for label, row in receipt["observations"].items():
        for stream in ("stdout", "stderr"):
            record = members[label + "." + stream]
            c["require"](record["sha256"] == row[stream + "Sha256"], "different original stream: " + label)
        c["require"](type(row["exit"]) is int and (row["exit"] == 0) == (label in ("01", "pair")),
                     "wrong original disposition: " + label)
        c["require"](row["argv"][:5] == ["python3", "-I", "-S", "-B", "capsule.py"],
                     "different original command: " + label)
    pair = c["decode"](c["read_metadata"](temporary / "pair.stdout"))
    standalone = c["decode"](c["read_metadata"](temporary / "01.stdout"))
    c["require"](pair["selection"] == standalone["selection"] == selected and
                 pair["result"] == standalone["result"] == "verified" and
                 pair["role"] == "pair" and standalone["role"] == "01" and
                 pair["reports"].keys() == set(c["ROLE_ORDER"]) and
                 standalone["reports"] == {"01": pair["reports"]["01"]}, "wrong original readback scope")
    role_receipts = {}
    for name in c["ROLE_ORDER"]:
        row = pair["reports"][name]
        reader, = row["readers"]
        route = index["routes"][name]
        c["require"](row["scope"] == route["scope"] and reader["script"] == "read_roles.py" and
                     reader["sha256"] == c["sha"](reader["stdout"].encode()) == receipt["roles"][name],
                     "different original role observation: " + name)
        if expected := route["steps"][0].get("expect"):
            c["check_report_identity"](c["decode"](reader["stdout"]), expected)
        role_receipts[name] = dict(stdoutSha256=reader["sha256"], archiveNames=route["archives"])
    return dict(observation="prior detached readback of identical bytes; no new producer or replay",
                sha256=DETACHED["readback.tar.xz"], indexSha256=DETACHED["readback-index.json"],
                system=receipt["system"], machine=receipt["machine"], python=receipt["python"],
                roles=role_receipts, dispositions={name: row["exit"] for name, row in receipt["observations"].items()})


def physical_subset(index, complete, subset):
    subset.mkdir()
    roles = {role: row for role, row in index["routes"].items() if set(row["archives"]) <= SUBSET}
    groups = {name: index["archives"][name] for name in sorted(SUBSET)}
    c["require"](roles.keys() == set(c["ROLE_ORDER"][:4]) and set().union(
        *(set(row["archives"]) for row in roles.values())) == SUBSET, "different selected subset closure")
    blocked = {role: dict(status="retained elsewhere", missing=sorted(set(index["routes"][role]["archives"]) - SUBSET))
               for role in c["TRACKS"]}
    blocked["pair"] = dict(status="blocked/not executed", missing=sorted(MISSING))
    result = {key: value for key, value in index.items() if key != "pair"}
    result.update(routes=roles, archives=groups, physicalSubset=dict(base=DETACHED["index.json"], unavailable=blocked),
                  external=["Complete prior selected-pair is retained separately; unavailable in this six-sibling upload."])
    c["inventory"](result)
    for name, row in groups.items():
        target = subset / (name + ".tar.xz")
        shutil.copyfile(complete / target.name, target)
        c["same"](target, row["archive"])
    shutil.copyfile(complete / "capsule.py", subset / "capsule.py")
    pin = c["sha"](raw := c["encoded"](result))
    (subset / "index.json").write_bytes(raw)
    (subset / "DETACHED-SHA256SUMS").write_text(f'{pin}  index.json\n{DETACHED["capsule.py"]}  capsule.py\n')
    return dict(indexSha256=pin, archives=sorted(groups), unavailable=blocked,
                roles={role: dict(status="present", archives=row["archives"]) for role, row in roles.items()},
                observation="only the original role closures and role observations are retained; no standalone subset replay claimed")


def recover(source, output, evidence):
    final = output / "complete"
    physical = output / "inspected-subset"
    c["require"](all(not path.exists() and not path.is_symlink() for path in (final, physical, evidence)),
                 "baseline output already exists")
    with tempfile.TemporaryDirectory(prefix=".baseline-", dir=output) as temp:
        stage = Path(temp).resolve()
        base = stage / "complete"
        base.mkdir()
        for name, pin in DETACHED.items():
            c["regular"](source / name)
            shutil.copyfile(source / name, base / name)
            c["require"](c["digest"](base / name) == pin, "wrong original detached member: " + name)
        detached = "".join(pin + "  " + name + "\n" for name, pin in DETACHED.items())
        c["require"](c["read_metadata"](source / "DETACHED-SHA256SUMS").decode() == detached,
                     "different original detached receipt")
        (base / "DETACHED-SHA256SUMS").write_text(detached)
        index = c["detached"](base / "index.json", DETACHED["index.json"], current=False)
        groups, _ = c["inventory"](index)
        c["require"](groups.keys() == SUBSET | MISSING and index["pair"] == list(c["ROLE_ORDER"]),
                     "different recovered approved archive roster")
        for label, row in sorted(groups.items()):
            filename = label + ".tar.xz"
            c["regular"](source / filename)
            shutil.copyfile(source / filename, base / filename)
            c["same"](base / filename, row["archive"])
        prior = retained_readback(base, index, stage / "receipt")
        subset = physical_subset(index, base, stage / "subset")
        base.rename(final)
        (stage / "subset").rename(physical)
    receipt = dict(schema="zpoon.baseline-custody.v1", baseline=dict(indexSha256=DETACHED["index.json"],
                   launcherSha256=DETACHED["capsule.py"], archives={label: row["archive"] for label, row in groups.items()},
                   roles={role: "present" for role in (*c["ROLE_ORDER"], "pair")}), physicalSubset=subset,
                   priorDetachedReadback=prior)
    with evidence.open("xb") as stream:
        stream.write(c["encoded"](receipt))
    print(c["encoded"](dict(result="recovered", baseline=DETACHED["index.json"], physicalSubset=subset["indexSha256"])).decode(), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "output", "evidence"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    recover(args.source.resolve(), args.output.resolve(), args.evidence.resolve())
