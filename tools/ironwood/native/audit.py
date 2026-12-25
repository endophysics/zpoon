#!/usr/bin/env python3
"""Check retained native observations; --seal records their exact inventory."""

import argparse
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from campaign import campaign_records, read_json, require, same_json, sha, write_json


MANIFEST = "manifest.json"


def inventory(root):
    files = {}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), "capsule contains a symlink")
        if path.is_file() and path != root / MANIFEST:
            data = path.read_bytes()
            files[path.relative_to(root).as_posix()] = {"sha256": sha(data), "size": len(data)}
    return files


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("--seal", action="store_true")
    args = p.parse_args()
    path = args.root / MANIFEST
    files = inventory(args.root)
    if args.seal:
        require(not path.exists(), "capsule already sealed")
        totals = campaign_records(args.root / "evidence")
        write_json(path, {"schema": "zpoon-ironwood-native-evidence-v1", "files": files, "totals": totals})
    else:
        manifest = read_json(path)
        require(manifest["schema"] == "zpoon-ironwood-native-evidence-v1", "wrong capsule schema")
        require(files.keys() == manifest["files"].keys(), "capsule has missing or unindexed objects")
        for name, identity in files.items():
            require(same_json(manifest["files"][name], identity), f"changed evidence object: {name}")
        totals = campaign_records(args.root / "evidence")
        require(same_json(manifest["totals"], totals), "native counter inventory differs")
    print(totals)


if __name__ == "__main__":
    main()
