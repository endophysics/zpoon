#!/usr/bin/env python3
"""Run as: /absolute/python3 -I -S -B tools/sprout_tree_bootstrap.py ROOT --seal SHA256."""

from hashlib import sha256
import json
from pathlib import Path
import sys


def main() -> None:
    if len(sys.argv) != 4 or sys.argv[2] != "--seal":
        raise SystemExit(__doc__)
    root = Path(sys.argv[1]).resolve(strict=True)
    manifest_bytes = (root / "manifest.json").read_bytes()
    if sha256(manifest_bytes).hexdigest() != sys.argv[3]:
        raise SystemExit("stale or foreign outer manifest")
    manifest = json.loads(manifest_bytes)["files"]
    tools = root / "tools"
    required = ("mixed_block_reference", "sprout_tree_bootstrap", "sprout_tree_cases", "sprout_tree_history",
                "sprout_tree_read", "sprout_tree_reference", "zip229_reference", "zip244_reference")
    for module in required:
        path = tools / (module + ".py")
        if path.is_symlink() or path.resolve().parent != tools:
            raise SystemExit("non-local reader dependency: " + module)
        raw = path.read_bytes()
        identity = {"sha256": sha256(raw).hexdigest(), "bytes": len(raw)}
        if manifest.get(str(path.relative_to(root))) != identity:
            raise SystemExit("unsealed reader dependency: " + module)
    sys.path.insert(0, str(tools))
    from sprout_tree_read import readback, wire
    sys.stdout.buffer.write(wire(readback(root, sys.argv[3])))


if __name__ == "__main__":
    main()
