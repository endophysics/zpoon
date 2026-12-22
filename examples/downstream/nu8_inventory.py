#!/usr/bin/env python3
"""Check the reviewed opt-in consumer inventory before building NU8Consumer."""

from pathlib import Path
import re
import sys
import tomllib

# Identities, not a count: substitutions require an intentional review here.
REVIEWED = frozenset({
    "V7Envelope", "V7Shielded", "V7Transparent", "V7Digests", "TypedCoins",
    "V7Legacy", "V7PQ", "V7Block", "NU8Policy", "NU8Acceptance", "V7State",
    "Zip219", "FeesNsm", "NU8DeploymentSelection",
})


def check(directory: Path) -> None:
    config = tomllib.loads((directory / "lakefile.toml").read_text())
    libraries = [entry["name"] for entry in config.get("lean_lib", [])]
    for name in REVIEWED | {"NU8Consumer"}:
        if libraries.count(name) != 1:
            raise ValueError(f"expected exactly one Lake library: {name}")
        if not (directory / f"{name}.lean").is_file():
            raise ValueError(f"missing consumer source: {name}")
    defaults = set(config.get("defaultTargets", []))
    if defaults & (REVIEWED | {"NU8Consumer"}):
        raise ValueError("experimental consumers must remain opt-in")
    source = (directory / "NU8Consumer.lean").read_text()
    # Do not let an import inside a block comment satisfy the inventory.
    if "/-" in source or "-/" in source:
        raise ValueError("aggregate must not contain block comments")
    imports = re.findall(r"^[ \t]*(?:public[ \t]+)?import[ \t]+([A-Za-z][A-Za-z0-9_.]*)[ \t]*$", source, re.MULTILINE)
    if len(imports) != len(REVIEWED) or set(imports) != REVIEWED:
        raise ValueError(f"experimental consumer imports differ: missing={sorted(REVIEWED - set(imports))}, extra={sorted(set(imports) - REVIEWED)}")


def main() -> None:
    directory = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent
    check(directory)
    print(f"NU8 consumer inventory: {len(REVIEWED)} reviewed examples")


if __name__ == "__main__":
    main()
