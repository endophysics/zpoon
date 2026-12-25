"""Physical owners of the Lean sources compiled by this package."""
from pathlib import Path


if __package__:
    from .lean_artifacts import PROJECT_MODULES
else:
    from lean_artifacts import PROJECT_MODULES


PORT_PREFIXES = tuple(prefix for prefix, root in PROJECT_MODULES.items() if root == "vendor")
OWNED_PREFIXES = ("Zcash", *PORT_PREFIXES)


def module_source(package: Path, module: str) -> Path:
    parts = module.split('.')
    owner = package / PROJECT_MODULES.get(parts[0], '')
    return owner.joinpath(*parts).with_suffix('.lean')
