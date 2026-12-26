"""Check retained artifact groups after binding their edges to selected source."""

from collections.abc import Iterable
from pathlib import Path
import re

from lean_artifacts import PACKAGE_MODULES, module_files
from lean_owners import PHYSICAL_PREFIXES
from review_transport import require

_SHA256 = re.compile(r'[0-9a-f]{64}')


def valid_digest(value: object) -> bool:
    return type(value) is str and _SHA256.fullmatch(value) is not None


def _regions(rows, allowed):
    require(type(rows) is list, 'client artifact regions')
    regions = {}
    for row in rows:
        require(type(row) is dict and row.keys() == {'path', 'sha256'}, 'client artifact regions')
        name, digest = row['path'], row['sha256']
        require(type(name) is str and name in allowed and name not in regions and valid_digest(digest),
                'client artifact regions')
        regions[name] = digest
    return regions


def check(bindings: Iterable[dict], *, module_modes: dict[str, bool] | None = None) -> int:
    """Check coherent records; selected split/legacy modes require exact coverage."""
    groups = {}
    for edge in bindings:
        module = edge['module']
        namespace = module.partition('.')[0]
        owner = 'package' if namespace in PHYSICAL_PREFIXES else PACKAGE_MODULES.get(namespace, 'toolchain')
        require(type(edge['artifact_root']) is str and edge['artifact_root'] == owner, 'client artifact owner')
        artifact = edge['artifact']
        require(type(artifact) is str and artifact == module.rsplit('.', 1)[-1] + '.olean', 'client artifact name')
        digest = edge['artifact_sha256']
        require(valid_digest(digest), 'client artifact digest')

        prior = groups.get(module)
        if prior is None:
            allowed = {path.name for suffix, path in module_files(Path(artifact)).items() if suffix != '.olean'}
        else:
            prior_digest, prior_regions, allowed = prior
        regions = _regions(edge['available_regions'], allowed)
        if prior is None:
            if module_modes is not None and module in module_modes:
                required = allowed if module_modes[module] else set()
                require(regions.keys() == required, f'client required artifact regions: {module}')
            groups[module] = digest, regions, allowed
        else:
            require(digest == prior_digest, 'client artifact identity')
            require(regions == prior_regions, 'client region inventory')
    return len(groups)
