"""Exercise the two archived CScript implementations, not a local recounter.

The Script translation unit and header are original. Supply dependency-only
headers (prevector, endian and uint256, etc.) from the Cargo-locked C++ tree;
no full node, parameters, or unqualified local SDK is required.
"""
import os
from pathlib import Path
import shutil
import sys
import tarfile

from observations import identity
from qualification import require, run_process
import script_sigops_reference as ref

ARCHIVES = {
    '0512e9eb00f97172346e0fac854625d59771e4f7': '715b82587097c760fb0d491bfe3e1f4717215ceadabe7598807d44fc9081119f',
    '6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d': 'f821bdd35612b030c977798cbd13038cc6972eca925d9a66b979f0eb6993ca54',
}
CRATE = '116784efd8b8fbf7ff3617a27654f79a495849381c616933ea7cb5c194bf9885'


def archive(archives, rev):
    path = archives / f'zcash-{rev}.tar.gz'
    require(identity(path)['sha256'] == ARCHIVES[rev], f'wrong historical archive: {rev}')
    return path


def support_archive():
    cache = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo')) / 'registry/cache'
    for path in sorted(cache.glob('*/libzcash_script-0.2.0.crate')):
        if identity(path)['sha256'] == CRATE:
            return path
    raise FileNotFoundError('missing locked libzcash_script 0.2.0 Cargo archive')


def expected():
    rows = ref.cases()
    ref.check_inventory(rows)
    results = []
    for case in rows:
        row = ref.expected(case)
        results.append(f"{case['id']} {row['legacy']} {row['accurate']} {(row['redeem'] or {}).get('count', 0)}")
    return results


def run(root, out, archives):
    out.mkdir()
    driver = root / 'tests/script_sigops_observe.cpp'
    compiler = Path(shutil.which(os.environ.get('CXX', 'c++'))).resolve(strict=True)
    crate = support_archive()
    support = out / 'support'
    with tarfile.open(crate) as src:
        base = 'libzcash_script-0.2.0/depend/zcash/src/'
        for entry in src:
            if entry.isfile() and entry.name.startswith(base) and entry.name.endswith(('.h', '/uint256.cpp', '/util/strencodings.cpp')):
                relative = Path(entry.name.removeprefix(base))
                require('..' not in relative.parts and not relative.is_absolute(), 'header traversal')
                path = support / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(src.extractfile(entry).read())
    shutil.copyfile(support / 'util/strencodings.h', support / 'utilstrencodings.h')
    query = out / 'cases.txt'
    query.write_text(''.join(f"{c['id']}:{c['script']}:{c['lock']}\n" for c in ref.cases()))
    observations = {}
    for rev in ARCHIVES:
        package = archive(archives, rev)
        case = out / rev
        case.mkdir()
        with tarfile.open(package) as src:
            for name in ('script.cpp', 'script.h'):
                (case / name).write_bytes(src.extractfile(f'zcash-{rev}/src/script/{name}').read())
        flags = ['-std=c++17', '-O2', '-ffunction-sections', '-fdata-sections', '-DHAVE_DECL_STRNLEN=1',
                 '-Wl,-dead_strip' if sys.platform == 'darwin' else '-Wl,--gc-sections']
        binary = case / 'observe'
        launches = []
        run_process(case, case, 'compile', [str(compiler), *flags, '-I.', '-I' + str(support),
                    'script.cpp', str(support / 'uint256.cpp'), str(support / 'util/strencodings.cpp'),
                    str(driver), '-o', str(binary)], launches, timeout=30)
        _, stdout, _ = run_process(case, case, 'execute', [str(binary)], launches, timeout=10, stdin=query)
        rows = Path(stdout).read_text().splitlines()
        require(rows == expected(), f'{rev}: original CScript observations differ; see {stdout}')
        observations[rev] = dict(rows=rows, launches=launches, dependencies=[identity(path) for path in
            (package, crate, compiler, driver, case / 'script.cpp', case / 'script.h', binary, query)])
    return observations
