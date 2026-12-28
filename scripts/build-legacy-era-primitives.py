#!/usr/bin/env python3
"""Build the pinned legacy primitive provider, without the legacy daemon."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import sysconfig
import tarfile

ROOT = Path(__file__).resolve().parents[1]
ERA = ROOT / "crates/historical-native/eras"
SCRIPTS = ROOT / "scripts"
BOOST_HASH = "430ae8354789de4fd19ee52f3b1f739e1fba576f0aded0897c3c2bc00fb38778"
SODIUM_HASH = "fb6a9e879a2f674592e4328c5d9f79f082405ee4bb05cb6e679b90afe9e178f4"


def identity(path):
    with path.open("rb") as stream:
        return {"sha256": hashlib.file_digest(stream, "sha256").hexdigest(), "bytes": path.stat().st_size}


def run(command):
    print(shlex.join(command), flush=True)
    subprocess.run(command, check=True)


def main(args):
    sdk, archives, sodium, gmp, openssl, work = map(Path.resolve, (
        args.sdk, args.archives, args.sodium_prefix, args.gmp_prefix, args.openssl_prefix, args.work))
    src = sdk / "src"
    snark = src / "snark/libsnark"
    work.mkdir(parents=True, exist_ok=True)
    archive = archives / f"{sdk.name}.tar.gz"
    boost_archive = archives / "boost_1_70_0.tar.bz2"
    sodium_archive = archives / "libsodium-1.0.15.tar.gz"
    archive_ids = {name.name: identity(name) for name in (archive, boost_archive, sodium_archive)}
    for path, digest in ((boost_archive, BOOST_HASH), (sodium_archive, SODIUM_HASH)):
        if archive_ids[path.name]["sha256"] != digest:
            raise ValueError(f"unexpected archive: {path.name}")
    # Separate extraction, not a mutable system Boost install.
    boost = work / "boost_1_70_0"
    stamp = work / "boost.sha256"
    if not stamp.exists() or stamp.read_text() != BOOST_HASH:
        with tarfile.open(boost_archive) as tar:
            prefixes = tuple(f"{boost.name}/{part}/" for part in ("boost", "libs/filesystem/src"))
            tar.extractall(work, members=(entry for entry in tar if entry.name.startswith(prefixes)), filter="data")
        stamp.write_text(BOOST_HASH)
    # Reuse the supplied SDK tree only when all source and header bytes match
    # the captured archive (the generator also checks its exact edited inputs).
    with tarfile.open(archive, "r:gz") as tar:
        for entry in tar:
            if entry.isfile() and entry.name.startswith(f"{sdk.name}/src/"):
                path = sdk.parent / entry.name
                if tar.extractfile(entry).read() != path.read_bytes():
                    raise ValueError(f"changed pinned source: {entry.name}")
    run([sys.executable, str(SCRIPTS / "legacy-era-sources.py"), str(archive), str(sdk), str(work), "--primitives-only"])
    cxx = os.environ.get("CXX", "clang++")
    cc = os.environ.get("CC", "clang")
    sections = ["-ffunction-sections", "-fdata-sections"]
    link_sections = "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"
    common = ["-O1", "-fwrapv", "-fno-strict-aliasing", *sections]
    flags = ["-std=c++14", *common, "-DNO_PROCPS", "-DSTATIC", "-DCURVE_ALT_BN128", "-DBINARY_OUTPUT",
             "-DMONTGOMERY_OUTPUT", "-DBOOST_SPIRIT_THREADSAFE", "-DBOOST_FILESYSTEM_STATIC_LINK",
             "-DZPOON_LEGACY_PRIMITIVES_ONLY", "-include", "cstdint", "-include", "algorithm",
             *[f"-I{x}" for x in (src, src / "secp256k1/include", src / "univalue/include", snark.parent,
                                  snark, sodium / "include", gmp / "include", boost, ERA)]]
    if sys.platform != "darwin":
        flags += ["-DHAVE_ENDIAN_H", *[f"-DHAVE_DECL_{order}{width}=1" for order in ("HTOLE", "HTOBE")
                                      for width in (16, 32, 64)],
                  *[f"-DHAVE_DECL_{order}{width}TOH=1" for order in ("BE", "LE") for width in (16, 32, 64)]]

    pinned = ["arith_uint256.cpp", "uint256.cpp", "utilstrencodings.cpp", "consensus/params.cpp", "consensus/upgrades.cpp",
              "primitives/block.cpp", "pubkey.cpp", "pow.cpp", "crypto/equihash.cpp", "crypto/ripemd160.cpp",
              "crypto/sha1.cpp", "crypto/sha256.cpp", "crypto/sha512.cpp", "script/interpreter.cpp", "script/script.cpp",
              "support/cleanse.cpp", "zcash/Proof.cpp", "zcash/util.cpp", "univalue/lib/univalue.cpp", "univalue/lib/univalue_read.cpp",
              "univalue/lib/univalue_write.cpp"]
    sources = [*(src / name for name in pinned), ERA / "legacy_era_adapter.cpp", ERA / "legacy_primitives_logging.cpp",
               *(work / name for name in ("legacy_observed_joinsplit.cpp", "legacy_sprout_tree.cpp", "legacy_transaction.cpp",
                                          "legacy_sigops.cpp", "legacy_allocation.cpp")),
               *sorted((boost / "libs/filesystem/src").glob("*.cpp")),
               *sorted((snark / "algebra/curves/alt_bn128").glob("*.cpp")), snark / "common/profiling.cpp",
               snark / "common/utils.cpp", snark / "gadgetlib1/constraint_profiling.cpp"]
    commands = []
    objects = []
    cache = work / "objects"
    cache.mkdir(exist_ok=True)

    def compile_source(item):
        command, target, dep = item
        stamp = target.with_suffix(".json")
        argv = json.dumps(command)
        if target.exists() and dep.exists() and stamp.exists() and stamp.read_text() == argv:
            inputs = shlex.split(dep.read_text().replace("\\\n", " ").split(":", 1)[1])
            if all(Path(path).stat().st_mtime_ns < target.stat().st_mtime_ns for path in inputs):
                return
        run(command)
        stamp.write_text(argv)

    def object_for(source, compiler, extra):
        target = cache / f"{source.stem}.o"
        dep = target.with_suffix(".d")
        command = [compiler, *extra, "-MMD", "-MF", str(dep), "-c", str(source), "-o", str(target)]
        objects.append(target)
        commands.append((command, target, dep))

    for source in sources:
        extra = ["-DNO_PT_COMPRESSION=1", "-fstack-protector-all"] if source.is_relative_to(snark) else []
        if source.name == "legacy_era_adapter.cpp":
            # The pinned stream headers include Boost.Thread. This process
            # never uses its optional date-time overloads.
            extra += ["-DBOOST_THREAD_DONT_USE_DATETIME"]
        elif source.name == "cleanse.cpp":
            extra += [f"-I{openssl / 'include'}"]
        object_for(source, cxx, [*flags, *extra])
    secp = src / "secp256k1"
    object_for(secp / "src/secp256k1.c", cc, [*common, f"-I{secp}", f"-I{secp / 'src'}", "-DUSE_NUM_NONE",
               "-DUSE_FIELD_10X26", "-DUSE_SCALAR_8X32", "-DUSE_FIELD_INV_BUILTIN", "-DUSE_SCALAR_INV_BUILTIN",
               "-DENABLE_MODULE_RECOVERY"])
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_source, commands))
    exe = work / "historical-era-legacy"
    lib = [sodium / "lib/libsodium.a", gmp / "lib/libgmpxx.a", gmp / "lib/libgmp.a", openssl / "lib/libcrypto.a"]
    link = [cxx, link_sections, *map(str, objects + lib), "-pthread", "-o", str(exe)]
    run(link)
    record = {"target": sysconfig.get_platform(), "compiler": subprocess.check_output([cxx, "--version"], text=True),
              "archives": archive_ids, "compile": [cmd for cmd, _, _ in commands], "link": link,
              "libraries": {str(path): identity(path) for path in lib}, "program": identity(exe),
              "generated": {path.name: identity(path) for path in sources if path.parent == work},
              "inputs": {str(path.relative_to(ROOT)): identity(path) for path in (
                  Path(__file__).resolve(), SCRIPTS / "legacy-era-sources.py", *(ERA / name for name in (
                      "legacy_era_adapter.cpp", "legacy_phgr_observation.hpp", "legacy_primitives_parameters.hpp",
                      "legacy_primitives_logging.cpp", "legacy_script_job.hpp", "transaction_projection.hpp", "adapter_common.hpp")))}}
    (work / "build.json").write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("sdk", "archives", "sodium_prefix", "gmp_prefix", "openssl_prefix", "work"):
        parser.add_argument(arg, type=Path)
    main(parser.parse_args())
