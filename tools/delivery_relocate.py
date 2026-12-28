#!/usr/bin/env python3
"""Read an issued selection once with Darwin workspace, network and process denial."""
import argparse
import json
from pathlib import Path
import platform
import runpy
import shutil
import subprocess as sp
import sys
import tempfile
import time

CAPSULE = Path(__file__).resolve().with_name("delivery_capsule.py")
c = runpy.run_path(str(CAPSULE))
PROBE = """
import errno, pathlib, socket, subprocess, sys
for name in sys.argv[1:]:
    path = pathlib.Path(name)
    try:
        if path.is_dir():
            list(path.iterdir())
        else:
            path.read_bytes()
    except PermissionError:
        continue
    raise SystemExit('original dependency remained readable: ' + name)
try:
    with socket.socket() as sock:
        sock.settimeout(1)
        sock.connect(('127.0.0.1', 9))
except OSError as error:
    if error.errno not in (errno.EACCES, errno.EPERM):
        raise
else:
    raise SystemExit('network remained available')
try:
    subprocess.run(['/usr/bin/true'], check=True)
except PermissionError:
    pass
else:
    raise SystemExit('external executable unexpectedly available')
"""


def relocate(bundle, pin, output, role, base_path, denials):
    c["require"](platform.system() == "Darwin", "isolated observation requires Darwin sandbox-exec")
    index_path = bundle / "index.json"
    index = c["detached"](index_path, pin, current=False)
    selection = c["dependency_record"](index_path, pin, index, role, base_path)
    output.mkdir()
    original_helper_root = CAPSULE.parent.parent
    denials = sorted({bundle, original_helper_root, *denials,
                      *(Path.home() / name for name in (".cache", ".elan", "Library/Caches")),
                      *((base_path.parent,) if base_path is not None else ())})
    with tempfile.TemporaryDirectory(prefix="zpoon-pair-detached-") as temp:
        root = Path(temp).resolve()
        selected = root / "selected"
        home = root / "home"
        decoy = root / "decoy"
        for path in (selected, home, decoy):
            path.mkdir()
        for name in ("index.json", "capsule.py", *selection["archives"]):
            shutil.copyfile(bundle / name, selected / name)
        extra = []
        if base := selection["base"]:
            folder = root / "selected-base"
            folder.mkdir()
            shutil.copyfile(base_path, folder / "index.json")
            for name in ("capsule.py", *base["archives"]):
                shutil.copyfile(base_path.parent / name, folder / name)
            extra = ["--base", str(folder / "index.json")]
        decoys = ["capsule.py", "hashlib.py", "selection.py", "integrity.py", "review_transport.py"]
        for name in decoys:
            (decoy / name).write_text("raise RuntimeError('ambient import reached')\n")
        python = Path(sys.executable).resolve()
        app = python.parent.parent / "Resources/Python.app/Contents/MacOS/Python"
        interpreters = [python, app] if app.is_file() else [python]
        deny = " ".join("(subpath " + json.dumps(str(path)) + ")" for path in denials)
        other_executables = " ".join(
            "(require-not (literal " + json.dumps(str(path)) + "))" for path in interpreters)
        policy = (f"(version 1)(allow default)(deny network*)(deny file-read* {deny})"
                  f"(deny process-exec (require-all {other_executables}))")
        guard = ["/usr/bin/sandbox-exec", "-p", policy, str(python), "-I", "-S", "-B"]
        probe_paths = [str(path) for path in denials if path.exists()]
        env = dict(HOME=str(home), TMPDIR=str(home), PATH="", LC_ALL="C", PYTHONPATH=str(decoy),
                   PYTHONPYCACHEPREFIX=str(decoy))
        probe = sp.run([*guard, "-c", PROBE, *probe_paths], cwd=selected, env=env, capture_output=True, timeout=6)
        (output / "isolation.stdout").write_bytes(probe.stdout)
        (output / "isolation.stderr").write_bytes(probe.stderr)
        c["require"](probe.returncode == 0 and not probe.stdout and not probe.stderr,
                     "failed denied-access probe: " + probe.stderr.decode(errors="replace"))
        argv = ["capsule.py", "read", "index.json", pin, role, *extra]
        start = time.monotonic()
        with (output / "readback.stdout").open("wb") as stdout, (output / "readback.stderr").open("wb") as stderr:
            result = sp.run([*guard, *argv], cwd=selected, env=env, stdout=stdout, stderr=stderr, timeout=1800)
        elapsed = time.monotonic() - start
    receipt = dict(schema="zpoon.detached-selection-observation.v1", observation="new reader reconsumption, not producer execution",
                   selection=pin, launcher=index["launcher"], role=role, dependencyProjection=selection,
                   platform=platform.system(), machine=platform.machine(), python=sys.version,
                   policy=dict(network="denied", workspaceCacheReads="denied", processExecution="selected Python only",
                               probedDeniedPaths=probe_paths, ambientImportDecoys=sorted(decoys)),
                   commands=[dict(label="isolation", exit=probe.returncode,
                                  argv=[*guard, "-c", PROBE, *probe_paths]),
                             dict(label="readback", exit=result.returncode, argv=[*guard, *argv], seconds=elapsed)])
    for row in receipt["commands"]:
        for stream in ("stdout", "stderr"):
            row[stream] = c["seal"](output / (row["label"] + "." + stream))
    if result.returncode == 0:
        observed = c["decode"](c["read_metadata"](output / "readback.stdout"))
        expected = set(c["ROLE_ORDER"] if role == "pair" else (role,))
        c["require"](observed["role"] == role and observed["selection"] == pin and
                     observed["result"] == "verified" and observed["reports"].keys() == expected and
                     ("join" in observed) == (role == "pair"), "different relocated scope")
        receipt["readerReports"] = {key: value["readers"][0]["sha256"] for key, value in observed["reports"].items()}
        if role == "pair":
            receipt["joinReport"] = observed["join"]["sha256"]
    (output / "relocation.json").write_bytes(c["encoded"](receipt))
    files = {path.name: c["seal"](path) for path in output.iterdir()}
    target = output / "readback.tar.xz"
    c["write_group"](target, output, files, scanned_baseline=False)
    c["validate_seal"](packet := c["seal"](target), c["CAP"])
    (output / "readback-index.json").write_bytes(c["encoded"](dict(archive=packet, files=files)))
    print(c["encoded"](dict(selection=pin, readback=packet, result=result.returncode)).decode(), end="")
    return result.returncode


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("pin")
    parser.add_argument("output", type=Path)
    parser.add_argument("--role", default="pair")
    parser.add_argument("--base", type=Path)
    parser.add_argument("--deny", action="append", type=Path, default=[])
    args = parser.parse_args()
    raise SystemExit(relocate(args.bundle.resolve(), args.pin, args.output.resolve(), args.role,
                              args.base and args.base.resolve(), [path.resolve() for path in args.deny]))
