#!/usr/bin/env python3
"""Run the Lean public collector test with isolated JSONL provider fixtures."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--test', type=Path, required=True, help='freshly built Transport.lean executable')
    p.add_argument('--out', type=Path, required=True, help='new external output directory')
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    paths = []
    for name in ('healthy', 'foreign', 'malformed'):
        path = out / name
        path.write_text('#!' + sys.executable + '\n' + f'''import json, sys
for line in sys.stdin:
    request = json.loads(line)
    if {name!r} == "malformed":
        print("not-json", flush=True)
    else:
        if {name!r} == "foreign": request = {{}}
        print(json.dumps({{"request": request}}, separators=(",", ":"), sort_keys=True, ensure_ascii=False), flush=True)
''')
        path.chmod(0o700)
        paths.append(path)
    cmd = [str(args.test.resolve()), *(str(x) for x in paths)]
    hashes = {str(x): hashlib.sha256(x.read_bytes()).hexdigest() for x in [args.test.resolve(), *paths]}
    (out / 'identity.json').write_text(json.dumps({'command': cmd, 'sha256': hashes}, indent=2) + '\n')
    with (out / 'stdout').open('xb') as stdout, (out / 'stderr').open('xb') as stderr:
        result = subprocess.run(cmd, cwd=ROOT, stdout=stdout, stderr=stderr, timeout=120)
    if result.returncode:
        raise SystemExit(result.returncode)
    print(out)


if __name__ == '__main__':
    main()
