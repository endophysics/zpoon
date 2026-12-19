"""Issuance and detached readback of compiled Lean vector adapter controls."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess

from review_transport import require
from v7_digest_json import encoded, equal, load


def _controls(vectors, roots):
    pairs = [(v, r) for v, r in zip(vectors, roots, strict=True)
             if r['accepted'] and r['stage'] == 'root']
    require(pairs, 'no complete positive vector for lookup controls')
    vector, root = pairs[0]
    calls = vector['calls']
    short = next(i for i, c in enumerate(calls) if len(c[0]) == 16)
    long = next(i for i, c in enumerate(calls) if len(c[0]) == 32)
    require(sum(len(c[0]) == 32 for c in calls) > 1, 'no retained long domain')
    require(calls[-1][2][:40] == root['layers'][-1]['root'], 'last call is not final root')

    def modified():
        return deepcopy(vector)

    missing_domain = modified()
    missing_domain['calls'] = [c for c in calls if len(c[0]) == 16]
    missing = modified()
    missing['calls'].pop(long)
    missing_short = modified()
    missing_short['calls'].pop(short)
    malformed = modified()
    malformed['calls'][short] = ['00']
    wrong_key = modified()
    old = bytes.fromhex(wrong_key['calls'][long][1])
    wrong_key['calls'][long][1] = (old + b'\x00').hex()
    wrong_domain = modified()
    wrong_domain['calls'][long][0] = 'ff' * 16
    truncated = modified()
    truncated['calls'][short][2] = truncated['calls'][short][2][:-2]
    duplicate = modified()
    duplicate['calls'].append(deepcopy(calls[short]))
    surplus = modified()
    # Different input under an existing valid personalization, with a full-width
    # output; its value must not affect interpretation of any consumed key.
    extra = deepcopy(calls[short])
    extra[1] += '00'
    require(all((c[0], c[1]) != (extra[0], extra[1]) for c in calls), 'surplus key collision')
    surplus['calls'].append(extra)
    altered = modified()
    last = bytearray.fromhex(altered['calls'][-1][2])
    last[0] ^= 1
    altered['calls'][-1][2] = last.hex()
    changed_root = deepcopy(root)
    changed_root['accepted'] = False
    changed_root['layers'][-1]['root'] = last[:20].hex()
    return [
        ('missing-domain', missing_domain, 'no long hashes', None),
        ('missing-exact', missing, 'missing exact long hash lookup', None),
        ('missing-exact-short', missing_short, 'missing exact short hash lookup', None),
        ('wrong-exact-key', wrong_key, 'missing exact long hash lookup', None),
        ('wrong-personalization', wrong_domain, 'missing exact long hash lookup', None),
        ('malformed-entry', malformed, 'invalid primitive call', None),
        ('truncated-output', truncated, 'truncated BLAKE output', None),
        ('duplicate-input', duplicate, 'repeated hash input', None),
        ('surplus-unused', surplus, None, root),
        ('restored-exact', vector, None, root),
        ('changed-final-output', altered, None, changed_root),
    ]


def qualify(root, output, binary, vectors, roots, *, run: bool):
    """Run or read back fixed controls; never classify process failure as a kill.

    binary is the compiled v7_pq_vectors executable. Only changed-final-output
    is a construction distinction; absent keys and malformed tables are adapter
    evidence controls. The construction control changes the final full hash
    output, producing a different final root and a false verifier verdict.
    """
    root, output, binary = Path(root), Path(output), Path(binary)
    controls = _controls(vectors, roots)
    path = output / 'vector-controls.json'
    if run:
        env = dict(os.environ, LEAN_ABORT_ON_PANIC='1')
        records = []
        for ident, request, _, _ in controls:
            proc = subprocess.run([str(binary)], input=encoded(request), cwd=root,
                                  env=env, capture_output=True, timeout=60)
            records.append(dict(id=ident, request=request, code=proc.returncode,
                                stdout=proc.stdout.decode(), stderr=proc.stderr.decode()))
        path.write_text(json.dumps(records, sort_keys=True, separators=(',', ':')) + '\n')
    records = load(path)
    require(len(records) == len(controls), 'vector control cardinality')
    entries = []
    for (ident, request, diagnostic, expected), observed in zip(controls, records, strict=True):
        require(set(observed) == {'id', 'request', 'code', 'stdout', 'stderr'} and
                observed['id'] == ident and equal(observed['request'], request), ident + ': wrong request')
        if diagnostic:
            require(observed['code'] != 0 and not observed['stdout'] and diagnostic in observed['stderr'],
                    ident + ': wrong rejection stage')
            outcome = 'rejected'
        else:
            require(observed['code'] == 0 and not observed['stderr'], ident + ': process failure')
            try:
                rows = [json.loads(line) for line in observed['stdout'].splitlines()]
            except ValueError as error:
                raise ValueError(ident + ': malformed response') from error
            require(len(rows) == 1 and equal(rows[0], expected), ident + ': wrong construction observation')
            outcome = 'matched'
        family = 'pq-reconstruction' if ident == 'changed-final-output' else 'pq-evidence'
        entries.append((ident if ident == 'missing-domain' else 'vector-' + ident, family, outcome))
    return entries
