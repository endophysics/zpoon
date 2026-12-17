"""Challenge the same prerequisite checks on issue and detached consumption.

These are stale-artifact experiments, not claims about compiled mutants. The
positive build is never edited; no archived executable is run by a reader.
"""
from copy import deepcopy
from pathlib import Path
import shutil
import tempfile

import concrete_blake_build as build
from historical_mutation import Edit, apply_edit
from historical_v5_bytes import _expect_refusal, _strict_equal as equal
from observations import canonical_hash
from qualification import require

EDITS = {
    'stale-adapter': Edit('Zcash/Validation/Historical/ConcreteBlakeExec.lean', 'def exchange (',
                          'hash request.personalization request.input', 'hash request.personalization ByteArray.empty'),
    'stale-dispatch': Edit('Zcash/Runtime/Historical/MixedBlockProbe.lean', 'private def finish (',
                           'if concrete then History.concreteExchange else backend.exchange', 'backend.exchange'),
}
CASES = (*EDITS, 'foreign-mixed_probe', 'foreign-nu8_probe', 'omit-build', 'omit-integrity', 'replace-build',
         'replace-integrity', 'stale-closure', 'foreign-audit-module', 'foreign-interpreter', 'foreign-linked',
         'foreign-toolchain', 'foreign-export', 'foreign-import-path')


def exercise(root, output, deps, contract, record, export):
    rejected = {}

    def reject(name, reason, action):
        message = _expect_refusal(action, name)
        require(reason in message, name + ' failed for the wrong reason: ' + message)
        rejected[name] = dict(reason=message)

    # Keep the accepted Lake tree and binaries intact. Change actual first-party
    # bytes in a separate source view, then remeasure it, not just its metadata.
    work = output / 'build'
    staged = build.inputs(work)
    with tempfile.TemporaryDirectory() as temp:
        candidate = Path(temp)
        for name in record['inputs']:
            path = candidate / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / name, path)
        for label, edit in EDITS.items():
            name = 'lean/' + edit.path
            path = candidate / name
            original = path.read_text()
            path.write_text(apply_edit(original, edit))
            changed = build.inputs(candidate)
            require([k for k in changed if changed[k] != staged[k]] == [name], 'unrelated build mutation')
            reject(label, 'stale build source.' + name, lambda: build._sources(record, changed, staged))
            rejected[label].update(source=name, before=staged[name], after=changed[name])
            path.write_text(original)

    original = Path(deps['output'])
    for key, donor in (('mixed_probe', 'nu8_probe'), ('nu8_probe', 'mixed_probe')):
        # Preserve the expected path and basename; change the payload identity.
        programs = dict(deps['programs'])
        programs[key] = programs[donor] | {'path': programs[key]['path']}
        reject('foreign-' + key, 'unbound executable: ' + key,
               lambda: build._programs(work, original, record, programs))

    def require_pair(b, e):
        build._prerequisite(b, e, deps, contract)

    reject('omit-build', 'missing or foreign build receipt', lambda: require_pair(None, export))
    reject('omit-integrity', 'missing or foreign integrity receipt', lambda: require_pair(record, None))
    reject('replace-build', 'integrity export from another build',
           lambda: require_pair(dict(record, commands=record['commands'][:-1]), export))
    reject('replace-integrity', 'integrity export from another build',
           lambda: require_pair(record, dict(export, buildSha256=canonical_hash(export))))
    reject('stale-closure', 'stale build source closure',
           lambda: build._prerequisite(record, export, dict(deps, sourceSha256=canonical_hash(staged)), contract))
    for case, role in (('foreign-audit-module', 'audit'), ('foreign-interpreter', 'interpreted'),
                       ('foreign-linked', 'linked')):
        artifacts = deepcopy(record['artifacts'])
        entries = artifacts[role]
        first, second = list(entries)[:2]
        entries[first] = entries[second]
        reject(case, 'foreign audit imports',
               lambda: require_pair(record, dict(export, importsSha256=canonical_hash(artifacts))))
    reject('foreign-toolchain', 'different build toolchain',
           lambda: build._prerequisite(record, export, dict(deps, toolchains={}), contract))
    for name, reason, change in (
        ('foreign-export', 'stdout', dict(stdout=record['commands'][0]['stdout'])),
        ('foreign-import-path', 'env.LEAN_PATH',
         dict(env=export['command']['env'] | {'LEAN_PATH': str(Path(deps['root']) / build.LIB)})),
    ):
        replaced = dict(export, command=export['command'] | change)
        reject(name, 'fresh export launch.' + reason, lambda: build._launches(output, original, record, replaced))
    equal(sorted(rejected), sorted(CASES), 'build challenge identities')
    return rejected
