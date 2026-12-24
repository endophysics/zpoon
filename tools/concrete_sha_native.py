"""Provisioned SHA lane. A build or transport error is never a behavioral distinction."""
from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile

import concrete_sha_history as history
import concrete_sha_script as script
from historical_mutation import Edit, apply_edit, isolated_lean
from historical_v5_bytes import _strict_equal as equal
from integrity import read_contract
from observations import identity, sha256, source_closure
from qualification import require, run_process
from review_transport import archive_files, load, unique
from source_identity import verify_vendor

TRACE = 'Zcash/Runtime/Historical/ScriptTrace.lean'
MUTATIONS = {
    'ignore': Edit(TRACE, 'def answer ', 'backend.call context (.verify trial digest false)',
                   'backend.call context (.verify trial (digest.set! 0 (digest[0]! ^^^ 1)) false)'),
    'fallback': Edit(TRACE, 'def answer ',
                     'if localSha then backend.callSha signingContext call else backend.call signingContext call',
                     'backend.call signingContext call'),
    # Keep the original site/input echo. A signing request has a CHECKSIG or
    # CHECKMULTISIG site, not OP_HASH256; do not corrupt the signing helper.
    'opcode': Edit('Zcash/Runtime/Historical/ScriptBackend.lean', 'def Backend.callSha ',
                   '| some reply => return reply',
                   '''| some (.hash site .sha256 input _) =>
      return .hash site .sha256 input (Zcash.Primitives.Sha256.hash .empty).val
    | some (.hash site .hash256 input output) =>
      return .hash site .hash256 input (if site.opcode == 0xaa then
        (Zcash.Primitives.Sha256.double .empty).val else output)
    | some reply => return reply'''),
}


def executable(path):
    return dict(identity(path, executable=True), architecture=subprocess.check_output(
        ['file', '-b', str(path)], text=True).strip())


def _wire(path, limit=None):
    lines = path.read_bytes().splitlines()[:limit]
    return [json.loads(line, object_pairs_hook=unique) for line in lines]


def check_faults(root, folder, paired):
    """Re-derive exact fault effects from the healthy schedule, never from mutated outputs."""
    programs = load(paired/'producer.json')
    ids = load(folder/'identities.json')
    equal(set(ids), {'positive', *MUTATIONS}, 'runtime controls')
    sample = (paired/'input.jsonl').read_bytes().splitlines()[0] + b'\n'
    require((folder/'sample.jsonl').read_bytes() == sample, 'wrong signing sample')
    signing = script.records((paired/'local.stdout.jsonl').read_bytes())[0]
    require(signing['execution']['status'] == 'ok', 'missing signing positive')
    truth = signing['sha256d'][0]['output']
    healthy = _wire(paired/'local.provider.jsonl', 4)
    equal(healthy[2][0]['event']['digest'], truth, 'healthy ECDSA request')
    require(healthy[3][0]['result'] is True, 'healthy ECDSA failed')
    direct = script.local_cases()
    require((folder/'opcode.jsonl').read_bytes() == sample + b''.join(map(script.wire, direct)),
            'wrong dispatch control inputs')
    changed, survived = [], []
    for name in ('positive', *MUTATIONS):
        item = ids[name]
        label = 'opcode' if name == 'opcode' else 'sample'
        require(item['inputSha256'] == sha256(folder/(label + '.jsonl')) and
                item['providerSha256'] == programs['provider']['sha256'] and
                item['argv'] == [item['path'], item['proxy'], '--concrete-sha'], 'fault command binding')
        if name == 'positive':
            require(item['sha256'] == programs['probe']['sha256'], 'wrong positive probe')
        else:
            edit = MUTATIONS[name]
            source = root/'lean'/edit.path
            altered = apply_edit(source.read_text(), edit)
            change, = item['changes']
            equal(change, dict(path='lean/' + edit.path, before=sha256(source),
                               after=hashlib.sha256(altered.encode()).hexdigest()), 'wrong mutation')
            require(item['build']['exitCode'] == 0 and item['build']['command'][1:] == ['build', 'script_vm_probe']
                    and item['sha256'] != ids['positive']['sha256'] and
                    item['patch']['sha256'] == sha256(folder/name/'mutation.diff'), 'mutation did not build')
        expected = deepcopy(healthy)
        if name == 'fallback':
            expected[2:2] = _wire(paired/'native.provider.jsonl', 4)[2:4]
            require(expected[2][0]['event']['algorithm'] == 'hash256' and expected[3][0]['result'] == truth,
                    'missing forbidden signing demand')
        if name == 'ignore':
            wrong = bytes([int(truth[:2], 16) ^ 1]).hex() + truth[2:]
            expected[2][0]['event']['digest'] = expected[3][0]['request']['event']['digest'] = wrong
            expected[3][0]['result'] = False
            require(item['exitCode'] == 1 and 'inconsistent Script signing exchanges' in
                    (folder/'ignore.stderr').read_text() and not (folder/'ignore.stdout').stat().st_size,
                    'wrong digest did not reach signing replay')
        else:
            require(item['exitCode'] == 0, 'faulted execution failed before observation')
            observed = script.records((folder/(name + '.stdout')).read_bytes())
            equal(observed[0], signing, name + ' unchanged signing result')
            if name == 'opcode':
                for case, response in zip(direct, observed[1:], strict=True):
                    positive = script.vm.expected(case)
                    event, = positive['events']
                    if event['input']:
                        require(positive['status'] == 'ok', 'unchanged opcode positive failed')
                        event['output'] = script.vm.digest(event['algorithm'], b'').hex()
                        positive['status'] = 'falseTop'
                        changed.append(case['id'])
                    else:
                        survived.append(case['id'])
                    equal(response, positive, 'wrong opcode effect at ' + case['id'])
            else:
                equal(observed, [signing], name + ' exact response')
        equal(_wire(folder/(name + '.provider')), expected, name + ' provider traffic')
    require(survived == ['hash-a8', 'hash-aa'] and len(changed) == 12, 'missing opcode discrimination')
    return dict(ignore='wrong digest at ECDSA; replay rejected', fallback='same output; extra native signing hash',
                opcode=dict(unchanged=survived, falseTop=changed))


def faults(root, folder, paired, provider, lake):
    folder.mkdir()
    sample = (paired/'input.jsonl').read_bytes().splitlines()[0] + b'\n'
    (folder/'sample.jsonl').write_bytes(sample)
    (folder/'opcode.jsonl').write_bytes(sample + b''.join(map(script.wire, script.local_cases())))
    ids = {}
    with tempfile.TemporaryDirectory() as tmp:
        proxy = Path(tmp).resolve()/'provider'
        proxy.write_text('#!/bin/sh\nexec ' + shlex.join([sys.executable, '-B', str(script.HERE), 'record']) + '\n')
        proxy.chmod(0o700)

        def execute(name, package, info):
            # Use the same physical path in argv and the executable identity,
            # including on systems where the temporary root is a symlink.
            probe = (package/'.lake/build/bin/script_vm_probe').resolve(strict=True)
            args = [str(probe), str(proxy), '--concrete-sha']
            source = folder/('opcode.jsonl' if name == 'opcode' else 'sample.jsonl')
            with source.open('rb') as stdin, (folder/(name+'.stdout')).open('xb') as stdout, \
                    (folder/(name+'.stderr')).open('xb') as stderr:
                result = subprocess.run(args, cwd=package, stdin=stdin, stdout=stdout, stderr=stderr, timeout=120,
                                        env=dict(os.environ, SCRIPT_PROVIDER=str(provider),
                                                 SCRIPT_LOG=str(folder/(name+'.provider'))))
            ids[name] = dict(info, **executable(probe), argv=args, proxy=str(proxy), exitCode=result.returncode,
                             inputSha256=sha256(source), providerSha256=sha256(provider))

        execute('positive', root/'lean', {})
        for name, edit in MUTATIONS.items():
            work = folder/name
            work.mkdir()
            info, builds = {}, []
            with isolated_lean(root, work, (edit,), info) as package:
                # Give Lake an independent copy of the real baseline cache, never hard links.
                shutil.copytree(root/'lean/.lake/build', package/'.lake/build')
                run_process(package, work, 'build', [lake, 'build', 'script_vm_probe'], builds,
                            timeout=1200, read_transcript=False)
                execute(name, package, dict(info, build=builds[0]))
    history.save(folder/'identities.json', ids)
    return check_faults(root, folder, paired)


def families(report, observed, controls):
    equal(report['signing'], {k: 16 for k in ('v1', 'v2', 'alias-5', 'alias-2147483647')}, 'signing inventory')
    equal(observed['challenges'], list(history.CHALLENGES), 'history controls')
    require((observed['cases'], observed['accepted']) == (480, 478), 'incomplete mixed history')
    equal(set(controls), set(MUTATIONS), 'missing behavioral distinction')
    return {'paired-script': report['requests'], 'paired-history': observed['cases'],
            'history-challenges': len(observed['challenges']), 'runtime-mutations': len(controls)}


def run(root, output, args):
    require(root == history.ROOT and args.timeout > 0, 'invalid SHA checkout or deadline')
    contract = read_contract(root/'requirements/current-contract.json')['digest']
    equal(contract, args.expected_contract_digest, 'selected contract')
    vendor = verify_vendor(root, load(root/'requirements/vendor-zebra.json')['revision'])
    source = source_closure(root)
    lake = os.environ.get('ZPOON_LAKE', 'lake')
    cases = []
    run_process(root/'lean', output, 'build', [lake, 'build', 'mixed_block_commitments_probe', 'script_vm_probe'], cases)
    actors = root/'lean/.lake/build/bin'
    paths = dict(script=actors/'script_vm_probe', history=actors/'mixed_block_commitments_probe',
                 sha=args.sha_backend, blake=args.blake_backend, native=args.note_tree_backend)
    tools = {role: executable(path.resolve()) for role, path in paths.items()}
    cases[-1].update(sourceSha256=source, contract=contract, vendor=vendor, executables=tools,
                     scriptCapsule=identity(args.script_capsule/'script-vm-capsule.json'))
    paired = output/'script'
    report = script.run(SimpleNamespace(output=paired, probe=paths['script'], provider=paths['native']))
    cases.append(dict(label='paired-script', producer=identity(paired/'producer.json'), observations=report))
    controls = faults(root, output/'faults', paired, paths['native'].resolve(), lake)
    cases.append(dict(label='runtime-mutations', producer=identity(output/'faults/identities.json'), observations=controls))
    history.run(SimpleNamespace(output=output/'history', probe=paths['history'], script_capsule=args.script_capsule,
                                sha_backend=paths['sha'], blake_backend=paths['blake'], note_tree_backend=paths['native'],
                                timeout=args.timeout))
    manifest = output/'history/manifest.json'
    observed = load(manifest)['observations']
    cases.append(dict(label='paired-history', producer=identity(manifest), observations=observed))
    equal({role: executable(path.resolve()) for role, path in paths.items()}, tools, 'native tools changed')
    equal(source, source_closure(root), 'source changed during SHA qualification')
    work = families(report, observed, controls)
    return work, cases, [identity(output/name) for name in sorted(archive_files(output)) if not name.endswith('.log')]
