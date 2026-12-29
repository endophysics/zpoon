"""Run or offline-check one original NU8 owned Lean/native comparison."""
import argparse
from contextlib import ExitStack
from dataclasses import replace
import json
import os
from pathlib import Path
import platform
import re
import select
import shlex
from shutil import copyfile
import subprocess
from threading import Lock
from time import monotonic

from lean_artifacts import PROJECT_MODULES, checked_lean_toolchain
from lean_header import imports_from, read_header
from nu8_acceptance_exact import exact
from nu8_parallel_batch_focus import ORIGINALS, _original
from nu8_parallel_batch_owner import Plan, Session, WorkerError, canonical, checked_result, lean_frame
from review_transport import digest, load, require, unique

ROOT = Path(__file__).resolve().parents[1]
CRATE = Path('tools/nu8_spend_batch')
WORKER = Path('Tests/NU8LocalSpendWorker.lean')
RUST_FILES = ('Cargo.toml', 'Cargo.lock', 'src/main.rs', 'src/compare.rs', 'src/entropy.rs', 'src/tests.rs')
NATIVE_ACTOR = 'native-linux-x86_64'
TIMEOUT = 45
MAX_FRAME = 64 * 1024


class Frames:
    """One owned, ordered NDJSON pipe with bounded frames and deadlines."""

    def __init__(self, process, request_log, reply_log):
        self.process, self.request_log, self.reply_log = process, request_log, reply_log
        self.buffer = bytearray()
        self.lock = Lock()
        self.retired = False
        os.set_blocking(process.stdin.fileno(), False)
        os.set_blocking(process.stdout.fileno(), False)

    def __call__(self, request):
        with self.lock:
            if self.retired:
                raise WorkerError('transport-retired')
            complete = False
            try:
                response = self._exchange(request)
                if 'invocation' in request:
                    checked_result(request, response)
                complete = True
                return response
            except OSError as err:
                raise WorkerError('transport-io') from err
            except ValueError as err:
                raise WorkerError('transport-frame') from err
            finally:
                # A partially written request or unread reply may still reach
                # the pipe. Never let a later exchange inherit that channel.
                if not complete:
                    self.retired = True

    def _exchange(self, request):
        encoded = canonical(request) + b'\n'
        self.request_log.write(encoded)
        self.request_log.flush()
        deadline = monotonic() + TIMEOUT
        incoming, outgoing = self.process.stdout.fileno(), self.process.stdin.fileno()
        sent = 0
        while sent < len(encoded):
            if not select.select([], [outgoing], [], max(0, deadline - monotonic()))[1]:
                raise WorkerError('transport-timeout')
            sent += os.write(outgoing, memoryview(encoded)[sent:])
        while (stop := self.buffer.find(b'\n')) < 0:
            if len(self.buffer) >= MAX_FRAME:
                raise WorkerError('transport-frame')
            if not select.select([incoming], [], [], max(0, deadline - monotonic()))[0]:
                raise WorkerError('transport-timeout')
            part = os.read(incoming, min(4096, MAX_FRAME - len(self.buffer)))
            if not part:
                raise WorkerError('transport-eof')
            self.buffer.extend(part)
        row = self.buffer[:stop + 1]
        del self.buffer[:stop + 1]
        self.reply_log.write(row)
        self.reply_log.flush()
        response = json.loads(row, object_pairs_hook=unique)
        if not isinstance(response, dict):
            raise WorkerError('transport-frame')
        return response

    def close(self):
        with self.lock:
            retired = self.retired
            self.retired = True
            if retired:
                self.process.kill()
            self.process.stdin.close()
            try:
                self.process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()
            try:
                if not retired:
                    require(self.process.returncode == 0 and not self.buffer and not self.process.stdout.read(),
                            'worker failed or emitted an unassociated frame')
            finally:
                self.process.stdout.close()


def _launch(stack, capture, lane, command, cwd):
    err = stack.enter_context((capture / (lane + '.stderr')).open('wb'))
    requests = stack.enter_context((capture / (lane + '.requests')).open('wb'))
    replies = stack.enter_context((capture / (lane + '.replies')).open('wb'))
    p = subprocess.Popen(command, cwd=cwd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err)
    frames = Frames(p, requests, replies)
    stack.callback(frames.close)
    return frames


def _sources(source):
    files = [Path('toolchains.lock.toml'), *(CRATE / path for path in RUST_FILES)]
    # Seal the reader's transitive Python dependencies without importing any
    # module from the candidate source tree.
    files += [Path('tools') / (name + '.py') for name in (
        'bonsai_session', 'delivery_batch', 'fees_cases', 'fees_reference', 'historical_capture',
        'historical_note_tree_reference', 'historical_nu5_evidence', 'historical_nu63_evidence',
        'historical_nu6_evidence', 'historical_v5_bytes', 'integrity', 'ironwood_recovery_reference',
        'lean_artifacts', 'lean_header', 'lean_owners', 'mixed_block_reference', 'mutation_module_closure',
        'nu8_acceptance_audit', 'nu8_acceptance_bundles', 'nu8_acceptance_campaign', 'nu8_acceptance_exact',
        'nu8_acceptance_identity', 'nu8_acceptance_negatives', 'nu8_acceptance_projection',
        'nu8_acceptance_reader', 'nu8_acceptance_reader_controls', 'nu8_acceptance_scripts',
        'nu8_acceptance_stages', 'nu8_acceptance_trees', 'nu8_deployment_reference', 'nu8_funded_prefix_mine',
        'nu8_funded_prefix_verify', 'nu8_header_provider', 'nu8_local_spend_batch_checks',
        'nu8_parallel_batch', 'nu8_parallel_batch_focus',
        'nu8_parallel_batch_owner', 'nu8_parallel_batch_session', 'nu8_parallel_batch_session_tests',
        'nu8_recoverable', 'nu8_suffix', 'observations', 'offline_config', 'orchard_action_reference',
        'pallas/historical_checked', 'pallas/history_cases', 'qualification', 'redpallas/nu8_route_compare',
        'redpallas/primitive', 'review_transport', 'sapling_reference', 'sapling_tree_component',
        'sapling_tree_reference', 'sapling_tree_vectors', 'script_sigops_reference', 'source_identity',
        'sprout_cases', 'typed_coin_cases', 'typed_coin_legacy', 'typed_coin_mutations',
        'typed_coin_qualification', 'typed_coin_reference', 'typed_coin_review', 'upgrade_identities',
        'v5_cases', 'v6_reference', 'v7_action_observer', 'v7_authorization_cases',
        'v7_authorization_evidence', 'v7_authorization_faults', 'v7_authorization_mutations',
        'v7_authorization_qualification', 'v7_authorization_reference', 'v7_block_reference',
        'v7_digest_audit', 'v7_digest_cases', 'v7_digest_json', 'v7_digest_mutations',
        'v7_digest_preservation', 'v7_digest_qualification', 'v7_digest_reference', 'v7_digest_review',
        'v7_legacy_cases', 'v7_legacy_reference', 'v7_native_mutations', 'v7_pq_reference',
        'v7_reference', 'v7_shielded_cases', 'v7_shielded_reference', 'v7_state_tree_reference',
        'v7_transparent_cases', 'v7_transparent_reference', 'zip229_reference', 'zip244_reference')]
    files += [Path('lean') / name for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')]
    # Include the actual import graph, including private and interpreter edges.
    # External packages are identified by the locked manifest in both environments.
    pending = ['.'.join(WORKER.with_suffix('').parts), 'Tests.NU8OwnedReadback']
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        owner = PROJECT_MODULES.get(module.partition('.')[0])
        if owner is not None:
            path = Path('lean', owner, *module.split('.')).with_suffix('.lean')
            files.append(path)
            pending.extend(imports_from(read_header((source / path).read_text()), module))
    require(Path('lean') / WORKER in files, 'Lean worker source must be present')
    return {str(p): digest(source / p) for p in sorted(files)}


def _plans(original):
    local = Plan.from_trial(original, 'conditional', 2, 0)
    yield 'same-draw-comparison', Plan.from_trial(original, 'audit', 2, 2, 'compare'), [True, True], [2], None
    yield 'local-conditional', local, [True, True], [2], None
    yield 'strict-underquota', Plan.from_trial(original, 'audit', 1, 1), [True, True], [], 'quota'
    for pos in range(2):
        request = json.loads(local.request)
        request['quota'] = 2
        request['members'][pos]['message'] = request['members'][1-pos]['message']
        truth = [i != pos for i in range(2)]
        yield f'wrong-message-{pos}', replace(local, request=canonical(request), source_kind='primitive-control'), truth, [2], None
    request = json.loads(local.request)
    request.update(mode='audit', quota=2)
    member = request['members'][1]
    member['signature'] = member['signature'][:64] + 'ff' * 32
    yield 'malformed-after-valid-prefix', replace(local, request=canonical(request), source_kind='primitive-control'), [True, False], [1], None
    request = json.loads(local.request)
    request.update(width=1, quota=1)
    first, second = request['members']
    first['message'], second['message'] = second['message'], first['message']
    yield 'later-fallback-quota', replace(local, request=canonical(request), source_kind='primitive-control'), [False, False], [1, 1], 'quota'
    yield 'last-slot', Plan.from_trial(original, 'conditional', 1, 0), [True, True], [1], 'attempt-budget'
    yield 'deterministic-continuation', Plan.from_trial(original, 'serial', 1, 2), [True, True], [], None


def _seal_directory(out):
    return {p.name: digest(p) for p in sorted(out.iterdir()) if p.is_file() and p.name != 'run.json'}


def _command_identity(cwd, name):
    path = Path(subprocess.check_output(['elan', 'which', name], cwd=cwd, text=True).strip()).resolve()
    return dict(binary=path.name, sha256=digest(path), version=subprocess.check_output([path, '--version'], cwd=cwd, text=True).strip())


def run(out, retained, v7, native_host, native_program):
    require(out.is_dir() and (out / NATIVE_ACTOR).is_file() and (out / 'native-build.log').is_file(), 'pre-stage native build log and Linux executable')
    require(not (out / 'run.json').exists(), 'use a fresh pilot evidence directory')
    for name in ORIGINALS:
        copyfile(retained / name, out / name)
    original = _original(out)
    require(digest(v7 / 'cases/h601.raw') == digest(out / 'h601.raw'), 'retained V7 and H601 originals differ')
    lean_cwd = ROOT / 'lean'
    lean_command = ['lake', '--offline', 'env', 'lean', '--run', str(WORKER)]
    native_program = shlex.quote(native_program)
    native_command = ['ssh', native_host, f'uname -sm >&2 && sha256sum {native_program} >&2 && exec {native_program} --compare']
    launches = dict(lean=dict(argv=lean_command, cwd='lean', system=platform.system(), machine=platform.machine(),
                              executables={name: _command_identity(lean_cwd, name) for name in ('lake', 'lean')}),
                    native=dict(argv=native_command, system='Linux', machine='x86_64',
                                sha256=digest(out / NATIVE_ACTOR)))
    session = Session(8)
    groups = []
    with ExitStack() as stack:
        lean = _launch(stack, out, 'lean', lean_command, lean_cwd)
        for name, plan, _, _, _ in _plans(original):
            handle = session.select(plan)
            if plan.lane == 'compare':
                with ExitStack() as native_stack:
                    native = _launch(native_stack, out, 'native', native_command, ROOT)
                    report = session.run(handle, lean, native)
            else:
                report = session.run(handle, lean)
            groups.append(dict(name=name, report=report))
    session.close()
    data = dict(format=2, sources=_sources(ROOT), files=_seal_directory(out), launches=launches,
                v7_source=dict(file='cases/h601.raw', sha256=digest(v7 / 'cases/h601.raw')),
                transcript=session.transcript(), groups=groups)
    (out / 'run.json').write_bytes(canonical(data) + b'\n')
    return check(out)


class _ReadFrames:
    def __init__(self, out, lane):
        requests = (out / (lane + '.requests')).read_bytes().splitlines()
        replies = (out / (lane + '.replies')).read_bytes().splitlines()
        require(len(requests) == len(replies), 'missing worker frames')
        self.rows = iter(zip(requests, replies, strict=True))

    def __call__(self, request):
        pair = next(self.rows, None)
        require(pair is not None and pair[0] == canonical(request), 'unassociated worker request')
        return json.loads(pair[1], object_pairs_hook=unique)

    def expect(self, request, response, label):
        exact(self(request), response, label)

    def end(self):
        require(next(self.rows, None) is None, 'unassociated worker frames')


def _identity(out, source, data):
    lean, native = (data['launches'][name] for name in ('lean', 'native'))
    binaries = lean['executables']
    require(lean['argv'] == ['lake', '--offline', 'env', 'lean', '--run', str(WORKER)] and lean['cwd'] == 'lean'
            and set(binaries) == {'lake', 'lean'} and binaries['lean']['sha256'] != binaries['lake']['sha256']
            and all(name == entry['binary'] and re.fullmatch('[0-9a-f]{64}', entry['sha256'])
                    for name, entry in binaries.items()), 'Lean launch identity')
    version = binaries['lean']['version']
    pin = checked_lean_toolchain(source, version)
    target = {('Darwin', 'arm64'): r'arm64-apple-darwin\d+(?:\.\d+)*',
              ('Linux', 'x86_64'): 'x86_64-unknown-linux-gnu'}.get((lean['system'], lean['machine']))
    release = re.escape(pin['release'].removeprefix('v'))
    commit = pin['source_commit']
    require(target and re.fullmatch(rf'Lean \(version {release}, {target}, commit {commit}, Release\)', version),
            'Lean compiler target or build identity')
    require(re.fullmatch(rf'Lake version [^ ]+\+{commit[:7]} \(Lean version {release}\)', binaries['lake']['version']),
            'Lake build identity')
    with (out / NATIVE_ACTOR).open('rb') as stream:
        header = stream.read(20)
    require(header[:6] == b'\x7fELF\x02\x01' and header[18:20] == b'\x3e\x00', 'native launch architecture')
    require(native['system'] == 'Linux' and native['machine'] == 'x86_64' and len(native['argv']) == 3
            and native['argv'][0] == 'ssh' and native['argv'][2].endswith(' --compare')
            and native['sha256'] == digest(out / NATIVE_ACTOR), 'Linux executable identity')
    launch = (out / 'native.stderr').read_text().splitlines()
    require(len(launch) == 2 and launch[0] == 'Linux x86_64' and launch[1].split()[0] == native['sha256'], 'Linux executed actor identity')
    program = launch[1].split(maxsplit=1)[1]
    quoted = shlex.quote(program)
    require(native['argv'][2] == f'uname -sm >&2 && sha256sum {quoted} >&2 && exec {quoted} --compare', 'native identity must accompany execution')
    build = (out / 'native-build.log').read_text().splitlines()
    require(build[0] == 'Linux x86_64' and 'host: x86_64-unknown-linux-gnu' in build and 'release: 1.91.0' in build
            and f"{native['sha256']}  target/debug/nu8-spend-batch" in build
            and all(f"{data['sources'][str(CRATE / p)]}  {p}" in build for p in RUST_FILES), 'native build/source/launch association')


def check(out: Path, source: Path = ROOT):
    data = load(out / 'run.json')
    exact(data['format'], 2, 'pilot format')
    exact(data['sources'], _sources(source), 'pilot source seals')
    exact(data['files'], _seal_directory(out), 'pilot file seals')
    _identity(out, source, data)
    original = _original(out)
    exact(data['v7_source'], dict(file='cases/h601.raw', sha256=digest(out / 'h601.raw')), 'retained V7 identity')
    ledger = data['transcript']
    exact(ledger['cap'], 8, 'owned session cap')
    lean, native = (_ReadFrames(out, lane) for lane in ('lean', 'native'))
    summary = _check_session(ledger, data['groups'], list(_plans(original)), lean, native)
    return dict(summary, nativeActor=data['launches']['native']['sha256'], leanActor=data['launches']['lean'])


def _check_session(ledger, groups, expected, lean, native):
    require(type(ledger) is dict and set(ledger) == {'session', 'cap', 'closed', 'plans', 'issued', 'reports'},
            'owned ledger fields')
    session = ledger['session']
    exact(ledger['closed'], True, 'closed owned session')
    require(type(session) is str and re.fullmatch('[0-9a-f]{32}', session), 'owned session identity')
    records = ledger['issued']
    require(len(records) == ledger['cap'] and len(groups) == len(ledger['plans']) == len(expected), 'bounded covered session')
    exact(ledger['reports'], [group['report'] for group in groups], 'immutable delivered reports')

    def expect_lean(scope, operation, members, result, label, **data):
        frame = lean_frame(scope, operation, members, **data)
        lean.expect(frame, dict(invocation=frame['invocation'], result=result), label)

    serial = draws = individuals = 0
    counts = {}
    for epoch, ((name, plan, truth, prefixes, stop), selected, result) in enumerate(zip(expected, ledger['plans'], groups, strict=True), 1):
        request = plan.checked()
        identity = dict(epoch=epoch, plan=plan.seal, request=request, parent=plan.parent, lane=plan.lane, sourceKind=plan.source_kind)
        exact(selected, identity, 'selected source, plan and mode')
        scope = dict(session=session, epoch=epoch, plan=plan.seal)
        status = 'operational' if stop else ('accepted' if all(truth) else 'rejected')
        members, mode, width, quota = (request[k] for k in ('members', 'mode', 'width', 'quota'))
        if name != 'strict-underquota':
            keys = [dict(index=m['index'], key=m['key']) for m in members]
            expect_lean(scope, 'keys', keys, dict(admitted=True), 'Lean complete roster key preflight')
        if plan.lane == 'compare':
            opening = dict(**scope, request=request)
            native.expect(opening, opening, 'native frozen roster')
        history = []
        positive = []
        chunks = []
        entered = (len(members) + width - 1) // width if mode == 'serial' else len(prefixes)
        for i in range(entered):
            start = i * width
            part = members[start:start + width]
            count = len(part)
            aggregate = ticket = None
            if mode != 'serial':
                ticket = serial
                step = dict(**scope, serial=ticket, start=start, count=count)
                prefix = prefixes[i]
                expect_lean(scope, 'prefix', part, dict(prefix=prefix), 'Lean exact prefix', serial=ticket)
                allocation = records[ticket]['equation']['allocation']
                require(type(allocation) is str and len(allocation) == prefix * 32 and re.fullmatch('[0-9a-f]*', allocation),
                        'exact allocation extent')
                current = [allocation[k:k + 32] for k in range(0, len(allocation), 32)]
                require(len(set(history + current)) == len(history + current) and '0' * 32 not in current, 'screened allocation')
                aggregate = all(truth[start:start + count])
                random_bytes = prefix * 16
                prior = ''.join(history)
                aggregate_reply = dict(aggregate=aggregate, randomBytes=random_bytes, abort=None)
                expect_lean(scope, 'aggregate', part, aggregate_reply, 'same Lean equation receipt',
                            serial=ticket, allocation=allocation, history=prior)
                history.extend(current)
                draws += random_bytes
                if mode == 'conditional' and aggregate:
                    positive.append([start, count, ticket])
                observed = None
                if plan.lane == 'compare':
                    observed = native(step)
                    timings = {k: observed['chunk'][k] for k in ('aggregateNs', 'individualNs')}
                    require(all(type(t) is int and t >= 0 for t in timings.values()), 'native nonnegative timings')
                    native_chunk = dict(start=start, count=count, aggregate=aggregate,
                                        individual=truth[start:start + count], fallback=False, discrepancy=False,
                                        randomBytes=random_bytes, **timings)
                    exact(observed, dict(step=step, chunk=native_chunk, prefix=prefix, allocation=allocation,
                                         rngBytes=random_bytes, reason=None), 'same native equation, allocation and ordered roster')
                eq = dict(prefix=prefix, allocation=allocation, randomBytes=random_bytes, aggregate=aggregate,
                          reason=None, native=observed)
                trial = dict(prefix=prefix, allocation=allocation, history=prior)
                exact(records[ticket], dict(**step, lane=plan.lane, outcome='equation', equation=eq,
                                            trial=trial, aggregateReply=aggregate_reply),
                      'linearized ticket and exact result association')
                serial += 1
            checks = truth[start:start + count] if (mode != 'conditional' or not aggregate) and quota >= count else []
            if checks:
                expect_lean(scope, 'individual', part, dict(individual=checks), 'Lean individual receipt', serial=ticket)
                quota -= count
                individuals += count
            chunks.append(dict(start=start, count=count, ticket=ticket, aggregate=aggregate, individual=checks,
                               individualError=None, fallback=bool(checks) and mode == 'conditional', discrepancy=False))
        report = dict(**identity, session=session, status=status, reason=stop, chunks=chunks,
                      conditionalRanges=positive, publication='none')
        exact(result, dict(name=name, report=report), 'delivered report and coverage')
        counts[name] = dict(status=status, reason=stop, attempts=len(prefixes), conditionalRanges=positive)
    require(serial == len(records), 'unassociated issued attempt')
    lean.end()
    native.end()
    return dict(session=session, cap=ledger['cap'], aggregateOpportunities=serial, randomBytes=draws,
                individualChecks=individuals, groups=counts, publication='none')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='operation', required=True)
    commands.add_parser('check').add_argument('out', type=Path)
    pilot = commands.add_parser('run')
    pilot.add_argument('out', type=Path)
    pilot.add_argument('--retained', type=Path, required=True)
    pilot.add_argument('--v7', type=Path, required=True)
    pilot.add_argument('--native-host', required=True)
    pilot.add_argument('--native-program', required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.out) if args.operation == 'check' else
                     run(args.out, args.retained, args.v7, args.native_host, args.native_program), indent=2))


if __name__ == '__main__':
    main()
