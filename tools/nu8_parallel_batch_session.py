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
from time import monotonic

from lean_artifacts import PROJECT_MODULES
from lean_header import imports_from, read_header
from nu8_parallel_batch_focus import ORIGINALS, _original
from nu8_parallel_batch_owner import Plan, Session, WorkerError, canonical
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
        os.set_blocking(process.stdin.fileno(), False)
        os.set_blocking(process.stdout.fileno(), False)

    def __call__(self, request):
        encoded = canonical(request) + b'\n'
        self.request_log.write(encoded)
        self.request_log.flush()
        deadline = monotonic() + TIMEOUT
        try:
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
        except OSError as err:
            raise WorkerError('transport-io') from err
        except ValueError as err:
            raise WorkerError('transport-frame') from err

    def close(self):
        self.process.stdin.close()
        try:
            self.process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
        extra = self.buffer + self.process.stdout.read()
        self.process.stdout.close()
        require(self.process.returncode == 0 and not extra, 'worker failed or emitted an unassociated frame')


def _launch(stack, capture, lane, command, cwd):
    err = stack.enter_context((capture / (lane + '.stderr')).open('wb'))
    requests = stack.enter_context((capture / (lane + '.requests')).open('wb'))
    replies = stack.enter_context((capture / (lane + '.replies')).open('wb'))
    p = subprocess.Popen(command, cwd=cwd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err)
    frames = Frames(p, requests, replies)
    stack.callback(frames.close)
    return frames


def _sources(source):
    files = [CRATE / path for path in RUST_FILES]
    files += [Path('tools') / (name + '.py') for name in (
        'nu8_parallel_batch', 'nu8_parallel_batch_focus', 'nu8_parallel_batch_owner', 'nu8_parallel_batch_session',
        'nu8_parallel_batch_session_tests',
        'delivery_batch', 'redpallas/nu8_route_compare', 'redpallas/primitive', 'orchard_action_reference',
        'review_transport', 'nu8_acceptance_exact', 'nu8_acceptance_identity', 'nu8_acceptance_campaign',
        'observations', 'bonsai_session', 'lean_header', 'lean_artifacts')]
    files += [Path('lean') / name for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')]
    # Include the actual import graph, including private and interpreter edges.
    # External packages are identified by the locked manifest in both environments.
    pending = ['.'.join(WORKER.with_suffix('').parts)]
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
    data = dict(format=1, sources=_sources(ROOT), files=_seal_directory(out), launches=launches,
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

    def end(self):
        require(next(self.rows, None) is None, 'unassociated worker frames')


def _identity(out, data):
    lean, native = (data['launches'][name] for name in ('lean', 'native'))
    require(lean['argv'] == ['lake', '--offline', 'env', 'lean', '--run', str(WORKER)] and lean['cwd'] == 'lean'
            and lean['system'] in ('Darwin', 'Linux') and set(lean['executables']) == {'lake', 'lean'}
            and all(re.fullmatch('[0-9a-f]{64}', entry['sha256']) and '4.37.1' in entry['version']
                    and name == entry['binary'] for name, entry in lean['executables'].items()), 'Lean launch identity')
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
    require(data['format'] == 1 and data['sources'] == _sources(source) and data['files'] == _seal_directory(out), 'pilot file and source seals')
    _identity(out, data)
    original = _original(out)
    require(data['v7_source'] == dict(file='cases/h601.raw', sha256=digest(out / 'h601.raw')), 'retained V7 identity')
    ledger = data['transcript']
    require(ledger['cap'] == 8 and ledger['closed'] is True and re.fullmatch('[0-9a-f]{32}', ledger['session']), 'owned session identity')
    reports = data['groups']
    records = ledger['issued']
    expected = list(_plans(original))
    require(len(records) == ledger['cap'] and len(reports) == len(ledger['plans']) == len(expected), 'bounded covered session')
    lean, native = (_ReadFrames(out, lane) for lane in ('lean', 'native'))
    serial = draws = individuals = 0
    counts = {}
    for epoch, ((name, plan, truth, prefixes, stop), selected, result) in enumerate(zip(expected, ledger['plans'], reports, strict=True), 1):
        request = plan.checked()
        identity = dict(epoch=epoch, plan=plan.seal, request=request, parent=plan.parent, lane=plan.lane, sourceKind=plan.source_kind)
        require(selected == identity and result['name'] == name, 'selected source, plan and mode')
        report = result['report']
        require(all(report[k] == v for k, v in identity.items()) and report['session'] == ledger['session']
                and report['publication'] == 'none', 'report ownership or publication')
        status = 'operational' if stop else ('accepted' if all(truth) else 'rejected')
        require((report['status'], report['reason']) == (status, stop), 'semantic verdict vs operational refusal')
        members, mode, width, quota = (request[k] for k in ('members', 'mode', 'width', 'quota'))
        chunks = report['chunks']
        require(len(chunks) == (len(members) if mode == 'serial' else len(prefixes)), 'entered chunk count')
        if name != 'strict-underquota':
            require(lean(dict(operation='prefix', members=members)) == {'prefix': 1 if name == 'malformed-after-valid-prefix' else 2}, 'Lean complete roster preflight')
        if plan.lane == 'compare':
            opening = dict(session=ledger['session'], epoch=epoch, plan=plan.seal, request=request)
            require(native(opening) == opening, 'native frozen roster')
        history = []
        positive = []
        for i, chunk in enumerate(chunks):
            start = i * width
            part = members[start:start + width]
            count = len(part)
            require([chunk['start'], chunk['count']] == [start, count], 'entered exact range')
            aggregate = None
            if mode != 'serial':
                eq = records[serial]['equation']
                require(records[serial] == dict(session=ledger['session'], epoch=epoch, plan=plan.seal,
                                                serial=serial, start=start, count=count, lane=plan.lane,
                                                outcome='equation', equation=eq) and chunk['ticket'] == serial,
                        'linearized ticket and exact result association')
                prefix = prefixes[i]
                require(lean(dict(operation='prefix', members=part)) == {'prefix': prefix}, 'Lean exact prefix')
                allocation = eq['allocation']
                current = [allocation[k:k + 32] for k in range(0, len(allocation), 32)]
                aggregate = all(truth[start:start + count])
                require(eq['prefix'] == prefix and eq['reason'] is None and eq['aggregate'] is aggregate
                        and eq['randomBytes'] == prefix * 16 and len(allocation) == prefix * 32
                        and re.fullmatch('[0-9a-f]*', allocation) and len(set(history + current)) == len(history + current)
                        and '0' * 32 not in current, 'exact screened allocation')
                require(lean(dict(operation='aggregate', members=part, allocation=allocation, history=''.join(history)))
                        == dict(aggregate=aggregate, randomBytes=prefix * 16, abort=None), 'same Lean equation receipt')
                history.extend(current)
                draws += prefix * 16
                if mode == 'conditional' and aggregate:
                    positive.append([start, count, serial])
                if plan.lane == 'compare':
                    step = dict(session=ledger['session'], epoch=epoch, plan=plan.seal, serial=serial, start=start, count=count)
                    observed = native(step)
                    native_chunk = observed['chunk']
                    require(observed == eq['native'] and observed['step'] == step and observed['reason'] is None
                            and [observed[k] for k in ('allocation', 'prefix', 'rngBytes')] == [allocation, prefix, prefix*16]
                            and [native_chunk[k] for k in ('start', 'count', 'aggregate', 'individual', 'fallback', 'discrepancy', 'randomBytes')]
                            == [start, count, aggregate, truth[start:start + count], False, False, prefix*16], 'same native equation, allocation and ordered roster')
                else:
                    require(eq['native'] is None, 'local verdict must not use native implementation')
                serial += 1
            else:
                require(chunk['ticket'] is None, 'serial check cannot spend an aggregate opportunity')
            checks = truth[start:start + count] if (mode != 'conditional' or not aggregate) and quota >= count else []
            require(chunk['aggregate'] is aggregate and chunk['individual'] == checks
                    and chunk['fallback'] is (bool(checks) and mode == 'conditional') and chunk['discrepancy'] is False,
                    'strict/fallback coverage')
            if checks:
                require(lean(dict(operation='individual', members=part)) == dict(individual=checks), 'Lean individual receipt')
                quota -= count
                individuals += count
        require(report['conditionalRanges'] == positive, 'aggregate-only ranges from their own issued equations')
        counts[name] = dict(status=status, reason=stop, attempts=len(prefixes), conditionalRanges=positive)
    require(serial == len(records), 'unassociated issued attempt')
    lean.end()
    native.end()
    return dict(session=ledger['session'], cap=ledger['cap'], aggregateOpportunities=serial, randomBytes=draws,
                individualChecks=individuals, nativeActor=data['launches']['native']['sha256'],
                groups=counts, publication='none')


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
