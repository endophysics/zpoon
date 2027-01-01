"""Capture or reconsume old-format failures on the real mixed and branch actors.

Only candidates._schedule isolates a comparator, after the genuine worker
refusal. Both actors start at genesis. No state is supplied to either one.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import platform
import sys
import tempfile

import concrete_blake_sessions as paired
from historical_capture import records, require
import historical_script_branch as branch
import historical_script_candidates as candidates
from historical_script_history_runner import _check_jobs, _check_script
import historical_script_prefix as prefix
from historical_v5_bytes import _strict_equal as equal
from observations import identity, sha256
from report_transport import canonical_sha
from script_sigops_exchange import Exchanges, wire
from script_vm_history import Replay
from utxo_provenance_reference import replay_original

ROOT = Path(__file__).resolve().parents[1]
MONITOR = ROOT/'tools/concrete_blake_monitor.py'


def _attempts(data, version, mode):
    height = candidates.HEIGHTS[version]
    honest, isolated, healthy = data['cases'][str(version)]
    frames = data['prefix'][:height-1] + [honest, isolated]
    stages = ['native', 'vm']
    if mode == 'native':
        for name in prefix.CHALLENGES:
            request = dict(isolated['request'], id=f'v{version}-{name}', job=len(frames)+1)
            frames.append(dict(isolated, request=request, challenge=name))
            stages.append(name)
    frames.append(dict(healthy, request=dict(healthy['request'], job=len(frames)+1)))
    stages.append('accepted')
    if mode == 'branch':
        frames = branch.advance(frames, range(height-1, height+3))
    return frames, stages


def _retained(rows, frames, negative, positive, profile):
    h = len(negative.blocks)-1
    require(len(rows) == h+3, 'retained failure inventory')
    originals = [cmd['blocks'][0] for cmd in frames[:h-1]]
    parent = branch.forward(rows[:h], originals, negative, profile, {h-1})[h-1]
    for generation, code in ((h, 'finish'), (h+1, 'script')):
        refused = branch.observation(rows[generation], negative, h-1, profile, generation, h-1,
                                     originals[-1], refusal=code, attempted=frames[generation-1]['blocks'][0])
        equal(refused, parent, 'retained failure changed parent')
    healthy = branch.observation(rows[-1], positive, h, profile, h+2, h+2, frames[-1]['blocks'][0])
    return parent, healthy


def _cut(row, field, state):
    # The retained actor exposes dormant maps, deployment and per-header
    # work in addition to the complete worker and modern views shared here.
    full = {k: state[k] for k in branch.FULL}
    equal(row['full'+field.capitalize()], full, 'cross-actor '+field)
    keys = {k: [key for key, _ in state['maps'][k]] for k in ('saplingAnchors', 'saplingNullifiers')}
    paired._snapshot(row, field, paired_keys=keys)
    equal([row[field][k] for k in ('historyBranch', 'historyLeaves', 'historyRoot')],
          [None, None, None], 'pre-Heartwood history')


def _mixed(rows, frames, stages, mode, negative, positive, profile, manifest, cuts, substitutes):
    h = len(negative.blocks)-1
    consensus = profile['consensus']
    genesis = rows[0]
    previous = genesis['installed']
    equal([genesis['initialization']['outcome'], previous['height'], previous['tip'], previous['profileSha256']],
          ['initialized', 0, negative.blocks[0].block_hash, manifest['profileSha256']], 'checked genesis')
    for row in rows:
        equal([row['blakeMode'], row['auditHeights']], [mode, [h]], 'selected actor mode')
    require(len(rows) == len(frames)+1, 'mixed attempt inventory')
    parent, healthy = cuts
    results = {}
    for n, (frame, row) in enumerate(zip(frames, rows[1:], strict=True), 1):
        equal(row['before'], previous, 'same session parent')
        equal(row['request'], frame['request'], 'checked occurrence')
        equal(row['receivedAt'], manifest['receivedAt'], 'checked timestamp')
        require(type(row['stepNanos']) is int and row['stepNanos'] > 0 and row['provider'] == 'lean-staged',
                'missing live step')
        stage = stages[n-h] if n >= h else None
        trace = positive if stage == 'accepted' else negative
        height = min(n, h)
        block = trace.blocks[height]
        receipts = frame['finalize']['receipts']
        jobs = row['preparedJobs']
        _check_jobs(jobs, dict(transactions=block.transactions, hash=block.block_hash,
                               parentHash=block.parent_hash, rawSha256=block.raw_sha256), height, manifest, trace)
        if stage is None:
            equal([row['status'], row['installed']['height'], row['installed']['tip']],
                  ['ok', n, block.block_hash], 'original advancement')
            require('fullBefore' not in row and 'fullInstalled' not in row, 'unselected audit boundary')
            equal(jobs, [r['job'] for r in receipts], 'original jobs')
            _check_script(row, receipts, trace, consensus, n)
            equal(row['scriptCheck']['checked'], row['scriptTrace'], 'original checked execution')
        else:
            # failed_outcome: exact staged attribution. failed_prefix_message:
            # source-derived trials, replay, and every consumed signing request.
            prefix.check(row, frame, trace, consensus, stage=stage, mode=mode)
            if stage != 'accepted':
                equal(jobs, [r['job'] for r in frames[h]['finalize']['receipts']], 'negative prepared vector')
                equal(row['installed'], previous, 'rejection_retains: compact state')
                equal(row['modern'], rows[n-1]['modern'], 'rejection_retains: modern state')
            _cut(row, 'before', parent)
            _cut(row, 'installed', healthy if stage == 'accepted' else parent)
            if mode == 'local':
                want = (dict(status='ok', completionEqual=True, stateEqual=True, headerEqual=True)
                        if stage == 'accepted' else dict(status='staged-refused'))
                equal(row['pureFinish'], want, 'local finisher selection')
            check = row['scriptCheck']
            results[stage] = dict(status=row['status'], kind=row.get('kind'), code=row.get('code'),
                                  pure=check and check['pure'], staged=check and check['staged'],
                                  consumed=check and check['consumed'])
        previous = row['installed']
    if mode == 'native':
        results['substitutions'] = prefix.controls(rows[h+1], frames[h], negative, consensus,
                                                   early=rows[h], substitutes=substitutes)
    return results


def _branch_wire(rows, stream, h):
    # The branch probe distinguishes finish from Script, but not the input.
    # Bind primitive calls to the independently checked mixed trace, omitting the
    # six mixed-only challenges. Its healthy job therefore has a smaller ID.
    def script_only():
        for row in [*rows[1:h+2], rows[-1]]:
            report = row['scriptCheck']
            request = row['request']
            if row is rows[-1]:
                request = dict(request, job=h+2)
                report = deepcopy(report)
                for batch in report['batches']:
                    for reply in batch:
                        reply['request']['job'] = h+2
            yield dict(request=request, scriptCheck=report, trace=[], saplingTrace=[], historyTrace=[])
    return prefix.wire(script_only(), stream, 'native')


def _schedule(folder, io, launch, substitutes):
    manifest, _, blocks, config = candidates._load(folder)
    profile = branch.deployment(config, manifest)
    consensus = profile['consensus']
    data, = records((folder/'frames.jsonl').read_bytes())
    init = io.artifact('initialize.jsonl', (folder/'initialize.jsonl').read_bytes())
    paths = {k: v['path'] for k, v in launch['executables'].items()}
    monitor = launch['monitor']
    summary = {}
    for version, h in candidates.HEIGHTS.items():
        def trace(frame):
            raw = bytes.fromhex(frame['request']['sourceHex'])
            return replay_original([*blocks[:h], raw], genesis=blocks[0],
                                   maturity=consensus['subsidy']['coinbaseMaturity'],
                                   max_money=consensus['subsidy']['maxMoney'])
        honest, _, healthy = data['cases'][str(version)]
        negative, positive = trace(honest), trace(healthy)
        results = {}
        for mode in (('branch', 'native', 'local') if version >= 3 else ('branch', 'native')):
            label = f'v{version}-{mode}'
            frames, stages = _attempts(data, version, mode)
            log = io.out/f'{label}.wire.jsonl'
            argv = ['env', '-u', 'ZPOON_MONITOR_BLAKE', 'ZPOON_MONITOR_NATIVE='+paths['native'],
                    'ZPOON_MONITOR_WIRE='+str(log)]
            if mode != 'local':
                argv.append('ZPOON_MONITOR_BLAKE='+paths['blake'])
            if mode == 'branch':
                argv.extend([paths['branch'], paths['sha'], paths['blake'], monitor, str(init), 'native'])
            else:
                argv.extend([paths['probe'], paths['sha'], monitor, paired.MODES[mode], str(init),
                             '--note-tree', monitor, '--blake-audit', str(h)])
            rows = io.probe(label, argv, frames, [init], historical=mode == 'branch')
            if io.saved is None:
                launch['wire'][label] = identity(log)
                continue
            actual = io.resolve(log)
            equal(launch['wire'][label], dict(identity(actual), path=str(log)), label+' monitored stream')
            if mode == 'branch':
                cuts = _retained(rows, frames, negative, positive, profile)
                results['retained'] = dict(parent=canonical_sha(cuts[0], lf=False), published=canonical_sha(cuts[1], lf=False))
                branch_stream = actual
            else:
                results[mode] = _mixed(rows, frames, stages, mode, negative, positive, profile, manifest, cuts, substitutes)
                results[mode]['wire'] = prefix.wire(rows[1:], paired.lines(actual), mode)
                if mode == 'native':
                    results['retained']['wire'] = _branch_wire(rows, paired.lines(branch_stream), h)
        summary[str(version)] = results
    return summary


def verify(folder, output, substitutes=None):
    candidates.verify(folder)
    launch, = records((output/'launch.json').read_bytes())
    original = Path(launch['output'])
    def resolve(path):
        require(Path(path).parent == original, 'foreign actor stream')
        return output / Path(path).name
    io = Replay(ROOT, original, launch, resolve)
    equal(launch['monitorSource'], sha256(MONITOR), 'monitor source')
    result = _schedule(folder, io, launch, substitutes)
    equal(io.probes, launch['probes'], 'composed launch inventory')
    equal(set(launch['wire']), {p['label'] for p in io.probes}, 'wire inventory')
    return result


def run(args):
    folder = args.candidates.resolve(strict=True)
    candidates.verify(folder)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    paths = dict(native=args.native/'historical-canopy-reference', sha=args.native/'sha256-batch',
                 blake=args.native/'blake2b256-batch', branch=args.bin/'historical_branch_probe',
                 probe=args.bin/'mixed_block_commitments_probe')
    io = Exchanges(ROOT, output, probe_timeout=600)
    with tempfile.TemporaryDirectory() as tmp:
        monitor = Path(tmp)/'monitor'
        monitor.write_bytes(f'#!{sys.executable} -B\n'.encode() + MONITOR.read_bytes())
        monitor.chmod(0o700)
        launch = dict(output=str(output), architecture=platform.machine(), monitor=str(monitor),
                      monitorSource=sha256(MONITOR), python=identity(Path(sys.executable)), wire={},
                      executables={k: identity(p, executable=True) for k, p in paths.items()})
        _schedule(folder, io, launch, None)
    io.artifact('launch.json', wire(dict(launch, probes=io.probes)))
    result = verify(folder, output)
    io.artifact('readback.json', wire(result))
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=('run', 'check'))
    parser.add_argument('--candidates', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--bin', type=Path)
    parser.add_argument('--native', type=Path)
    args = parser.parse_args()
    if args.command == 'run':
        result = run(args)
    else:
        result = verify(args.candidates, args.output)
        equal(result, json.loads((args.output/'readback.json').read_bytes()), 'composed readback')
    print(json.dumps(result, sort_keys=True))
