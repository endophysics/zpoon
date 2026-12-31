"""Run the unchanged H603 public comparator against a rebuilt reviewed worker."""
import argparse
from dataclasses import replace
from itertools import islice
from pathlib import Path
from tempfile import TemporaryDirectory

from bonsai_session import Session
from nu8_reports import report_file
from nu8_acceptance_exact import exact
from nu8_acceptance_identity import info
import nu8_parallel_precedence as probe
from nu8_parallel_precedence_provider import wire
from review_transport import digest, load, require

LANES = {'serial': None, 'parallel-2': 2}


def cases(width):
    # Reach the first combined fault and its healthy retry in each real client.
    return islice(probe.steps(width), 6)


def check(prior, out):
    _, initial, originals, _, pins = probe.prior(prior)
    issued = load(out / 'identity.json')
    exact(issued['prior'], probe.PRIOR, 'counterexample source selection')
    exact(issued['providers'], pins, 'counterexample realizations')
    require(issued['worker']['bytes'] > 0 and len(bytes.fromhex(issued['worker']['sha256'])) == 32,
            'missing rebuilt reviewed worker identity')
    verdicts = {}
    for lane, width in LANES.items():
        folder = out / lane
        replies = (report.body for report in report_file(folder / 'stdout.jsonl'))
        before = next(replies)
        exact(before['observed'], initial['observed'], lane + ': reviewed historical cut')
        for step, request, result in zip(cases(width), probe.read_lines(folder / 'stdin.jsonl'), replies, strict=True):
            exact(request, probe.command(before, step, originals), lane + ': reviewed commands')
            ledger = load(folder / 'providers.json') if step.actions else []
            if step.actions:
                exact(step.actions, ('foreign', 'process'), 'wrong distinguishing fault')
                verdicts[lane] = [result['status'], result['reason']]
            try:
                probe.validate_reply(step, before, request, result, originals[step.original], width, ledger)
            except probe.PublicMismatch:
                if not (width == 2 and step.actions):
                    raise
                old = replace(step, verdict=('stale', 'shielded association'))
                probe.validate_reply(old, before, request, result, originals[step.original], width, ledger, reviewed=True)
            before = result
    exact(verdicts, {'serial': ['provider', 'shielded: provider'],
                     'parallel-2': ['stale', 'shielded association']}, 'reviewed mutation survived')
    return verdicts


def issue(prior, source, identity, out):
    prefix, _, originals, _, pins = probe.prior(prior)
    manifest = load(prior / 'manifest.json')['files']
    for name, pin in manifest.items():
        if name.startswith('source/'):
            exact(info(source / Path(name).relative_to('source')), pin, 'reviewed client: ' + name)
    worker = source / 'lean/.lake/build/bin/nu8_acceptance'
    old = load(identity)['realization']
    programs = {r: Path(old[r]['path']).resolve(strict=True) for r in probe.NATIVE}
    exact({k: info(path) for k, path in programs.items()}, pins, 'source-matched release providers')
    out.mkdir(parents=True, exist_ok=False)
    probe.put(out / 'identity.json', dict(prior=probe.PRIOR, providers=pins, worker=info(worker)))
    with TemporaryDirectory(prefix='nu8-original-') as tmp:
        tmp = Path(tmp)
        probe.put(tmp / 'templates', probe.templates(originals))
        probe.wrapper(tmp / 'provider', 'shielded', programs['shielded'], tmp / 'mode', tmp / 'templates')
        for lane, width in LANES.items():
            folder = out / lane
            folder.mkdir()
            probe.put(tmp / 'mode', None)
            cmd = [worker, *(['--parallel', str(width)] if width else []), '--legacy-h600',
                   source / probe.PROFILE.relative_to(probe.ROOT), prefix['init'], prefix['advance'],
                   programs['sha'], programs['blake'], programs['native'], programs['pq'], pins['pq']['sha256'],
                   digest(source / probe.LOCK.relative_to(probe.ROOT)), tmp / 'provider']
            with (folder / 'stdin.jsonl').open('xb') as sent, Session(cmd, cwd=source, timeout=600, step_timeout=240,
                    stdout_path=folder / 'stdout.jsonl', stderr_path=folder / 'stderr') as child:
                before = child.receive()
                for step in cases(width):
                    mode = None
                    if step.actions:
                        directory = tmp / lane
                        directory.mkdir()
                        mode = dict(actions=step.actions, first=step.first, generation=before['generation'], ledger=str(directory))
                    probe.put(tmp / 'mode', mode)
                    data = wire(probe.command(before, step, originals))
                    sent.write(data)
                    before = child.exchange(data)
                    if step.actions:
                        probe.put(folder / 'providers.json', [load(f) for f in sorted(directory.glob('*.json'))])
                child.finish()
    return check(prior, out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('prior', 'source', 'identity', 'out'):
        parser.add_argument('--' + key, type=lambda s: Path(s).resolve(), required=True)
    print(issue(**vars(parser.parse_args())))
