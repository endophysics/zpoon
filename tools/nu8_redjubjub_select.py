#!/usr/bin/env python3
"""Exercise the local Sapling gate in a non-tip selected replacement."""
import argparse
from dataclasses import asdict
import os
from pathlib import Path

from nu8_generated_selection import bound_reply, capture_session
from nu8_reports import captured
import nu8_selection_scenarios as cases
from nu8_redjubjub_run import ROOT, LOCK, binary, check, emit, frame, info
import nu8_redjubjub_run as runner


PRODUCER = 'd67480abe422223f941893b9543cf6312365eb56'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('capture','parent','selection','sha','blake','native','pq','shielded'):
        p.add_argument(key, type=lambda s: Path(s).resolve())
    p.add_argument('--action', choices=('redpallas','sinsemilla'), default='redpallas')
    p.add_argument('--runtime-revision', default=PRODUCER)
    a = p.parse_args()
    root = a.capture / 'selection'
    root.mkdir()
    (root / 'native').mkdir()
    emit(root / 'fault.json', {})
    os.environ['NU8_RED_JUBJUB_CAPTURE'] = str(root)
    os.environ['NU8_RED_JUBJUB_NATIVE'] = str(a.shielded)
    originals = {path.stem: frame(path.read_bytes()) for path in (a.capture / 'cases').glob('*.raw')}
    script = cases.Script(originals)
    script.policy('retained-activation', anchor={'height':599,'block':cases.LEGACY_ANCHORS[599]}, retained=599)
    for child,parent in (('h600','root'),('h601','h600'),('h602','h601'),('h603-v7','h602')):
        script.admit(child,parent)
    script.plan('first')
    script.publish('publish-v7', 'h603-v7', 4)
    script.admit('h603-v6','h602')
    script.receive('h604-swapped','h603-v6')
    script.check('h604-swapped','rejected',reason='shielded input')
    script.admit('h604-zero','h603-v6')
    script.plan('heavier-off-tip')
    script.publish('publish-replacement', 'h604-zero', 2)
    paths = {k:getattr(a,k) for k in ('selection','sha','blake','native','pq','shielded')}
    ids = {k:binary(path) for k,path in paths.items()}
    source = {'profile':ROOT/'profiles/configured-regtest-nu7.json',
              **{name:a.parent/'Prefix-complete'/f'{name}.jsonl' for name in ('initialize','advance')}}
    proxy = Path(runner.__file__).resolve()
    roles = ['@selection','--parallel','2','--local-'+a.action,'--local-redjubjub','--local-bonsai','--legacy-h600',
             '@profile','@initialize','@advance','@sha','@blake','@native','@pq',ids['pq']['sha256'],
             info(LOCK)['sha256'],'@observationProxy','599']
    actual = paths | source | {'observationProxy':proxy}
    rows = capture_session(root, script, [actual[r[1:]] if r.startswith('@') else r for r in roles])
    with (root/'requests.jsonl').open('rb') as sent, (root/'replies.jsonl').open('rb') as received:
        reports = captured(received)
        first = bound_reply(reports, rows[0], 'genesis-replay', b'')
        check(first['status'], 'checked', 'genesis-replay')
        for step, row in zip(script.steps, rows[1:], strict=True):
            answer = bound_reply(reports, row, step.label, sent.readline())
            check(answer['status'],step.status,step.label)
            if step.request['op'] == 'publish':
                check(answer['progress'],step.progress,step.label + ' replacements checked')
        check((sent.read(1), next(reports, None)), (b'', None), 'complete selected capture')
    emit(root/'steps.json',[asdict(step) | {'request': {k:v for k,v in step.request.items()
        if k not in ('block','notice')}} for step in script.steps])
    emit(root/'identity.json',{'sourceRevision':a.runtime_revision,'command':roles,'programs':ids,
        'inputs':{k:info(path) for k,path in source.items()},'observer':info(proxy),'rows':rows,'exit':0})
    print('Selection published original mixed V7, then checked and installed both off-tip replacement blocks')


if __name__ == '__main__':
    main()
