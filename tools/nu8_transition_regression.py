"""Read the frozen first submission. These records never count as current coverage."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json

from nu8_acceptance_exact import exact
from observations import canonical_hash
from review_transport import digest, load, require

CANDIDATE = '75404318eab64c85271086f1cf1ec5c98d63f31b'
ARCHIVE = '3b2c6b27a45f3d129283c4ea6c6abeffb3d484d94ce6371e6cb113723edc31cf'
SEALS = {
    'Campaign/expired.run.json':'c9444adfb14a33d45acfdf98d6a00ffc5b355b7f1ced636f682ddf55b149d091',
    'Zebra/expired.run.json':'58e897b6ce766c52bb6a22c1648c820b19fd143b6e86b9597f9f9da8da0177ef',
    'baseline-build.json':'c6d7ac54a8e105eacce5a1b6b4bf93335faa1415d8aee108178ab669fa84105c',
    'old-closure.json':'08cc57e8ef27ee5708723f72df31139493a088ca2db421ee0b44d4d5d466bc08',
    'transition.json':'3d0b2e56ffb08fa4258d3d2014f81666c65845b2e6835ed8db1c55dfb03655a4',
}


def required_messages(attempt, events):
    # The old trace has no site identity. It can only demonstrate the presence
    # of the message in THIS request. No prior request can redeem an omission.
    expected = Counter(f'legacy {site["index"]} {event["digest"]}'
                       for site in attempt['transparent']['legacy'] for event in site['events']
                       if event['kind']=='verify' and event['result'] is True)
    require(expected and expected == Counter(x for x in events if x.startswith('legacy ')),
            'historical request missing or extra signature message')


def resealed_control(root):
    base = root/'Proofs/Regression'
    key = 'expired-09-h601'
    name = key+'.json'
    row = load(base/'Zebra'/name)
    attempt, = load(base/'Campaign'/name)['attempts']
    required_messages(attempt,row['events'])
    row['events'].remove('legacy 0 c1e246e3ce30b97d0f87583438923b90cf624707b1cb707b1e3d27ef79d7bd53')
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/name
        path.write_text(json.dumps(row, separators=(',',':'))+'\n')
        run = load(base/'Zebra/expired.run.json')
        run['records'][key]['response'] = digest(path)
        receipt = Path(tmp)/'expired.run.json'
        receipt.write_text(json.dumps(run))
        seal = {p.name:digest(p) for p in (path,receipt)}
        exact(load(receipt)['records'][key]['response'],seal[name],'resealed H601 response')
        try:
            required_messages(attempt,load(path)['events'])
        except ValueError as exc:
            exact(str(exc),'historical request missing or extra signature message','mutant cause')
            return {'resealed':seal,'rejection':str(exc)}
        raise ValueError('accepted missing H601 legacy callback')


def review(root):
    base = root/'Proofs/Regression'
    for name,pin in SEALS.items():
        exact(digest(base/name),pin,'frozen regression '+name)
    exact(load(base/'transition.json')['sha256'],ARCHIVE,'reviewed distribution')
    old = load(base/'baseline-build.json')
    exact(old['revision'],CANDIDATE,'baseline revision')
    programs = {'Campaign':old['programs']['worker']['sha256'],'Zebra':load(base/'old-closure.json')['binary']}
    for side,program in programs.items():
        run = load(base/side/'expired.run.json')
        exact([run['binary']['sha256'],run['exit']],[program,0],'historical process')
        for name in ('06-h600-local-future','07-h600','08-h601-bad-legacy-auth','09-h601'):
            key = 'expired-'+name
            exact(run['records'][key],{'request':canonical_hash(load(base/side/(key+'.request.json'))),
                  'response':digest(base/side/(key+'.json'))},'original historical exchange')
    left, right = base/'Campaign',base/'Zebra'
    failed = load(right/'expired-08-h601-bad-legacy-auth.json')
    require(failed['status']=='rejected' and 'ScriptInvalid' in failed['error'], 'historical failed sibling')
    accepted = load(right/'expired-09-h601.json')
    attempt, = load(left/'expired-09-h601.json')['attempts']
    required_messages(attempt,accepted['events'])
    for name,at,outcome,other in [('06-h600-local-future',1795818966,'rejected','deferred'),
                                  ('07-h600',1795818967,'ok','ok')]:
        a,b = (load(p/('expired-'+name+'.json')) for p in (left,right))
        raw = bytes.fromhex(load(right/('expired-'+name+'.request.json'))['sourceHex'])
        exact([a['status'],b['status'],a['attempts'][0]['receivedAt'],b['receivedAt'],sha256(raw).hexdigest()],
              [outcome,other,at,at,'9f19a2f41112f040a6ae4420fffb78b8c5b5af8e45f0394837581074bfd15735'],
              'historical clock regression')
        exact(a['observed']['historical']['snapshot'][0]['state']['tip'],b['observed']['tip'],'historical tip')
    return dict(archive=ARCHIVE,revision=CANDIDATE,executables=programs,classification='historical regression only',
                localFuture=['rejected','deferred'],recheck=['ok','ok'],priorCacheAssociation='unavailable')
