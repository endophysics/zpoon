"""Join externally issued selector publications to independently installed branches."""
from hashlib import sha256
from itertools import chain

from nu8_acceptance_campaign import digest, require
from nu8_acceptance_exact import exact
from nu8_economics_live_check import loads
import nu8_transition as t
from review_transport import load

REVISION = '3777438489099c7cff796eaa675ab3023712ad2c'
RECEIPT = '5bc5cf4c43b9add60c98c11f3eb7f67cb0adbf976daa77207bb818d37441f4b2'


def sources(path, producer):
    commands = load(path/'commands.json')
    exact([commands['workerSource'],commands['deploymentCheckpoint'],commands['platform']],
          [REVISION,t.DEPLOYMENT,'aarch64-apple-darwin'],'combined worker source')
    audit = path/'audit'
    exact(digest(audit/'manifest.json'),'3045bfca6326f6a58751236b488ac0b89d72e9231afe4d3a55324a24b3d30fdf',
          'selector kernel audit')
    for name,pin in load(audit/'manifest.json')['files'].items():
        exact(digest(audit/name),pin,'selector audit '+name)
    modules = dict(producer['sources']['lean'])
    for name,row in load(audit/'inventory.json').items():
        exact(modules.setdefault(name,row['source']),row['source'],'selector elaborated source '+name)
        require(set(row['artifacts']) == {'.ir','.ir.sig','.olean','.olean.private','.olean.server'},
                'selector private module companions')
    for name,pin in modules.items():
        exact(digest(path/'source/lean'/(name.replace('.','/')+'.lean')),pin,'selector module '+name)
    for name,info in producer['sources']['scripts'].items():
        exact(digest(path/'source'/name),info['sha256'],'selector input '+name)


def publication(result, observed, installed, notices, profile):
    height = installed['height']
    exact([result['status'],result['phase'],result['height'],result['tip'],result['work'],result['progress']],
          ['published','modern',height,installed['tip'],installed['chainWork'],height-505],
          'selector publication vs installed branch')
    exact(result['state'],observed,'selector vs independent publication')
    for h,attempt in zip(range(506,height+1),result['attempts'],strict=True):
        block = installed['prefix'][h]
        if h < 600:
            fingerprint = attempt['raw']
        else:
            fingerprint = attempt['scope']['fingerprint']
            exact(attempt['scope']['block'],block['blockHash'],'selector accepted header')
        exact([attempt['status'],attempt['profile'],attempt['height'],attempt['parent'],fingerprint],
              ['ok',profile,h,installed['prefix'][h-1]['blockHash'],block['rawSha256']],
              'selector original H'+str(h))
        require(fingerprint in notices,'selector missing original receive')


def join(root):
    path = root/'Proofs/Selector'
    identity = root/'Proofs/Historical/selector-provenance.json'
    producer = load(identity)
    sources(path,producer)
    exact(digest(path/'receipt.json'),RECEIPT,'cross-activation session')
    receipt = load(path/'receipt.json')
    exact([receipt['session'],receipt['exit'],receipt['producer']],['cross',0,digest(identity)],'selector run')
    cut = 'genesis-replay'
    light = 'lighter-longer'
    heavy = 'cross-activation'
    reapply = 'reapplied-heavy'
    keep = {cut,light,heavy,reapply,'old-prefix-refusal','activation-refusal','detach-heavy-to-cut','selected-spine'}
    selected,notices = {},set()
    with (path/'requests.jsonl').open('rb') as requests, (path/'replies.jsonl').open('rb') as replies:
        for (label,request_pin,reply_pin),packet,reply in zip(receipt['rows'],chain([b''],requests),replies,strict=True):
            exact([sha256(packet).hexdigest(),sha256(reply).hexdigest()],[request_pin,reply_pin],
                  'selector request/response '+label)
            if label.startswith('receive-'):
                request = loads(packet)
                require(request['op']=='receive','selector receive')
                notices.add(sha256(bytes.fromhex(request['notice']['sourceHex'])).hexdigest())
            if label in keep:
                selected[label] = loads(reply)
    base = selected[cut]
    left = 'funded-02-live-h601.json'
    right = 'fork-00-a600-original.json'
    deployed = root/'Campaign'
    zebra = root/'Proofs/Zebra'
    profile = digest(root/'Deployment/fork/profile.json')
    for label,filename in ((light,left),(heavy,right),(reapply,right)):
        standalone = load(deployed/filename)
        installed = load(zebra/filename)['observed']
        exact([base['height'],base['tip']],[505,installed['prefix'][505]['blockHash']],'selector common cut')
        publication(selected[label],standalone['observed'],installed,notices,profile)
        exact(selected[label]['attempts'][-1]['receivedAt'],standalone['attempts'][0]['receivedAt'],
              'selector activation or continuation clock')
    for label in ('old-prefix-refusal','activation-refusal'):
        exact(selected[label]['status'],'blocked','selector partial replay')
        exact(selected[label]['state'],selected[light]['state'],'selector nonpublication')
    exact(selected['detach-heavy-to-cut']['state'],base['state'],'selector detach to H505')
    exact(selected['selected-spine']['state'],selected[heavy]['state'],'selector restored publication')
    require(int(selected[light]['work']) < int(selected[heavy]['work']),'fork must be heavier despite lower height')
    return {'receipt':RECEIPT,'worker':producer['programs']['worker'],'revision':REVISION,
            'observations':{label:{k:selected[label][k] for k in ('status','height','tip','work','progress')}
                            for label in sorted(keep)},
            'scope':'external selector replay; complete publication vs independent commits, not Zebra policy'}
