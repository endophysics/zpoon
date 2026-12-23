"""Detached repair-specific associations. No imports from evidence or native execution."""
from nu8_economics_reconsume import REVIEWED, digest, joined_controls, loads, require


REVIEWED_SOURCE = 'df53e149ebd425b2d5880a0d6941f11da786378d'


def reviewed(files, joined, native):
    def data(name):
        return files['evidence/reviewed/'+name]
    def read(name):
        return loads(data(name+'.json'))
    for name, fingerprint in {
        'cases':'de0cb4b1593429e29947a8961fa17e6a4ad435b8db71d807a542f055b65ff238',
        'native':'ff43a88c69343692e22711bb6368da271041a346b4f67c0d5fa13f3e8402c171',
        'evidence':'c36b8bdf72fdda3655720d8739ebfa44e20a8e4e3b3c004fee99b04dbfae3c00',
        'execution-sources':'548fd96dd624fe17f46f6d40e0f73c441e21bae007b791d7e769499c95e01e67',
    }.items():
        require(digest(data(name+'.json')) == fingerprint, 'original manifest mismatch: '+name)
    original = read('evidence')
    baseline = read('baseline')
    require(original['nativeIdentities'] == baseline['nativeIdentities'] == read('native') and
            original['sourceCommit'] == baseline['source'] == REVIEWED_SOURCE and
            baseline['cases'] == len(read('cases')) == 113 and baseline['index'] == digest(data('cases.json')),
            'baseline or original execution identity mismatch')
    for path, fingerprint in read('execution-sources').items():
        key = 'evidence/reviewed/source/'+path
        require(digest(files[key if key in files else 'source/current/'+path]) == fingerprint,
                'reviewed execution source mismatch: '+path)
    for row, paths in zip(read('cases'),original['cases'],strict=True):
        require(row['id'] == paths['id'], 'reviewed order mismatch')
        for role in ('input','observation','expectation'):
            name = paths[role]
            key = 'evidence/reviewed/'+name
            require(digest(files[key if key in files else 'evidence/'+name]) == row[role],
                    'reviewed case mismatch: '+name)
    replay = read('replay')
    require(replay['native'] == native and replay['reviewed'] == REVIEWED, 'wrong joined replay identities')
    for ident, observed in zip(joined['economics'],replay['observations'],strict=True):
        name = 'witnessed/result' if ident == 'joined-h603' else ident
        require(observed == loads(files['evidence/joined/'+name+'.json'])['observation'],
                'new economic run differs from reviewed result: '+ident)
    trials = loads(files['evidence/reviewed-challenges.json'])
    require(trials['originalArchiveSha256'] == REVIEWED and trials['reviewedSource'] == REVIEWED_SOURCE and
            trials['inventorySha256'] == digest(files['source/current/tools/nu8_economics_joined_inventory.json']) and
            trials['readerSha256'] == digest(files['source/current/tools/nu8_economics_reconsume.py']) and
            [t['control'] for t in trials['controls'] if t['rejected'] and t['reason']] ==
            [label for label,_ in joined_controls(None)], 'incomplete original challenge evidence')
    discriminator = 'cases/economic-pool-overshoot-then-cancellation/'
    old = loads(data(discriminator+'input.json'))['request']
    new = loads(files['evidence/'+discriminator+'input.json'])['request']
    expected = loads(files['evidence/'+discriminator+'expectation.json'])
    require(old['sourceHex'] == new['sourceHex'] and len(new['entries']) == 2 and
            old['entries'] == new['entries'][:1] and sum(int(c['coin']['value']) for c in new['entries']) == new['balances'][0]
            and loads(data(discriminator+'expectation.json')) == {'status':'rejected','reason':'pools'} and
            expected['balances'] == [2099999999999999,0,0,0,0,0,0] and expected['reserve'] == 19985,
            'lost original separation or supplied transparent backing')
    return dict(reviewed=REVIEWED_SOURCE,reproduced=113,joinedReplays=len(replay['observations']),
                originalChallenges=len(trials['controls']))


def paired(files, native):
    def data(name):
        return files['evidence/paired/'+name]
    def report(name):
        return loads(data(name+'.json'))
    s = report('summary')
    require(s['classification'] == 'semantic_kill' and s['localCorrespondence']['classification'] ==
            s['coinCorrespondence']['classification'] == 'compiled' and
            s['localCorrespondence']['theorems'] == ['settleBy_iff','settle_iff'] and
            s['coinCorrespondence']['theorems'] == ['settlementRows_iff','economicSettle_iff'] and
            digest(data('CoupledCoinProof.lean')) == s['coinProofExcerptSha256'] and
            digest(data('EconomicsProofs.original.lean')) == s['coinProofSourceSha256'] and
            s['harnessSha256'] == digest(files['source/current/tools/nu8_economics_coupled.py']) and
            s['baselineProbeSha256'] == native['nu8_economics_probe'] != s['mutantProbeSha256'] and
            s['native']['sha256'] in {native['production'],loads(files['evidence/reviewed/native.json'])[0]['sha256']},
            'incomplete paired correspondence or stale harness')
    for module, fingerprint in s['sourceSha256'].items():
        prefix = 'lean/ethlib/' if module.startswith('EthLib.') else 'lean/'
        require(digest(files['source/current/'+prefix+module.replace('.','/')+'.lean']) == fingerprint,
                'wrong paired dependency: '+module)
    for name, fingerprint in s['embeddedInputs'].items():
        require(digest(files['source/current/'+name]) == fingerprint and
                digest(data('embedded-inputs/'+name)) == fingerprint, 'wrong paired profile: '+name)
    for module, fingerprint in s['mutatedSourceSha256'].items():
        short = module.rsplit('.',1)[1]
        require(digest(data(short+'.original.lean')) == s['sourceSha256'][module] != fingerprint and
                digest(data(short+'.lean')) == fingerprint and data(short+'.diff'), 'wrong paired mutation: '+short)
    for name in ('baseline-build','mutant-build','coin-correspondence-build'):
        require(report(name)['returncode'] == 0, 'paired build failed: '+name)
    ids = ['economic-funded-v7','economic-expired-v7']
    def results(label):
        process = report(label+'-execution')
        rows = [loads(line) for line in process['stdout'].splitlines()]
        require(process['returncode'] == 0 and [r['id'] for r in rows] == ids and
                all(r['pure'] == r['staged'] and r['pure']['status'] == 'ok' for r in rows),
                'paired observations not successful and concordant: '+label)
        return [r['pure'] for r in rows]
    baseline, mutant = results('baseline'),results('mutant')
    for ident, expected, raw in zip(ids,baseline,data('requests.jsonl').splitlines(),strict=True):
        require(report(ident+'-expectation') == expected and loads(raw) == report(ident+'-input') and
                s['inputs'][ident] == [digest(data(ident+'-'+role+'.json')) for role in ('input','expectation')] and
                all(data(ident+'-'+role+'.json') == files['evidence/cases/'+ident+'/'+role+'.json']
                    for role in ('input','expectation')), 'unfrozen paired expectation: '+ident)
    require(baseline[0]['balances'][-1] == 8333334 and mutant[0] == dict(baseline[0],
            balances=baseline[0]['balances'][:-1]+[0]) and baseline[1] == mutant[1] and
            sum(baseline[0]['balances']) - sum(mutant[0]['balances']) == 8333334,
            'wrong semantic kill or unchanged positive failed')
    return dict(classification='semantic_kill',separatingCase=ids[0],positive=ids[1],issuedDeficit=8333334)
