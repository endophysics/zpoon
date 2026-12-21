"""Import the original, immutable capsule. Execute only the current economic probe."""
import argparse
from pathlib import Path

from nu8_economics_qualification import OUT, PRODUCTION, ROOT, digest, identities, load, probe, save
from nu8_economics_reconsume import INVENTORY, PREFIX, REVIEWED, loads, reconsume_joined, require
from nu8_economics_review import read_archive, sha


def retain(name, data):
    p = OUT / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(data)


def replay(archive, baseline):
    require(digest(archive) == REVIEWED, 'wrong reviewed archive')
    files = read_archive(archive)
    files['source/current/tools/'+INVENTORY.name] = INVENTORY.read_bytes()
    checked = reconsume_joined(files)
    for key, data in files.items():
        if key.startswith(PREFIX):
            retain(key.removeprefix('evidence/'),data)
    for name in ('native.json','cases.json','execution-sources.json','evidence.json'):
        retain('reviewed/'+name,files['evidence/'+name])
    for name, value in loads(files['evidence/execution-sources.json']).items():
        if not (ROOT/name).is_file() or digest(ROOT/name) != value:
            retain('reviewed/source/'+name,files['source/current/'+name])
    integration = loads(files[PREFIX+'integration-source.json'])
    for module, value in integration['modules'].items():
        name = module.replace('.','/')+'.lean'
        if name not in integration['overlay'] and digest(ROOT/'lean'/name) != value:
            retain('joined/reviewed-source/lean/'+name,files['source/current/lean/'+name])
    # The reviewed observations were reproduced before touching the reviewed build.
    basis = load(baseline/'baseline.json')
    require(basis['index'] == sha(files['evidence/cases.json']) and basis['cases'] == 113 and
            basis['nativeIdentities'] == loads(files['evidence/native.json']), 'wrong baseline identity')
    save(OUT/'reviewed/baseline.json',basis)
    for row in loads(files['evidence/cases.json']):
        ident = row['id']
        for role in ('input','observation','expectation'):
            name = 'cases/'+ident+'/'+role+'.json'
            data = files['evidence/'+name]
            require(sha(data) == row[role], 'wrong baseline association: '+name)
            if role == 'observation':
                require((baseline/'observations'/(ident+'.json')).read_bytes() == data,
                        'reviewed execution did not reproduce '+ident)
            if not (OUT/name).exists() or digest(OUT/name) != row[role]:
                retain('reviewed/'+name,data)
    batch = []
    for ident in checked['economics']:
        name = 'witnessed/result' if ident == 'joined-h603' else ident
        pair = loads(files[PREFIX+name+'.json'])
        batch.append((ident,'joined',pair['input'],pair['observation']))
    before = identities()
    observations = probe(batch,PRODUCTION)
    for (ident,_,_,old), new in zip(batch, observations, strict=True):
        require(old == new, 'repaired probe disagrees with original joined receipt '+ident)
    require(identities() == before == load(OUT/'native.json'),'probe identity changed')
    save(OUT/'reviewed/replay.json',dict(native=before, reviewed=REVIEWED, observations=observations,
        scope='Fresh economics and recovery on retained requests. Original controller sessions were not re-executed.'))
    print('Reproduced original standalone:',basis['cases'],'fresh joined economic replays:',len(batch))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('baseline',type=Path)
    args = parser.parse_args()
    replay(args.archive,args.baseline)
