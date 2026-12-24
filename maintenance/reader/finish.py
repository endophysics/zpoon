"""One read-only acceptance pass over handoff metadata and all supplied capsule bytes.
In addition to the selected source checkouts and independently chosen review tools, takes
WORKDIR, main handoff checkout and NU8 handoff checkout. Never issues expectations.
"""
from pathlib import Path
import sys,hashlib,tarfile
import delivery_check
from measure import obs
from pack import scan,info,LIMIT
import review_transport as rt

if not __debug__:raise RuntimeError('use normal Python assertions')
work,main,nu8=map(lambda x:Path(x).resolve(),sys.argv[1:]);d=work/'delivery'
files=delivery_check.verify(d)
index=rt.load(d/'index.json');report=rt.load(d/'applicability.json');times=rt.load(d/'turnaround.json')
assert report['status'].startswith('partial') and len(index)==14
assert set(row['origin'] for row in report['gates'])=={'original fresh execution','reconsumed original evidence','reuse with checked unchanged dependencies','fresh execution of current changed code','unavailable/blocked'}
assert all(row['status']!='passed within scope' for row in report['gates'] if row['origin']=='unavailable/blocked')
assert {r['track'] for r in report['gates']}=={'historical','both','main','nu8'}
for track,repo in [('main',main),('nu8',nu8)]:
    s=report['identities'][track]['selected'];assert s['sourcePolicy']==obs.SOURCE_POLICY
    obs.check_source(repo,s['sourceSha256'],policy=obs.SOURCE_POLICY)
    assert rt.load(repo/'requirements/current-contract.json')['digest']==s['contractDigest']
    assert all(len(record)==len(times['columns']) for record in times['samples'][track])
    refs={row[0] for row in times['samples'][track]}
    for key in ('clean','warm'):assert 'build/'+key+'.json' in refs
    for key in ('comment','implementation','private'):
        for name in ('proof','client'):assert f'impact/{key}-{name}.json' in refs
    assert times['summary'][track]['jobs'][1]==0
    for filename in ('index.json','applicability.json','turnaround.json','maintenance-closure.md'):
        rel=Path(filename) if filename.endswith('.md') else Path('maintenance')/filename
        assert info(repo/rel)==info(d/filename)
    for name in ('project','history','common','native')+ (('activation',) if track=='nu8' else ()):
        assert (d/'review-logs'/(track+'-'+name+'-reader.log')).is_file()
    assert s['producer'][:12] in (d/'maintenance-closure.md').read_text()
for key,item in index.items():
    path=d/item['name'];assert path.name==key+'.tar.xz' and path.stat().st_size<=LIMIT
    assert info(path)=={k:item[k] for k in ('bytes','sha256')}
    if key.endswith('-source'):assert rt.digest(d/(key+'.inventory.json'))==item['manifestSha256']
    if 'manifest' in item:
        assert rt.digest(work/'readback'/key/item['manifest'])==item['manifestSha256']
        assert (d/'review-logs'/(key+'.log')).is_file()
    else:
        # Two already-sealed historical supplements: compare the full regular
        # member set, not just the original hash list or the outer size.
        expected={};actual={}
        with tarfile.open(path,'r|xz') as archive:
            for m in archive:
                if m.isdir():continue
                assert m.isfile() and not m.issym() and not m.islnk()
                n=str(rt.relative(m.name.removeprefix('./')));assert n not in actual
                data=archive.extractfile(m).read();actual[n]=hashlib.sha256(data).hexdigest()
                if n=='SHA256SUMS':
                    for line in data.decode().splitlines():
                        h,k=line.split('  ',1);k=str(rt.relative(k.removeprefix('./')))
                        assert k not in expected;expected[k]=h
        assert len(actual)==item['members'] and actual.pop('SHA256SUMS') and actual==expected
    print(key,item['bytes'])
for n in files:
    if not n.endswith('.tar.xz'):scan(d/n)
print('outer membership',len(files),'files; SHA256SUMS',delivery_check.LEDGER)
