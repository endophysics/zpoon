"""Reissue the pinned original observations with a hardened detached reader."""
import argparse
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

import review
import vectors as v
from provenance import Trees, commit_tree
from review_transport import archive_files, pack, unpack

ROOT = Path(__file__).resolve().parents[2]
READER = ['review_transport.py', 'sapling_reference.py', 'offline_config.py', 'upgrade_identities.py',
          'orchard_action_reference.py', 'sprout_cases.py', 'v5_cases.py', 'v6_reference.py',
          'zip229_reference.py', 'zip244_reference.py', 'lean_header.py', 'lean_artifacts.py',
          'redjubjub/arithmetic_reference.py', *('sapling_grouphash/' + p + '.py' for p in
          ('audit', 'review', 'vectors', 'controls', 'sdk', 'provenance'))]


def git(*args):
    return sp.check_output(['git', '-C', ROOT, *args])


def load(path):
    return review.parse(path.read_bytes())


def save(path, data):
    path.write_bytes(v.wire(data))


def copy(root, name, data):
    path = root / name
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(data)


def issue(previous, evidence, proof, reader_revision):
    old = evidence / 'original'
    unpack(previous, old, review.INDEX, review.ORIGINAL_INDEX)
    prior = load(old / review.INDEX)
    v.require(archive_files(old) == {review.INDEX, *prior['files']} and
              all(review.identity(old / name) == ident for name,ident in prior['files'].items()),
              'original packet members changed')
    v.require(prior['source'] == {'base':review.BASE,'observation':review.OBSERVED_REV,'public':review.PUBLIC_REV},
              'original packet source identity changed')
    data = evidence / 'staging'
    data.mkdir()
    for sub in ('raw','inputs','source','public-source'):
        shutil.copytree(old / sub,data / sub)
    v.require(review.digest(proof) == review.PROOF_EXPORT,'wrong new proof observation')
    shutil.copyfile(proof, data / 'raw/proof-audit.json')
    proof_stderr = data / 'raw/proof-reexport.stderr'
    shutil.copyfile(proof.with_suffix('.stderr'), proof_stderr)
    save(data / 'raw/proof-reexport.json', {
        'argv': ['python3','-B','$READER/tools/sapling_grouphash/audit.py'],
        'cwd': '$CALLER','environment': {'LEAN_NUM_THREADS':'3','PYTHONPATH':'$SOURCE/tools'},
        'source': review.OBSERVED_REV, 'exit': 0, 'stdout': review.identity(proof),
        'stderr': review.identity(proof_stderr)})
    for name in ('source-object.txt', 'public-source-object.txt'):
        shutil.copyfile(old / name,data / name)
    copy(data,'base-source-object.txt',git('cat-file','commit',review.BASE))
    copy(data,'reader-source-object.txt',git('cat-file','commit',reader_revision))
    copy(data,'source-delta.patch',git('diff','--full-index','--no-renames','--no-ext-diff','--no-color',
                                      review.BASE,review.OBSERVED_REV,'--'))
    src, before, earlier, objects = (data / name for name in ('source','base-source','public-source','git-trees'))

    def load_tree(sha):
        raw = git('cat-file','tree',sha)
        copy(objects,sha,raw)
        return raw

    base = commit_tree((data / 'base-source-object.txt').read_bytes(),review.BASE)
    observed = commit_tree((data / 'source-object.txt').read_bytes(),review.OBSERVED_REV)
    public = commit_tree((data / 'public-source-object.txt').read_bytes(),review.PUBLIC_REV)
    trees = Trees(load_tree)
    for name, (left,_) in trees.changes(base,observed):
        if left:
            copy(before,name,git('show',review.BASE + ':' + name))
    manifest, = load(data / 'raw/public.json')
    for module, row in manifest['sources'].items():
        name = ('examples/public/SaplingGroupHashClient.lean' if module == 'SaplingGroupHashClient'
                else review.public_path(module))
        body = git('show',review.PUBLIC_REV + ':' + name)
        expected = earlier / name
        if not (src / name).is_file():
            copy(src,name,git('show',review.OBSERVED_REV + ':' + name))
        if body != (src / name).read_bytes():
            copy(earlier,name,body)
        trees.bind(public,name,body)
        v.require(review.digest(expected if expected.is_file() else src / name) == row['source_sha256'],
                  'public source no longer agrees with original resolution')
    for tree, folder in ((base,before),(observed,src),(public,earlier)):
        for name in archive_files(folder):
            trees.bind(tree,name,(folder / name).read_bytes())
    index = {k:prior[k] for k in ('baseline_contract','roles')}
    index.update(schema=review.SCHEMA, original_index=review.ORIGINAL_INDEX,
                 source=prior['source'] | {'reader':reader_revision})
    index['roles']['proof_artifacts'] = 'fresh proof-dependency reexport from the same observation source/artifacts'
    index['roles']['native_and_client'] = 'unchanged original execution and program identities; retained, not rebuilt'
    tool_files = {name:ROOT / 'tools' / name for name in READER}
    for name, path in tool_files.items():
        v.require(path.read_bytes() == git('show',reader_revision + ':tools/' + name), 'uncommitted reader input: ' + name)
    bootstrap = evidence / 'sapling-grouphash-readers.tar.xz'
    boot_pin = pack(bootstrap,tool_files,'bootstrap.json',v.wire({
        'schema':'sapling-grouphash-reader.v2','reader':reader_revision,
        'files':{name:review.identity(path) for name,path in tool_files.items()}}))
    index['bootstrap'] = review.identity(bootstrap) | {'index_sha256':boot_pin}
    archive = evidence / 'sapling-grouphash.tar.xz'
    pin = seal(data,archive,index)
    v.require(all(p.stat().st_size <= 200_000_000 for p in (bootstrap,archive)), 'archive exceeds review cap')
    (evidence / 'index.sha256').write_text(pin+'\n')
    (evidence / 'bootstrap.sha256').write_text(boot_pin+'\n')
    return archive,pin,bootstrap,boot_pin


def seal(directory, archive, index):
    files = {path:directory / path for path in archive_files(directory) if path != review.INDEX}
    index['files'] = {name:review.identity(path) for name,path in files.items()}
    return pack(archive,files,review.INDEX,v.wire(index))


def mutate(root, index, fault):
    raw = root / 'raw'
    if fault == 'ordinary-executable-as-search':
        path = raw / 'sdk-search.json'
        record = load(path)
        record['program'] = load(raw / 'sdk.json')['program']
        save(path,record)
    elif fault == 'ordinary-build-as-search':
        for ext in ('json','stdin','stdout','stderr'):
            shutil.copyfile(raw / ('sdk-build.' + ext),raw / ('sdk-search-build.' + ext))
    elif fault == 'earlier-revision-as-observation':
        index['source']['observation'] = review.PUBLIC_REV
    elif fault == 'changed-beacon-source':
        p = root / 'source/lean/Zcash/Primitives/Jubjub/GroupHash.lean'
        data = p.read_bytes()
        witness = b'"096b36a58'
        v.require(data.count(witness) == 1,'missing beacon witness')
        p.write_bytes(data.replace(witness,b'"196b36a58'))
    elif fault in ('missing-public-closure','missing-public-bindings'):
        path = raw / 'public.json'
        record, = load(path)
        if fault == 'missing-public-closure':
            record['sources'] = {record['client']:record['sources'][record['client']]}
        record['bindings'] = []
        save(path,[record])
        run = raw / 'public-run.json'
        receipt = load(run)
        receipt['report'] = review.identity(path)
        save(run,receipt)
    elif fault in ('selected-admitted-axiom','hidden-public-theorem','forged-transitive-hook','omitted-proof-dependency'):
        path = raw / 'proof-audit.json'
        audit = load(path)
        if fault == 'selected-admitted-axiom':
            audit['roots_selected'][review.GROUP + '.findGroupHashAudited_iff']['axioms'].append('sorryAx')
        elif fault == 'hidden-public-theorem':
            audit['roots_selected']['Zcash.Validation.Historical.RedJubjub.Use.protocolDerived']['exported'] = False
        elif fault == 'forged-transitive-hook':
            audit['closure']['Zcash.Primitives.Blake2s256.hash']['compiler']['implemented_by'] = 'Invention.hash'
        else:
            del audit['closure']['Zcash.Primitives.Blake2s256.hash_eq_model']
        save(path,audit)
    else:
        lane = 'sdk' if fault == 'false-sdk-success-new-seal' else 'lean'
        path = raw / (lane + '.stdout')
        rows = review.rows(path)
        if fault.startswith('omitted-result'):
            rows.pop(0)
        elif lane == 'sdk':
            altered, = [x for x in rows if x['original']['id'] == 'spend']
            altered['result'] = altered['fixed'] = rows[3]['result']
        else:
            rows[-1]['binding'] = False
        path.write_bytes(b''.join(map(v.wire,rows)))
        if fault != 'omitted-result-old-seal':
            run_path = raw / (lane + '.json')
            record = load(run_path)
            record['streams']['stdout'] = review.identity(path)
            save(run_path,record)


CHALLENGES = {
    'omitted-result-old-seal':'membership: raw/lean.stdout',
    'omitted-result-new-seal':'lean: missing/replaced results',
    'false-sdk-success-new-seal':'sdk: semantic mismatch at spend',
    'false-continuation-new-seal':'lean: semantic mismatch at binding-continuation',
    'ordinary-executable-as-search':'sdk-search: wrong original executable identity',
    'ordinary-build-as-search':'sdk-search: wrong Cargo build selection',
    'earlier-revision-as-observation':'wrong commit object: ' + review.PUBLIC_REV,
    'changed-beacon-source':'source blob mismatch: lean/Zcash/Primitives/Jubjub/GroupHash.lean',
    'missing-public-closure':'public import graph missing node:',
    'missing-public-bindings':'public artifact binding inventory',
    'selected-admitted-axiom':'new selected axiom: ' + review.GROUP + '.findGroupHashAudited_iff',
    'hidden-public-theorem':'required theorem is not publicly exported:',
    'forged-transitive-hook':'unapproved transitive runtime hook: Zcash.Primitives.Blake2s256.hash',
    'omitted-proof-dependency':'missing transitive proof dependency: Zcash.Primitives.Blake2s256.hash_eq_model',
}


def detached(evidence, archive, pin, bootstrap, boot_pin):
    work = evidence / 'detached'
    work.mkdir()
    trust = work / 'bootstrap'
    unpack(bootstrap,trust,'bootstrap.json',boot_pin)
    boot = load(trust / 'bootstrap.json')
    v.require(set(boot['files']) | {'bootstrap.json'} == archive_files(trust) and
              all(review.identity(trust / name) == ident for name,ident in boot['files'].items()),
              'incomplete or changed bootstrap')
    command = [sys.executable,'-I','-B','-c',
               'import runpy,sys; p=sys.argv.pop(1); sys.path.insert(0,p.rsplit("/",1)[0]); runpy.run_path(p,run_name="__main__")',
               str(trust / 'sapling_grouphash/review.py')]
    if sys.platform == 'darwin':
        forbidden = [ROOT,ROOT.parents[1] / 'zpoon',Path.home()/'.cargo',Path.home()/'.elan']
        sandbox = '(version 1) (allow default) (deny network*) ' + ' '.join(
            '(deny file-read* (subpath "' + str(p) + '"))' for p in forbidden)
        command = ['/usr/bin/sandbox-exec','-p',sandbox,*command]
    read_root = work / 'evidence'
    good = sp.run([*command,archive,read_root,pin],cwd=work,capture_output=True)
    (work / 'readback.stdout').write_bytes(good.stdout)
    (work / 'readback.stderr').write_bytes(good.stderr)
    if good.returncode:
        sys.stderr.buffer.write(good.stderr)
        good.check_returncode()
    receipts = []
    for fault, message in CHALLENGES.items():
        with tempfile.TemporaryDirectory(dir=work) as temporary:
            scratch = Path(temporary)
            r = scratch / 'mutant'
            shutil.copytree(read_root,r)
            idx = load(r / review.INDEX)
            mutate(r,idx,fault)
            mutated = scratch / 'mutation.tar.xz'
            fresh = fault != 'omitted-result-old-seal'
            if fresh:
                expected = seal(r,mutated,idx)
            else:
                expected = pin
                pack(mutated,{p:r/p for p in idx['files']},review.INDEX,(r / review.INDEX).read_bytes())
            run = sp.run([*command,mutated,scratch/'relocated',expected],cwd=work,capture_output=True)
            v.require(run.returncode and message.encode() in run.stderr, fault + ': wrong rejection: '+run.stderr.decode())
            receipts.append({'fault':fault,'freshSeal':fresh,'index':expected,'exit':run.returncode,'stage':message})
    save(work / 'controls.json',receipts)
    control_files = {name:work / name for name in ('readback.stdout','readback.stderr','controls.json')}
    control_archive = evidence / 'sapling-grouphash-reader-controls.tar.xz'
    control_pin = pack(control_archive,control_files,'readback-index.json',v.wire({
        'packet':pin,'reader':boot_pin,'files':{name:review.identity(p) for name,p in control_files.items()}}))
    v.require(control_archive.stat().st_size <= 200_000_000,'control archive exceeds review cap')
    save(evidence / 'publication-index.json',{'archives':{p.name:review.identity(p) | {'index_sha256':pinned}
                     for p,pinned in ((archive,pin),(bootstrap,boot_pin),(control_archive,control_pin))}})


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('previous',type=Path,help='pinned original sapling-grouphash.tar.xz')
    cli.add_argument('evidence',type=Path,help='fresh reissue output directory')
    cli.add_argument('proof',type=Path,help='fresh audit export from the original Lean artifacts')
    cli.add_argument('reader_revision')
    opts = cli.parse_args()
    output = opts.evidence.resolve()
    output.mkdir()
    detached(output,*issue(opts.previous.resolve(),output,opts.proof.resolve(),opts.reader_revision))
