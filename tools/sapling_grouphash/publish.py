"""Issue this qualification's selected evidence and challenge its detached reader."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

import qualify
import review
import vectors as v
from review_transport import archive_files, pack, unpack

ROOT = qualify.ROOT
READER = ['review_transport.py', 'sapling_reference.py', 'offline_config.py', 'upgrade_identities.py', 'orchard_action_reference.py',
          'sprout_cases.py', 'v5_cases.py', 'v6_reference.py', 'zip229_reference.py', 'zip244_reference.py',
          'redjubjub/arithmetic_reference.py', *('sapling_grouphash/' + p + '.py' for p in
          ('review', 'vectors', 'controls', 'sdk'))]


def git(*args):
    return sp.check_output(['git', '-C', ROOT, *args])


def issue(evidence, revision):
    q = evidence / 'qualified'
    data = evidence / 'staging'
    data.mkdir()
    for sub in ('raw', 'inputs'):
        shutil.copytree(q / sub, data / sub)
    host = review.parse((data / 'raw/host.json').read_bytes())
    manifest, = review.parse((evidence / 'client-pinned.json').read_bytes())
    workspace = manifest['package'].split('/.lake/packages/', 1)[0]
    content = (evidence / 'client-pinned.json').read_text()
    for old, new in ((workspace,'$CLIENT'), (str(ROOT),'$SOURCE'),
                     (str(Path.home() / '.elan/toolchains/leanprover--lean4---v4.37.1'), '$LEAN_TOOLCHAIN')):
        content = content.replace(old,new)
    v.require(re.search(r'/Users/|/(?:private/)?var/folders/', content) is None, 'public record retains private paths')
    (data / 'raw/public.json').write_text(content)
    public_log = (evidence / 'client-pinned.log').read_text().replace(str(ROOT),'$SOURCE')
    public_log = re.sub(r'/(?:private/)?var/folders/[^\s"\']+?/zpoon-external-[^/\s"\']+', '$CLIENT_SANDBOX',public_log)
    v.require(re.search(r'/Users/|/(?:private/)?var/folders/', public_log) is None, 'public log retains private paths')
    (data / 'raw/public.log').write_text(public_log)
    (data / 'raw/public-run.json').write_bytes(v.wire({
        'command': ['python3','-B','$SOURCE/tools/public_consumer.py','--target','sapling_grouphash_client',
                    '--git-url','file://$SOURCE','--revision',review.PUBLIC_REV,'--report','$OUTPUT/public.json'],
        'cwd': '$SOURCE', 'dependencyCheckout': 'git/detached', 'exit': 0,
        'architecture': host['architecture'], 'linkedProgram': {'sha256': manifest['executable_sha256'],
            'bytes': manifest['executable_bytes']}, 'report': review.identity(data / 'raw/public.json')}))
    shutil.copyfile(evidence / 'final-selected-build.log', data / 'raw/lake-build.log')
    src = data / 'source'
    names = set(git('diff','--name-only',review.BASE,revision).decode().splitlines())
    names.update({'lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain','rust-toolchain.toml',
                  'requirements/current-contract.json','crates/offline-native/Cargo.lock','examples/public/lean-toolchain'})
    names.update(str(Path('lean') / Path(m.replace('.', '/')).with_suffix('.lean'))
                 for m in manifest['sources'] if m.startswith('Zcash.'))
    for name in sorted(names):
        path = src / name
        path.parent.mkdir(parents=True,exist_ok=True)
        contents = git('show', revision + ':' + name)
        v.require((ROOT / name).read_bytes() == contents, 'working input differs from committed source: ' + name)
        path.write_bytes(contents)
    for module, row in manifest['sources'].items():
        if not module.startswith('Zcash.'):
            continue
        name = str(Path('lean') / Path(module.replace('.', '/')).with_suffix('.lean'))
        if review.identity(src / name)['sha256'] != row['source_sha256']:
            public = data / 'public-source' / name
            public.parent.mkdir(parents=True, exist_ok=True)
            public.write_bytes(git('show', review.PUBLIC_REV + ':' + name))
    (data / 'source-delta.patch').write_bytes(git('diff','--binary',review.BASE,revision,'--'))
    (data / 'source-object.txt').write_bytes(git('cat-file','commit',revision))
    (data / 'public-source-object.txt').write_bytes(git('cat-file','commit',review.PUBLIC_REV))

    index = {'schema': review.SCHEMA, 'source': {'base': review.BASE, 'observation': revision, 'public': review.PUBLIC_REV},
             'baseline_contract': review.identity(src / 'requirements/current-contract.json'),
             'roles': {'scoped_source': 'present', 'baseline_contract': 'present; not the integrated contract',
                       'proof_artifacts': 'hashes and semantic proof audit present; .olean and IR remain local',
                       'sdk': 'exact core archives and scoped native observation present',
                       'non-core-sdk-archives': 'reconstructible from the actual locked hashes; not needed by readers',
                       'h429': 'retained original V6 frame and independently read original bytes; no fresh proof batch',
                       'retained_native': 'same observer source, Cargo.lock, SDK archives and request rows as qualification',
                       'public_client': 'pinned offline execution present; not a merged-source observation',
                       'private_binaries': 'not archived; original identities/architecture/streams present',
                       'readers': 'separate immutable bootstrap',
                       'full-history/other-tracks': 'not executed for this assignment'}}
    tools = {name: ROOT / 'tools' / name for name in READER}
    boot_data = v.wire({'schema':'sapling-grouphash-reader.v1',
                        'files': {name: review.identity(p) for name,p in tools.items()}})
    bootstrap = evidence / 'sapling-grouphash-readers.tar.xz'
    boot_pin = pack(bootstrap, tools, 'bootstrap.json', boot_data)
    index['bootstrap'] = review.identity(bootstrap) | {'index_sha256': boot_pin}
    archive = evidence / 'sapling-grouphash.tar.xz'
    pin = seal(data, archive, index)
    v.require(all(p.stat().st_size <= 200_000_000 for p in (bootstrap, archive)), 'archive exceeds review cap')
    (evidence / 'index.sha256').write_text(pin+'\n')
    (evidence / 'bootstrap.sha256').write_text(boot_pin+'\n')
    return archive, pin, bootstrap, boot_pin


def seal(directory, archive, index):
    files = {path: directory / path for path in archive_files(directory) if path != review.INDEX}
    index['files'] = {name: review.identity(path) for name,path in files.items()}
    return pack(archive, files, review.INDEX, v.wire(index))


def detached(evidence, archive, pin, bootstrap, boot_pin):
    # Use the normal sandbox policy where supported, but don't permit any
    # lookups of the producer checkout, path context, or SDK from our reader.
    work = evidence / 'detached'
    work.mkdir()
    trust = work / 'bootstrap'
    unpack(bootstrap, trust, 'bootstrap.json', boot_pin)
    boot = review.parse((trust / 'bootstrap.json').read_bytes())
    v.require(set(boot['files']) | {'bootstrap.json'} == archive_files(trust) and
              all(review.identity(trust / name) == ident for name,ident in boot['files'].items()),
              'incomplete or changed bootstrap')
    command = [sys.executable,'-I','-B', '-c',
               'import runpy,sys; p=sys.argv.pop(1); sys.path.insert(0,p.rsplit("/",1)[0]); runpy.run_path(p,run_name="__main__")',
               str(trust / 'sapling_grouphash/review.py')]
    # The evidence and worktree are siblings; deny the source specifically,
    # plus registry and the original source checkout as additional safeguards.
    if sys.platform == 'darwin':
        forbidden = [ROOT, ROOT.parents[1] / 'zpoon', Path.home() / '.cargo', Path.home() / '.elan']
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
    with tempfile.TemporaryDirectory(dir=work) as temporary:
        scratch = Path(temporary)
        for fault, lane, fresh, message in [
                ('omitted-result-old-seal','lean',False,'membership: raw/lean.stdout'),
                ('omitted-result-new-seal','lean',True,'lean: missing/replaced results'),
                ('false-sdk-success-new-seal','sdk',True,'sdk: semantic mismatch at spend'),
                ('false-continuation-new-seal','lean',True,'lean: semantic mismatch at binding-continuation')]:
            r = scratch / fault
            shutil.copytree(read_root,r)
            rows_path = r / 'raw' / (lane + '.stdout')
            rows = review.rows(rows_path)
            if fault.startswith('omitted'):
                rows.pop(0)
            elif lane == 'sdk':
                altered, = [x for x in rows if x['original']['id'] == 'spend']
                altered['result'] = altered['fixed'] = rows[3]['result']
            else:
                rows[-1]['binding'] = False
            rows_path.write_bytes(b''.join(map(v.wire,rows)))
            idx = review.parse((r / review.INDEX).read_bytes())
            mutated = scratch / (fault + '.tar.xz')
            if fresh:
                run = r / 'raw' / (lane + '.json')
                record = review.parse(run.read_bytes())
                record['streams']['stdout'] = review.identity(rows_path)
                run.write_bytes(v.wire(record))
                expected = seal(r,mutated,idx)
            else:
                expected = pin
                pack(mutated,{p:r/p for p in idx['files']},review.INDEX,(r / review.INDEX).read_bytes())
            run = sp.run([*command,mutated,scratch/(fault+'-read'),expected],cwd=work,capture_output=True)
            v.require(run.returncode and message.encode() in run.stderr, fault + ': wrong rejection: '+run.stderr.decode())
            receipts.append({'fault':fault,'freshSeal':fresh,'index':expected,'exit':run.returncode,'stage':message})
    (work / 'controls.json').write_bytes(v.wire(receipts))
    control_files = {name: work / name for name in ('readback.stdout','readback.stderr','controls.json')}
    control_archive = evidence / 'sapling-grouphash-reader-controls.tar.xz'
    control_pin = pack(control_archive, control_files, 'readback-index.json', v.wire({
        'packet': pin, 'reader': boot_pin, 'files': {name: review.identity(p) for name,p in control_files.items()}}))
    v.require(control_archive.stat().st_size <= 200_000_000, 'control archive exceeds review cap')
    (evidence / 'publication-index.json').write_bytes(v.wire({
        'archives': {p.name: review.identity(p) | {'index_sha256': pinned}
                     for p,pinned in ((archive,pin),(bootstrap,boot_pin),(control_archive,control_pin))}}))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('evidence',type=Path)
    cli.add_argument('revision')
    opts = cli.parse_args()
    output = opts.evidence.resolve()
    detached(output, *issue(output, opts.revision))
