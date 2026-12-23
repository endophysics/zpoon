"""Source-built Lake groups for the sync review. Only issuance invokes Lean."""
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tomllib

from historical_mutation import lean_inventory
from lean_artifacts import module_files
from lean_header import private_imports
from mutation_module_closure import sysroot_digest
from observations import canonical_hash
from review_transport import digest, require
from v7_block_review import content
from v7_digest_json import equal, load, loads

AUDITS = ('Tests.V7PQDependencies', 'Tests.V7PQVM', 'Tests.V7PQSeparation', 'Tests.V7PQVectors',
          'Tests.HistoricalNu8RawProbe', 'Tests.V7BlockDependencies', 'Zcash.Runtime.Zip219Probe',
          'Tests.WireV7Shielded', 'Zcash.Meta.V7IntegrityAudit')
PROFILE = 'profiles/configured-regtest-nu7.json'


def _records(archive, *names):
    # These are data from the same archives checked by the component readers.
    rows = {}
    with tarfile.open(archive, 'r|gz') as package:
        for entry in package:
            if entry.name in names:
                require(entry.name not in rows and entry.isreg() and entry.size <= 4_000_000,
                        'invalid audit record: ' + entry.name)
                rows[entry.name] = package.extractfile(entry).read()
    require(rows.keys() == set(names), 'missing audit record in ' + archive.name)
    return (rows[name] for name in names)


def plan(root, directory, selected):
    pq, proofs = _records(directory / 'pq/evidence.tar.gz', 'gate/toolchain.json', 'gate/proofs.stdout')
    block, audit = _records(directory / 'block.tar.gz', 'gate/campaign.json', 'gate/proofs/audit.stdout')
    zip219, guards = _records(directory / 'zip219.tar.gz', 'evidence/zip219-evidence.json',
                             'evidence/preservation-shielded.stdout.log')
    tools = loads(pq)
    tools = {k: tools[k] for k in ('lean', 'lake', 'sysroot', 'version')}
    other = loads(block)['tools']
    context = loads(zip219)['context']
    require(all(other[k] == v for k, v in tools.items()) and context['sourceSha256'] == selected['sourceSha256']
            and all(context['toolchain'][k]['sha256'] == tools[k] for k in ('lean', 'lake'))
            and context['toolchain']['leanVersion'] == tools['version'], 'different audit toolchain or source')
    return Audit(root, selected, tools, {'Tests.V7PQDependencies': proofs, 'Tests.V7BlockDependencies': audit,
                                         'Tests.WireV7Shielded': guards}, AUDITS)


def _inputs(root):
    inputs = {'lean/' + name: value for name, value in lean_inventory(root / 'lean').items()}
    if 'lean/ethlib/source.json' in inputs:
        from ethlib_dependency import PIN
        name = 'requirements/ethlib-pin.json'
        inputs[name] = digest(root / name)
        require(inputs[name] == digest(PIN), 'different audit dependency lock')
    return inputs | {name: digest(root / name) for name in (PROFILE, 'toolchains.lock.toml')}


class Audit:
    def __init__(self, root, selected, tools, reports, roots):
        self.selected = selected
        self.tools = tools
        self.reports = reports
        self.roots = roots
        self.inputs = _inputs(root)
        self.packaged = 'lean/ethlib/source.json' in self.inputs
        pin = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
        self.compiler = f"Lean {pin['release'].removeprefix('v')}, commit {pin['source_commit']}"
        require(pin['source_commit'] in tools['version'] and pin['release'].removeprefix('v') in tools['version']
                and (root / 'lean/lean-toolchain').read_text().strip() == pin['toolchain'], 'wrong audit compiler')
        self.lakefile = (root / 'lean/lakefile.toml').read_bytes()
        self.modules = [s.removeprefix('import all ') for s in private_imports(root / 'lean', roots)]
        # Request executable roots as modules first so Lake selects the same
        # target-specific configuration even when another root imports them.
        exes = [x['root'] for x in tomllib.loads(self.lakefile.decode()).get('lean_exe', [])]
        self.targets = list(dict.fromkeys([m for m in exes if m in self.modules] + list(roots)))

    def _config(self, work):
        # Preserve absolute source names embedded in .olean.server diagnostics,
        # but never read the issuer's .lake/build or use downloaded artifacts.
        return ('buildDir = ' + json.dumps(str(work / 'build')) + '\n').encode() + self.lakefile

    def _launch(self, cwd, prefix, work):
        if self.packaged:
            require(cwd == work / 'source/lean', 'foreign audit package root')
        config = [] if self.packaged else ['--file', str(work / 'lakefile.toml')]
        return dict(cwd=str(cwd), env={'PATH': str(prefix / 'bin') + ':/usr/bin:/bin'},
                    argv=[str(prefix / 'bin/lake'), *config, '--no-cache',
                          '--rehash', '--fail-fast', '--no-ansi', 'build', *('+' + m for m in self.targets)],
                    configSha256=sha256(self.lakefile if self.packaged else self._config(work)).hexdigest())

    def artifact(self, work, name):
        """Map one retained module role to its actual fresh Lake output."""
        build = work / 'build'
        if self.packaged:
            owner = work / 'source/lean'
            if Path(name).parts[0] == 'EthLib':
                owner /= 'ethlib'
            build = owner / '.lake/build'
        return build / 'lib/lean' / name

    def _trace(self, path, module, cwd, prefix, build, stdout):
        stem = module.replace('.', '/')
        search = str(build / 'lib/lean')
        if self.packaged:
            dependency = cwd / 'ethlib'
            search = f'{dependency}/.lake/build/lib/lean:{search}'
            if module.startswith('EthLib.'):
                cwd = dependency
                build = cwd / '.lake/build'
        src = cwd / (stem + '.lean')
        lib = build / 'lib/lean'
        ir = build / 'ir'
        launch = (f'.> LEAN_PATH={search} {prefix}/bin/lean {src} -o {lib}/{stem}.olean -i {lib}/{stem}.ilean '
                  f'-c {ir}/{stem}.c --setup {ir}/{stem}.setup.json --json')
        trace = load(path)
        inputs = [key for key, _ in trace['inputs']]
        require(trace['synthetic'] is False and trace['outputs']['m'] is True and
                re.fullmatch('[a-f0-9]{16}', trace['depHash']) and self.compiler in inputs and
                str(src) in inputs and 'Module.name: ' + module in inputs and
                trace['log'][0] == dict(level='trace', message=launch), 'unbound audit trace: ' + module)
        if module in self.reports:
            info = [r['message'] for r in trace['log'] if r['level'] == 'info']
            output = ''.join(line.split(': ', 1)[1] + '\n' for line in info).encode()
            require(info and output == self.reports[module] and
                    ''.join('info: ' + line + '\n' for line in info) in stdout, 'different audit result: ' + module)
        # The command (including the output directory) was checked separately.
        # Compare *all* other trace data, including dependency and output hashes.
        return canonical_hash(dict(trace, log=trace['log'][1:]))

    def _snapshot(self, locate, cwd, prefix, build, stdout):
        files, groups = {}, {}
        for module in self.modules:
            obj = Path(module.replace('.', '/') + '.olean')
            paths = module_files(obj)
            trace = obj.with_suffix('.trace')
            for path in (*paths.values(), trace):
                files[str(path)] = content(locate(path))
            groups[module] = dict(companions={s: files[str(p)]['sha256'] for s, p in paths.items()},
                                  traceSha256=self._trace(locate(trace), module, cwd, prefix, build, stdout))
        return files, dict(moduleCount=len(groups), groupsSha256=canonical_hash(groups),
                           roots={name: groups[name] for name in self.roots},
                           reports={name: sha256(data).hexdigest() for name, data in self.reports.items()})

    def _record(self, cwd, prefix, work, stdout, result):
        built = re.findall(r'^\S+ \[\d+/\d+\] Built (\S+) ', stdout, re.M)
        # Lake's scheduler also counts setup tasks. Bind actual builds to
        # the source closure and the non-synthetic traces, not a job offset.
        require(sorted(built) == self.modules and result['moduleCount'] == len(built),
                'incomplete fresh audit build')
        schema = 'zpoon.sync-audit-build.v2' if self.packaged else 'zpoon.sync-audit-build.v1'
        return dict(schema=schema, **self.selected, inputsSha256=canonical_hash(self.inputs),
                    tools=self.tools, prefix=str(prefix), work=str(work), launch=self._launch(cwd, prefix, work),
                    exitCode=0, stdout=stdout, stderr='', result=result)

    def issue(self, checkout, work):
        cwd = checkout / 'lean'
        require(self.inputs == _inputs(checkout), 'different audit build inputs')
        prefix = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=cwd, text=True).strip()).resolve(strict=True)
        work.mkdir()
        if self.packaged:
            # A buildDir override alone leaves path dependencies on the original
            # checkout's .lake. Stage only measured sources, never either cache.
            for name in self.inputs:
                dest = work / 'source' / name
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(checkout / name, dest)
            require(self.inputs == _inputs(work / 'source'), 'different staged audit inputs')
            cwd = work / 'source/lean'
        else:
            (work / 'lakefile.toml').write_bytes(self._config(work))
        launch = self._launch(cwd, prefix, work)
        require(all(digest(prefix / 'bin' / k) == self.tools[k] for k in ('lean', 'lake')) and
                sysroot_digest(prefix) == self.tools['sysroot'] and
                subprocess.check_output([prefix / 'bin/lean', '--version'], env=launch['env'], text=True).strip()
                == self.tools['version'], 'foreign audit build tools')
        proc = subprocess.run(launch['argv'], cwd=cwd, env=launch['env'], capture_output=True, timeout=1800)
        require(proc.returncode == 0 and not proc.stderr, 'audit build failed: ' + (proc.stderr + proc.stdout[-800:]).decode())
        unchanged = (self.inputs == _inputs(work / 'source') if self.packaged else
                     (work / 'lakefile.toml').read_bytes() == self._config(work))
        require(unchanged and self.inputs == _inputs(checkout), 'changed audit build inputs')
        stdout = proc.stdout.decode()
        build = cwd / '.lake/build' if self.packaged else work / 'build'
        files, result = self._snapshot(lambda path: self.artifact(work, path), cwd, prefix, build, stdout)
        return files, self._record(cwd, prefix, work, stdout, result)

    def check(self, lib, receipt, *, historical):
        # Recorded paths are labels only. Never resolve them or launch anything.
        cwd, prefix, work = map(Path, (receipt['launch']['cwd'], receipt['prefix'], receipt['work']))
        require(all(p.is_absolute() for p in (cwd, prefix, work)), 'relative audit build path')
        build = cwd / '.lake/build' if historical or self.packaged else work / 'build'
        files, result = self._snapshot(lambda path: lib / path, cwd, prefix, build, receipt['stdout'])
        require(equal(receipt, self._record(cwd, prefix, work, receipt['stdout'], result)),
                'different source, build or audit group')
        return files
