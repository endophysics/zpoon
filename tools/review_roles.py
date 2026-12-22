"""Map the immutable qualification receipts to scoped portable roles, not basenames."""
from copy import deepcopy
from pathlib import Path
import re
import tomllib

import fees_qualification as fees
from observations import identity, canonical_hash
from qualification import MANDATORY_CASES, parse_unittest_count, unittest_identities
from review_transport import load, relative, require
import v7_handoff as handoff
from v7_reference import compare
import v7_qualification as envelope
import zip219_qualification as policy
from zip219_preservation import NATIVE, PROFILE, RAW, SOURCES
from lean_artifacts import module_files
import nu8_capability_qualification as cutoff


OUTPUTS = {
    'zip219': (policy.PROBE, RAW, NATIVE, policy.EXAMPLE, str(handoff.PROOF)),
    'v7-shielded': tuple(map(str, (handoff.PROBE, handoff.SHIELDED, handoff.PROOF, handoff.DOWNSTREAM,
                                    handoff.SHIELDED_EXAMPLE, handoff.TRANSPARENT, handoff.TRANSPARENT_EXAMPLE))),
    'v7-transparent': (str(handoff.TRANSPARENT),),
    'fees-nsm': (fees.PROBE, fees.EXAMPLE, str(handoff.TRANSPARENT)),
}
PREFIX = {'zip219': 'evidence', 'v7-shielded': 'shielded', 'v7-transparent': 'transparent', 'fees-nsm': 'fees'}
REPORT = {'zip219': 'zip219-evidence.json', 'v7-shielded': 'v7-evidence.json',
          'v7-transparent': 'transparent-evidence.json', 'fees-nsm': 'fees-evidence.json'}


def content(item):
    return {k: item[k] for k in ('bytes', 'sha256')}


def _absolute(value):
    path = Path(value)
    require(path.is_absolute() and '..' not in path.parts and path.as_posix() == value,
            'noncanonical acquisition path')
    return path


def _identity(item):
    require(set(item) == {'path', 'bytes', 'sha256'} and type(item['bytes']) is int and item['bytes'] >= 0
            and re.fullmatch('[a-f0-9]{64}', item['sha256']), 'invalid file identity')
    return _absolute(item['path'])


def control_summary(output, label):
    transcript = ''.join((output / f'{label}.{stream}.log').read_text() for stream in ('stdout', 'stderr'))
    total, skipped = parse_unittest_count(transcript, label)
    passed = re.findall(r'^(test_\w+) \(__main__\.\w+\.\1\) \.\.\. ok$', transcript, re.MULTILINE)
    identities = unittest_identities(transcript, label, total, label)
    require(skipped == 0 and transcript.rstrip().endswith('\nOK') and
            len(re.findall(r'^Ran ', transcript, re.MULTILINE)) == 1 and
            len(set(passed)) == len(passed) == total and
            {label + '.' + name for name in MANDATORY_CASES[label + '.py']} <= set(identities),
            f'{label}: inconsistent control transcript')
    return dict(passedCases=sorted(passed), testsRun=total, executions=total, skipped=skipped)


class Run:
    def __init__(self, gate, root, output, source, digest, corpus, *, prior=None):
        self.gate, self.root, self.output = gate, root, output
        self.source, self.digest, self.corpus = source, digest, corpus
        self.receipt = receipt = load(output / 'receipt.json')
        require(compare(receipt['schemaVersion'], 1), 'unsupported qualification receipt schema')
        require(receipt['gate'] == gate and receipt['status'] == 'passed' and receipt['failure'] is None,
                'invalid qualification result')
        account = receipt['executionAccounting']
        report = load(output / REPORT[gate])
        record = report['handoff'] if gate == 'v7-shielded' else report
        self.cases = [[r['id'] for r in report['referenceCases']]]
        if gate == 'v7-shielded':
            inner = load(output / 'shielded-evidence.json')
            self.cases.append([r['id'] for r in inner['referenceCases']])
        self.context = context = record['context']
        self.origin = _identity(context['contract']).parents[1]
        self.original = _identity(account['evidence']).parent
        require(context['sourceSha256'] == account['sourceSha256'] == source, 'source inventory mismatch')
        require(digest == record['contractDigest'] == account['contractDigest'], 'foreign contract')
        if prior is None:
            saved = report['preservation']
            self.corpus_origin = _absolute(saved['corpus'])
            self.python = saved['pythonCommand']
            self.interpreter = saved['python']
            self.zip_output, self.zip_original = output, self.original
        else:
            self.zip_output, self.zip_original = prior.output, prior.original
            self.corpus_origin, self.python, self.interpreter = prior.corpus_origin, prior.python, prior.interpreter
            require(self.origin == prior.origin and context['toolchain'] == prior.context['toolchain'],
                    'mixed source roots or toolchains')
            if gate == fees.GATE:
                require(compare(context['nativeToolchain'], prior.context['nativeToolchain']),
                        'different native toolchain from preserved history')
        self.artifacts = {}
        for item in receipt['artifacts']:
            path = _identity(item)
            require(self.artifacts.setdefault(path, item) == item, f'conflicting artifact: {path}')
        self.builds = {name: self.artifacts[self.origin / name] for name in OUTPUTS[gate]}
        require(all(item['bytes'] > 0 for item in self.builds.values()), 'empty executable or build output')
        self._check_context()
        require(self.file(REPORT[gate]) == account['evidence'], 'unbound evidence')
        if gate == 'zip219':
            self._check_preservation(saved)

    def file(self, name):
        path = self.original / relative(str(name))
        item = {**identity(self.output / name), 'path': str(path)}
        require(self.artifacts.get(path) == item, f'unbound evidence: {name}')
        return item

    def input(self, name):
        name = relative(str(name)).as_posix()
        if name in self.builds:
            return self.builds[name]
        return {**identity(self.root / name), 'path': str(self.origin / name)}

    def control(self, label, *args):
        script = self.input(f'tests/{label}.py')
        return dict(label=label, command=[self.python, '-B', script['path'], *args, '-v'], exitCode=0,
                    script=script, stdout=self.file(label + '.stdout.log'), stderr=self.file(label + '.stderr.log'),
                    **control_summary(self.output, label))

    def _check_context(self):
        tool = self.context['toolchain']
        lean = tomllib.loads((self.root / 'toolchains.lock.toml').read_text())['lean']
        release = lean['release'].removeprefix('v')
        require(tool['selection'] == lean['toolchain'] and tool['pin'] == self.input('toolchains.lock.toml')
                and tool['leanVersion'].startswith(f'Lean (version {release},')
                and lean['source_commit'] in tool['leanVersion'] and f'Lean version {release})' in tool['lakeVersion'],
                'wrong compiler selection')
        for item in (tool['lean'], tool['lake'], tool['launcher'], self.interpreter):
            _identity(item)
            require(item['bytes'] > 0, 'empty tool')
        _absolute(tool['command'])
        _absolute(self.python)
        base = 'atlas/source/'
        lock, index = (load(self.root / base / name) for name in ('source.lock.json', 'source-manifest.json'))
        pins = {'zips/zip-0248.rst': envelope.ZIP, 'protocol/protocol.tex': lock['protocol_sha256'],
                'zips/zip-0273.md': handoff.ZIP273}
        require(lock['protocol_sha256'] == 'a38687446ed5be85e54d82e8879fc8137e45546dfe96dea33b48290c76cac3a8',
                'wrong protocol revision')
        binding = dict(sourceSha256=self.source, toolchain=tool, contract=self.input('requirements/current-contract.json'),
                       auditRoot=self.input('lean/Zcash/Meta/V7IntegrityAudit.lean'))
        owner = 'v7'
        if self.gate in ('zip219', fees.GATE):
            owner = 'fees' if self.gate == fees.GATE else 'zip219'
            binding.update(profile=self.input(PROFILE), inventory=self.input(f'fixtures/{owner}-requests.json'))
            native = self.context['nativeToolchain']
            pin = tomllib.loads((self.root / 'toolchains.lock.toml').read_text())['project']
            require(native.keys() == {'cargo', 'rustc'} and pin['rust_commit'] in native['rustc']['version'],
                    'wrong native toolchain')
            for name, info in native.items():
                require(info['version'].startswith(f"{name} {pin['rust']} ") and
                        _absolute(info['command']).name == _identity(info['binary']).name == name,
                        'wrong native build tool')
                _identity(info['launcher'])
            binding['nativeToolchain'] = native
            pins.update(('zips/' + k, v) for k, v in policy.PINS.items())
            if self.gate == fees.GATE:
                pins.update(('zips/' + k, v) for k, v in fees.PINS.items())
        binding['auditTool'] = self.input(f'tools/{owner}_integrity.py')
        files = [self.input(base + name) for name in ('source.lock.json', 'source-manifest.json')]
        for name, digest in pins.items():
            item = self.input(base + 'zcash-zips-source/' + name)
            require(item['sha256'] == digest and [f['sha256'] for f in index['files'] if f['path'] == name] == [digest],
                    f'wrong normative source: {name}')
            files.append(item)
        envelope.validate_pin(lock, index, files[2])
        require(compare(self.context, dict(binding, normative=files)), 'foreign gate context')

    def _check_preservation(self, saved):
        require(saved['scope'] == 'pure-staged-raw and native historical continuation; not NU8 consensus'
                and saved['sources'] == [self.input(p) for p in SOURCES], 'foreign preservation sources or scope')
        native = ['native-controls.json', 'configured-nu8-null.json', 'scheduled/stderr.log', 'null-positive/stderr.log',
                  'scheduled/session.jsonl', 'null-positive/session.jsonl']
        require(saved['nativeFiles'] == [self.file('native/' + p) for p in native], 'foreign native evidence')
        base = load(self.root / PROFILE)
        for variant, height in cutoff.VARIANTS.items():
            expected = deepcopy(base)
            expected['profileId'] = 'configured-regtest-nu7-nu8-' + variant
            if variant != 'omitted':
                expected['consensus']['activations']['nu8'] = height
            require(compare(load(self.output / f'profile-{variant}.json'), expected), 'wrong historical overlay')
        paths = module_files(Path(policy.preservation.MUTANT).with_suffix('.olean'))
        require(saved['mutantArtifacts'] == {role: self.file(str(path)) for role, path in paths.items()},
                'foreign guard mutation build')

    def roles(self, sources, *, exporting):
        """Keep the receipt's ordered, possibly repeated artifact occurrences."""
        retained, paths, occurrences = {}, {}, []
        base = PREFIX[self.gate]
        tool = self.context['toolchain']
        rebuild = {**self.builds, 'tools/lean': tool['lean'], 'tools/lake': tool['lake'],
                   'tools/launcher': tool['launcher'], 'tools/python': self.interpreter}
        for name, info in self.context.get('nativeToolchain', {}).items():
            for kind in ('launcher', 'binary'):
                rebuild[f'tools/{name}/{kind}'] = info[kind]
        omitted = {Path(item['path']): name for name, item in rebuild.items()}
        if exporting:
            require(self.origin == self.root and self.original == self.output and self.corpus == self.corpus_origin,
                    'export requires the original acquisition roots')
            for name, item in rebuild.items():
                require(identity(Path(item['path'])) == item, f'changed build or tool: {name}')
        for item in self.receipt['artifacts']:
            path = Path(item['path'])
            if path in omitted:
                name = omitted[path]
                require(item == rebuild[name], 'conflicting rebuild-only object')
                occurrences.append('rebuild/' + name)
                continue
            if path.is_relative_to(self.original):
                rel = path.relative_to(self.original)
                role, local = str(base / rel), self.output / rel
            elif path.is_relative_to(self.corpus_origin):
                rel = path.relative_to(self.corpus_origin)
                require(str(rel) in ('manifest.json', 'prefix.index.jsonl'), 'unexpected corpus role')
                role, local = str('corpus' / rel), self.corpus / rel
            else:
                rel = path.relative_to(self.origin)
                require(str(rel) in sources or item in self.context['normative'], 'unknown source role')
                role, local = str(rel), self.root / rel
            require(retained.setdefault(role, content(item)) == content(item), f'conflicting role: {role}')
            paths[role] = local
            occurrences.append(role)
        for item in self.context['normative']:
            role = str(Path(item['path']).relative_to(self.origin))
            require(retained.setdefault(role, content(item)) == content(item), 'conflicting normative role')
            paths[role] = self.root / role
        for stage in self.receipt['cases']:
            for key in ('stdin', 'stdout', 'stderr'):
                if key in stage:
                    path = _identity(stage[key])
                    require(path.is_relative_to(self.original) and self.artifacts.get(path) == stage[key],
                            f"{stage['label']}: unbound {key}")
        account = self.receipt['executionAccounting']
        components = [account] + ([account['shielded']] if self.gate == 'v7-shielded' else [])
        plan = dict(gate=self.gate, evidenceClass='retained observations', referenceCases=self.cases,
                    retained=retained, rebuildOnly=rebuild, artifactRoles=occurrences,
                    nativeToolchain=self.context.get('nativeToolchain'),
                    invocationLabels=[s['label'] for s in self.receipt['cases']],
                    origin=dict(source=str(self.origin), output=str(self.original), corpus=str(self.corpus_origin)),
                    toolchain=tool, normative=self.context['normative'],
                    requests=[row['requestSha256ById'] for row in components],
                    mutations=[row['mutations']['expected'] for row in components],
                    families=self.receipt['families'], receipt=base + '/receipt.json')
        if self.gate == fees.GATE:
            plan['transparentBoundary'] = account['transparentBoundary']
        return plan, paths


def continuation(run, *, exporting):
    """Derive each scheduled dispatch from the pinned prefix; no RocksDB replay."""
    native = cutoff.native
    rows, _ = native.checked_inputs(run.corpus, run.output / 'profile-scheduled.json')
    files = {}
    for row in rows:
        require(row['path'] == f"blocks/{row['height']:010}.raw", 'wrong corpus role')
        native.block(run.corpus, row)
        files['corpus/' + row['path']] = run.corpus / row['path']
    candidates = {f"{i:010}-{r['height']:010}-{r['rawSha256']}.raw": r['rawSha256']
                  for i, r in enumerate(rows[106:], 1)}
    scheduled = load(run.output / 'native/native-controls.json')['scheduled']
    require(scheduled['candidateFileCount'] == len(candidates)
            and scheduled['candidateFilesSha256'] == canonical_hash(candidates), 'native candidate inventory differs')
    if exporting:
        directory = run.output / 'native/scheduled/state/candidates'
        actual = {p.name: native.file_digest(p) for p in directory.iterdir() if p.is_file() and not p.is_symlink()}
        require(actual == candidates, 'missing or substituted native candidates')
    return rows, files
