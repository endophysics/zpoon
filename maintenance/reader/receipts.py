"""Read retained launch records as data. Absolute producer paths are labels only."""
from collections import Counter
from pathlib import Path
import json
import re
import shlex

from measure import obs, q
from controls import extra_suites
from review_transport import load, require, unique

# Frozen campaign anchors: canonical hash of sorted, fully qualified passed IDs
# (after matching discovery), and installed pins before the backlog-only update.
EXTRA_IDS = {
    'main': 'fad60ce2f7e7629789a0e1fb260f9e8bf12abc2b21f4d2f341a7c5ac9b6ba3ff',
    'nu8': 'b94ff587ea0df7792f0e37be82bd70c9de35cbdfa997e911eeb876259e65612a',
}
INSTALLED = {
    'main': '9eff00f7a0d045e741c4baeab5e4db3a4b1e4bc0',
    'nu8': 'a377283a683eb73ad6506f258c10c2c926118fbb',
}


def same(path, row, role='record'):
    require(isinstance(row, dict) and path.is_file() and not path.is_symlink()
            and type(row.get('bytes')) is int and path.stat().st_size == row['bytes']
            and obs.sha256(path) == row.get('sha256'), f'{role}: missing or substituted {path.name}')


def stream(path, row, role):
    require(isinstance(row, dict) and Path(row.get('path', '')).name == path.name,
            f'{role}: wrong stream path for {path.name}')
    same(path, row, role)


def success(row, role):
    require(isinstance(row, dict) and type(row.get('exitCode')) is int and row['exitCode'] == 0
            and row.get('timedOut', False) is False and row.get('failure') is None
            and row.get('resourceExceeded') is None,
            f'{role}: infrastructure failure or timeout, not a feature result')


def command(row, role):
    args = row.get('command')
    require(isinstance(args, list) and args and all(isinstance(s, str) for s in args),
            f'{role}: missing launch command')
    return args


def interpreter(row, role):
    python = command(row, role)[0]
    require(re.fullmatch(r'python3(?:\.\d+)?', Path(python).name), f'{role}: wrong interpreter')
    return python


def launch(folder, row, role, argv, *, cwd=None, stdin=None):
    success(row, role)
    require(row.get('label') == role and command(row, role) == argv, f'{role}: wrong launch command or role')
    if cwd is not None:
        require(row.get('sample') == role and row.get('cwd') == str(cwd), f'{role}: wrong sample or cwd')
    for key in ('stdout', 'stderr'):
        stream(folder / f'{role}.{key}.log', row.get(key), f'{role} {key}')
    if stdin is not None:
        stream(folder / stdin, row.get('stdin'), f'{role} stdin')
    else:
        require(row.get('stdin') is None, f'{role}: unexpected stdin')


def transcript(folder, label):
    return ''.join((folder / f'{label}.{k}.log').read_text() for k in ('stdout', 'stderr'))


def unittest_row(folder, row, selected, gate):
    """Validate the unittest portion, not the credit for named mutations."""
    mutation = gate == 'lean-integrity'
    label = selected.stem
    python = interpreter(row, label)
    launch(folder, row, label, [python, '-B', str(selected), '-v'])
    discovery = row.get('discovery')
    require(isinstance(discovery, dict), f'{label}: missing discovery')
    launch(folder, discovery, label + '.discovery', q.discovery_command(python, selected, ()))
    discovered = q.discovery_identities(selected, transcript(folder, label + '.discovery'))
    ran = transcript(folder, label)
    count, skipped = q.parse_unittest_count(ran, label)
    require(type(row.get('skipped')) is int and skipped == row['skipped'] == 0
            and type(row.get('testsRun')) is int and count == row['testsRun']
            and (mutation or (type(row.get('executions')) is int and count == row['executions'])),
            f'{label}: skipped or mismatched execution count')
    passed = q.unittest_identities(ran, label, count, label)
    require(discovered == passed == row.get('passedTestIds')
            and all(name.startswith(label + '.') for name in passed)
            and (mutation or sorted({name.rsplit('.', 1)[-1] for name in passed}) == row.get('passedCases')),
            f'{label}: discovery and execution identities disagree')
    # The two catalogs have different mandatory sets. Their complete frozen
    # identities are checked together by the gate, including in cross-track reports.
    if gate != 'catalog-integrity':
        mandatory = {label + '.' + name for name in q.MANDATORY_CASES.get(selected.name, ())}
        require(mandatory <= set(passed) if gate == 'extra' else mandatory == set(passed),
                f'{label}: required execution identities differ')
    return passed


def extra(track, src, folder):
    receipt = load(folder / 'executions.json')
    suites = extra_suites(track)
    rows = receipt.get('cases')
    require(receipt.get('partial') is True and isinstance(rows, list), 'expected scoped extra controls')
    expected = Counter(suites)
    actual = Counter(Path(row['script']['path']).name for row in rows)
    require(actual == expected, f'extra suite schedule: missing {list((expected-actual).elements())}; '
            f'duplicate or foreign {list((actual-expected).elements())}')
    ids = []
    for row in rows:
        selected = Path(row['script']['path'])
        script = src / 'tests' / selected.name
        label = script.stem
        same(script, row['script'], label)
        require(type(row.get('executions')) is int and row['executions'] > 0, f'{label}: no executed work')
        ids.extend(unittest_row(folder, row, selected, 'extra'))
    require(obs.canonical_hash(sorted(ids)) == EXTRA_IDS[track], 'extra required execution identities changed')
    require(type(receipt.get('executions')) is int and receipt['executions'] == len(ids),
            'extra validated execution total differs')
    return len(ids)


def quick_clients(checks, workspace):
    folder = checks / 'quick'
    reference = load(folder / 'reference.json')
    for mode in ('before', 'after'):
        for i in range(1, 4):
            role = f'{mode}-{i}'
            row = load(folder / f'{role}.json')
            launch(folder, row, role, [interpreter(row, role), '-B', 'tools/zpoon.py', 'consumer'], cwd=workspace)
            lines = (folder / f'{role}.stdout.log').read_text().splitlines()
            bindings = [json.loads(line.removeprefix('consumer binding '), object_pairs_hook=unique)
                        for line in lines if line.startswith('consumer binding ')]
            require(bindings == [reference['result']] and bindings[0]['resolvedImports'] == len(reference['bindings'])
                    and bindings[0]['importsSha256'] == obs.canonical_hash(reference['bindings']),
                    f'{role}: wrong client binding')
    return reference


def installed(track, checks, workspace, kind):
    folder = checks / 'public'
    row = load(folder / f'{kind}.json')
    args = [interpreter(row, kind), '-B', '-u', 'tools/public_consumer.py', '--visibility']
    if kind == 'git':
        args += ['--git-url', workspace.as_uri(), '--revision', INSTALLED[track]]
    launch(folder, row, kind, args, cwd=workspace)
    text = (folder / f'{kind}.stdout.log').read_text()
    require('network sandbox: verified' in text and
            f'public visibility: {3 if track == "nu8" else 2} isolated negative references, positive import: ok' in text,
            f'{kind}: sandbox or visibility observations missing')
    records = [line.split(' ', 1) for line in text.splitlines()
               if line.startswith(('public-consumer-observation ', 'public-leaf-observation '))]
    require([tag for tag, _ in records] == ['public-consumer-observation'] + ['public-leaf-observation'] * 2,
            f'{kind}: wrong installed client roles')
    clients = [json.loads(payload, object_pairs_hook=unique) for _, payload in records]
    package = clients[0]['package']
    for client, name in zip(clients, ('zpoonPublicClient', 'Blake2bClient', 'Blake2sClient'), strict=True):
        manifest = client['manifest']
        require(manifest['name'] == name and client.get('client', 'zpoonPublicClient') == name
                and len(manifest['packages']) == 1, f'{kind}: wrong installed client or package count')
        dep = manifest['packages'][0]
        require(dep['name'] == 'zcashLean' and dep['inherited'] is False and dep['configFile'] == 'lakefile.toml'
                and dep['manifestFile'] == 'lake-manifest.json', f'{kind}: wrong installed dependency')
        if kind == 'git' and name == 'zpoonPublicClient':
            require(dep['type'] == 'git' and dep['subDir'] == 'lean' and package.endswith('/.lake/packages/zcashLean/lean')
                    and dep['inputRev'] == dep['rev'] == args[-1] and dep['url'] == args[-3],
                    'git: installation revision, URL or subdirectory differs from requested dependency')
        else:
            require(dep['type'] == 'path' and dep['dir'] == package and dep['copy'] is False,
                    f'{kind}: wrong installed dependency path')
    return clients


def program(item):
    return {key: item[key] for key in ('path', 'bytes', 'sha256')}


def script_launches(src, checks, workspace, programs, provider):
    native = checks / 'native'
    baseline = load(native / 'historical-build.json')['programs']['native']
    require(baseline == {k: provider[k] for k in ('bytes', 'sha256')}, 'historical provider identity mismatch')
    actor = program(programs['script_vm_probe'])
    backend = program(provider)
    folder = native / 'script'
    require(load(folder / 'cases.json')['programs'] == [actor, backend], 'Script component program inventory')
    launch(folder, load(folder / 'probe.json'), 'probe', [actor['path'], backend['path']], cwd=workspace,
           stdin='input.jsonl')

    folder = native / 'original-script'
    record = load(folder / 'observations.json')
    launches = record.get('launch')
    require(isinstance(launches, list) and len(launches) == 1, 'original Script: expected one actor launch')
    row = launches[0]
    argv = command(row, 'actor')
    require(len(argv) == 2 and Path(argv[1]).name == 'record', 'original Script: expected recording proxy')
    launch(folder, row, 'actor', [actor['path'], argv[1]], stdin='input.jsonl')
    sources = record.get('sources')
    require(isinstance(sources, dict) and len(sources) == 4, 'original Script: missing source identities')
    for role, identity in (('actor', actor), ('provider', backend)):
        require(sources.get(identity['path']) == identity, f'original Script: wrong {role} identity')
    script = 'tools/historical_script_qualification.py'
    recorded = str(workspace / script)
    same(src / script, sources.get(recorded), 'original Script recorder')
    python = interpreter(load(checks / 'quick/before-1.json'), 'before-1')
    # sys.executable labels the proxy; identity() recorded its resolved path.
    # Pin the independently recorded mixed/programs.json interpreter bytes
    # without following a saved path or making native require the mixed slice.
    require(set(sources) == {actor['path'], backend['path'], recorded, python}
            and sources[recorded]['path'] == recorded
            and Path(sources[python]['path']).name == Path(python).name
            and sources[python]['bytes'] == 34640
            and sources[python]['sha256'] == '635ed205310195dfe5d70eea5dce52c138e315fab289c90b1f61f7e79072308e'
            and record['proxy'] == '#!/bin/sh\nexec ' + shlex.join([python, '-B', recorded, 'record']) + '\n',
            'original Script: recorder or interpreter association')
    return record['summary']


def nu8_launches(checks, workspace, programs, provider):
    import v7_legacy_qualification as v7
    folder = checks / 'native/legacy'
    inv = load(folder / 'inventory.json')
    expected = [program(programs[k]) for k in ('v7_legacy_probe', 'v7_legacy_outcomes')] + [program(provider)]
    require(inv['programs'] == expected, 'V7 program inventory mismatch')
    require(len(inv['launches']) == len(v7.COMMANDS), 'V7 missing launch')
    for (role, (cwd, cmd)), row in zip(v7.COMMANDS.items(), inv['launches'], strict=True):
        success(row, 'V7 ' + role)
        args = command(row, role)
        expected = list(cmd)
        if expected[0] == 'python3':
            expected[0] = interpreter(row, role)
        if role == 'probe':
            require(Path(args[-1]).name == 'native-proxy', 'V7 missing native proxy')
            expected[-1] = args[-1]
        elif role == 'outcomes':
            expected[-1] = provider['path']
        require(args == expected and row['cwd'] == str(workspace / cwd), f'V7 {role}: wrong command')
        # The older V7 records identify stdin only. original_observations checks the raw outputs.
        if role in ('outcomes', 'probe'):
            stream(folder / ('outcomes.jsonl' if role == 'outcomes' else 'requests.jsonl'), row['stdin'], role)
        else:
            require(row['stdin'] is None, f'V7 {role}: unexpected stdin')
    folder = checks / 'aggregate'
    comparison = load(folder / 'comparison.json')
    cwd = workspace / 'examples/downstream'
    launch(folder, load(folder / 'aggregate.json'), 'aggregate', ['lake', '--no-ansi', 'build', 'NU8Consumer'], cwd=cwd)
    launch(folder, load(folder / 'harmless.json'), 'harmless', ['lake', 'env', 'lean', comparison['edited']['path']], cwd=cwd)
    stream(folder / 'comment/NU8Consumer.lean', comparison['edited'], 'harmless aggregate')
