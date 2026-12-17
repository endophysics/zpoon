"""Run one source-built behavioral mutation per driver, without claiming a campaign."""
from copy import deepcopy
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import typed_coin_mutations as coin
import v7_digest_mutations as digest
from lean_artifacts import module_files
from mutation_module_closure import Closure
from v7_digest_json import equal


def shadow_representative(temp):
    """Prove selection in a separate fixture, then require refusal before spawning Lean."""
    project = temp / 'project'
    sources = project / 'lean'
    (sources / 'Zcash').mkdir(parents=True)
    for name in ('toolchains.lock.toml', 'lean/lean-toolchain'):
        shutil.copyfile(ROOT / name, project / name)
    client = sources / 'Zcash/Client.lean'
    client.write_text('module\nimport Std\nexample : (435 : Nat) = 435 := rfl\n')
    closure = Closure(project, ['Zcash.Client'], temp / 'pristine')
    fixture = temp / 'fixture'
    fixture.mkdir()
    (fixture / 'Std.lean').write_text('module\n@[expose] public def shadowWitness : Nat := 435\n')
    (fixture / 'Client.lean').write_text('module\nimport Std\nexample : shadowWitness = 435 := rfl\n')
    env = {**closure.env, 'LEAN_PATH': str(fixture)}
    for args in (['-o', 'Std.olean', 'Std.lean'], ['Client.lean']):
        subprocess.run([str(closure.lean), *args], env=env, cwd=fixture, check=True)
    print('isolated Std client selected the compiled shadowWitness = 435')
    for path in module_files(fixture / 'Std.olean').values():
        shutil.copyfile(path, closure.directory / path.name)
    launches = []
    sys.addaudithook(lambda event, args: launches.append(args[0]) if event == 'subprocess.Popen' else None)
    try:
        closure.compile('Zcash.Client')
    except ValueError as error:
        if 'unexpected module inventory member: Std.' not in str(error) or launches:
            raise
        print(f'{error}; compiler launches: {len(launches)}')
    else:
        raise AssertionError('compiled Std shadow passed the live inventory')


def digest_representative(temp):
    closure = Closure(ROOT, digest.ROOTS, temp / 'pristine')
    name = 'metadata'
    module, old, new, witness, _, _, _ = digest.FAULTS[name]
    source = digest._fault_source(ROOT, name, module, old, new)
    rows = digest._rows()
    req = deepcopy(rows[witness])
    req['route'] = 'pure' if req['op'] != 'index' else req.get('route', 'pure')
    requests = [req, deepcopy(rows[digest.POSITIVE[name]])]
    expected = [digest.reference.expected(q) for q in requests]
    baseline, native, fresh = digest._baseline_probe(ROOT, requests, closure)
    digest._require(equal(baseline, expected), 'baseline mismatch')
    digest._validate_baseline_processes(baseline, native, fresh)
    overlay = temp / 'mutant'
    changes = {digest.D + module: source}
    roots = [Closure.name(digest.PROBE)]
    logs, env, artifacts = digest._compile(ROOT, closure, overlay, changes, roots)
    digest._require(len(logs) == len(digest._modules(closure, changes, roots)) and
                    all(row['code'] == 0 for _, row in logs), 'compilation failed')
    observed, process = digest._run_probe(ROOT, overlay, env, requests, closure, artifacts, changes)
    digest._validate_process(observed, process)
    digest._validate_observations(name, requests, expected, observed)


def coin_representative(temp):
    closure = Closure(ROOT, coin.ROOTS, temp / 'pristine')
    spec = next(s for s in coin._EXPERIMENTS if s[0] == 'guard-null')
    name, module, old, new, _, _ = spec
    source = coin._source(ROOT, module, old, new, name)
    affected = closure.affected([Closure.name(coin.C + module)], coin._roots(spec))
    overlay = temp / 'mutant'
    env, expected = closure.overlay(overlay, affected)
    (overlay / coin.C / module).write_text(source)
    changes = {Closure.name(coin.C + module): source}
    logs = []
    for relative in coin._modules(spec, closure):
        closure.check(overlay, expected, changes)
        path = overlay / relative
        result = coin._process([str(closure.lean), '-R', str(overlay), '-o',
                                str(path.with_suffix('.olean')), str(path)], ROOT / 'lean', env)
        logs.append({'module': relative, **result})
        if result['code']:
            closure.check(overlay, expected, changes)
            break
        closure.produced(overlay, expected, Closure.name(relative))
    coin._validate_logs(spec, logs, closure)
    requests = coin._requests(spec, coin._rows())
    payload = coin._payload(requests)
    closure.check(closure.directory, closure.inventory)
    baseproc = coin._process([str(ROOT / 'lean/.lake/build/bin/typed_coin_probe')], ROOT / 'lean', closure.env, payload)
    baseline = coin._decode(baseproc, name + ' baseline')
    closure.check(closure.directory, closure.inventory)
    fresh = coin._process([str(closure.lean), '-R', str(closure.directory), '--run',
                           str(closure.directory / coin.PROBE)], ROOT / 'lean', closure.env, payload)
    coin._require(equal(coin._decode(fresh, 'fresh baseline'), baseline), 'fresh baseline mismatch')
    closure.check(closure.directory, closure.inventory)
    closure.check(overlay, expected, changes)
    mutantproc = coin._process([str(closure.lean), '-R', str(overlay), '--run',
                                str(overlay / coin.PROBE)], ROOT / 'lean', env, payload)
    closure.check(overlay, expected, changes)
    mutant = coin._decode(mutantproc, name + ' mutant')
    coin._validate_execution(spec, requests, baseline, baseproc, mutant, mutantproc)


if __name__ == '__main__':
    runners = {'digest': digest_representative, 'coin': coin_representative, 'shadow': shadow_representative}
    if len(sys.argv) != 2 or sys.argv[1] not in runners:
        raise SystemExit('usage: mutation_module_representatives.py {digest|coin|shadow}')
    with tempfile.TemporaryDirectory(prefix='module-representative-') as directory:
        runners[sys.argv[1]](Path(directory).resolve())
    print(sys.argv[1] + ': representative passed')
