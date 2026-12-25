"""Reconsume an independently authenticated NU8 parallel experiment slice, without starting workers."""
import argparse
import json
from pathlib import Path

from nu8_acceptance_campaign import Step, wire
from nu8_acceptance_exact import exact
from nu8_acceptance_identity import info
import nu8_parallel_audit as audit
import nu8_parallel_batch as batch
from nu8_parallel_fault_review import check_transport
import nu8_parallel_history as history
import nu8_parallel_scripts as scripts
import nu8_parallel_selection as selection
import nu8_transport_integration as transport
from review_transport import archive_files, digest, load, require

ROOT = Path(__file__).resolve().parents[1]


def _audit(folder, source, roots, paths):
    # Detached readback of audit evidence, not a local kernel execution.
    files = ('KernelAudit.lean', 'KernelAudit.log', 'inventory.json')
    exact(load(folder / 'manifest.json'), {name: info(folder / name) for name in files}, 'audit receipt')
    graph = load(folder / 'inventory.json')
    for module, row in graph.items():
        exact(row['source'], digest(source / 'lean' / (module.replace('.', '/') + '.lean')), 'audited module ' + module)
        exact(set(row['artifacts']), {'.ir', '.ir.sig', '.olean', '.olean.server', '.olean.private'}, 'artifact roles')
    text = (folder / 'KernelAudit.log').read_text()
    for root in roots:
        require('AXIOMS ' + root + ' standard allowlist only' in text, 'missing axiom audit ' + root)
    for root in ('main', 'Zcash.Runtime.NU8Acceptance.run'):
        for dep in paths:
            require(f'PATH {root} -> {dep}' in text, 'missing private body ' + dep)
        require(f'BODIES {root} no unreviewed substitution or sorry' in text, 'runtime body check')
    return {'modules': len(graph), 'roots': len(roots)}


def _vectors(folder, originals, providers):
    report = load(folder / 'report.json')
    exact([report['legacyNative'], report['pqNative'], report['pqLock']],
          [providers['native']['sha256'], providers['pq']['sha256'], digest(ROOT / scripts.pq_obs.LOCK)],
          'component realizations')
    vectors = scripts.vectors(originals)
    for strategy in ('serial', 'parallel'):
        responses = {}
        for family, (rows, expected) in zip(('legacy', 'pq'), vectors, strict=True):
            tag = strategy + '-' + family
            def file(suffix):
                return folder / (tag + '.' + suffix)
            exact(file('requests.jsonl').read_bytes(), b''.join(scripts.encoded(q) for _, _, q in rows), tag + ' sources')
            actual = [scripts.loads(line) for line in file('stdout.jsonl').read_text().splitlines()]
            if family == 'legacy':
                wanted = [dict(request=q, genuine=r, sent=r) for q, r in
                          scripts.v7_legacy_qualification.primitive_records(rows, expected)]
                exchanges = scripts.v7_legacy_provider.read_jsonl(file('native.jsonl'))
                exact(file('stderr').read_bytes(), b'', tag + ' unexpected diagnostics')
            else:
                wanted = scripts.pq_obs.exchanges(rows, expected, report['pqNative'], report['pqLock'])
                exchanges = [scripts.loads(line) for line in file('stderr').read_text().splitlines()]
            scripts.compare(rows, expected, actual, wanted, exchanges)
            exact(report[tag], dict(cases=len(actual), nativeExchanges=len(exchanges)), tag + ' counters')
            responses.update((r['id'], r) for r in actual)
        scripts.result_shapes(responses)
    return {f: report['parallel-' + f] for f in ('legacy', 'pq')}


def _transport(folder, inputs, *, legacy_wire_counters=False):
    return check_transport(folder, inputs, 2, legacy_wire_counters=legacy_wire_counters)


def _fault_pool(folder, inputs):
    label = ('local-future', 'h600', 'h601-bad-legacy-auth', 'h601')
    states = [('timeDeferred', 'local-future'), ('ok', ''), ('rejected', 'legacyScript'), ('ok', '')]
    fixture = load(ROOT / 'fixtures/nu8-acceptance/suffix.json')['cases']
    by_id = {row['id']: row for row in fixture}
    with (folder / 'stdout.jsonl').open('rb') as raw:
        previous = json.loads(raw.readline())
        exact([previous['status'], previous['height']], ['initialized', 599], 'live pool parent')
        for name, result in zip(label, states, strict=True):
            original = 'h600' if name == 'local-future' else name
            block = inputs / 'MixedFixtures' / (original + '.raw')
            exact(digest(block), by_id[original]['sha256'], 'live pool original')
            frame = {'sourceHex': block.read_bytes().hex(),
                     'receivedAt': by_id[original]['receivedAt'] - (7201 if name == 'local-future' else 0)}
            exact((folder / (name + '.request.json')).read_bytes(),
                  wire(Step(name, (name,)).request({name: frame}, previous)), name + ' live pool dispatch')
            reply = json.loads(raw.readline())
            [a] = reply['attempts']
            exact((reply['status'], reply['reason']), result, name + ' pool failure precedence')
            exact([a['generation'], reply['generation']], [previous['generation'], previous['generation']+1],
                  name + ' pool retirement')
            exact(a['stages'].count('fault-pool:checked'), int(original.startswith('h601')), 'pool check not reached')
            if result[0] != 'ok':
                transport.unpublished(name, previous, reply)
            previous = reply
        exact([previous['height'], raw.read()], [601, b''], 'live pool continuation')


def _censored_selection(folder, inputs, debug):
    """Preserve both different wall-clock outcomes. Neither is an equality witness."""
    manifest = load(folder / 'run.json')
    exact(manifest['programs']['shielded']['sha256'], debug, 'debug selection provider')
    for mode, expected in [('serial', ['blocked', 'operational', 'shielded timeout']),
                           ('parallel', ['rejected', 'rejected', 'shielded authorization'])]:
        sub = folder / mode
        receipt = load(sub / 'receipt.json')
        with (sub / 'requests.jsonl').open('rb') as qs, (sub / 'replies.jsonl').open('rb') as rs:
            found = False
            for i, row in enumerate(receipt['rows']):
                q, r = qs.readline() if i else b'', rs.readline()
                selection.observations.association(row, row[0], q, r)
                if row[0] == 'rejected-live-h602-bad-binding':
                    result = json.loads(r)
                    [a] = result['attempts']
                    exact([result['status'], a['status'], a['reason']], expected, 'debug outcome mislabelled')
                    exact(a['scope']['fingerprint'], digest(inputs / 'MixedFixtures/live-h602-bad-binding.raw'),
                          'debug candidate')
                    found = True
            require(found and not qs.read() and not rs.read(), 'debug witness inventory')


def _costs(comparison, selected, spend):
    rows = {}
    for label, session in comparison['sessions'].items():
        t = session['timing']
        summary = {'coldNs': t['coldBootNs'], 'warmRoundTripsNs': t['warmRoundTripsNs']}
        if 'pairs' in session:
            summary['attempts'] = [dict(case=r['case'], status=r['status'], reason=r['reason'],
                generation=a['generation'], charges=a['charges'], schedule=a.get('schedule'),
                density=a.get('models', {}).get('density'), observed=a.get('observed'),
                modelUnits={k: v['visiblePrefix'] for k, v in a.get('models', {}).get('models', {}).items()})
                for r in session['pairs'] for a in r['attempts']]
        rows[label] = summary
    return {'acceptance': rows, 'selection': selected['telemetry']['timing'], 'spend': spend['samples'],
            'units': {'selection': selected['telemetry']['units'], 'clock': 'nanoseconds',
                      'task': 'wall intervals, not CPU utilization', 'models': 'illustrative, not measured'}}


def review(root):
    # The reviewed selection, not the current trusted reader checkout,
    # supplies the old sources. No code is imported from that selection.
    source = root.parent / 'source'
    inputs, paired = root / 'inputs', root / 'exact'
    faults = _transport(root / 'transport', inputs, legacy_wire_counters=True)
    execution = load(paired / 'identity.json')
    programs = execution['realization']
    roles = load(root / 'build-roles.json')
    for name, stamp in execution['source'].items():
        retained = root / 'issued' / name
        exact(info(retained if retained.is_file() else source / name), stamp, 'issued source: ' + name)
    for role, record in programs.items():
        exact(roles['binaries'][role], {k: record[k] for k in ('sha256', 'bytes')}, 'executable ' + role)
    exact(roles['selectedContract'], info(source / 'requirements/current-contract.json'), 'synchronized selection')
    exact(load(root / 'spend/run.json')['binary']['sha256'], roles['binaries']['batch']['sha256'], 'batch executable')
    selected = load(root / 'selection/run.json')
    for role in ('native', 'sha', 'blake', 'pq', 'shielded'):
        exact(selected['programs'][role], programs[role], role + ' realization changed between strategies')
    exact(roles['issuedContract'], info(root / 'issued-contract.json'), 'historical selection')
    exact(roles['binaries']['selection']['sha256'], selected['programs']['selection']['sha256'], 'selection executable')
    exact(roles['host'], execution['host'], 'hardware and compiler inventory')
    for name in ('nu8-native', 'nu8-pq', 'nu8-shielded', 'main-hash'):
        record = load(root / 'providers/builds' / (name + '.json'))
        sources = root / 'providers' / record['sourceInventory']['path']
        exact(info(sources), {k: record['sourceInventory'][k] for k in ('bytes', 'sha256')}, 'provider source group')
        for path, stamp in load(sources).items():
            exact(info(source / path), stamp, 'synchronized source ' + path)
        for role, stamp in record['outputs'].items():
            label = 'shieldedDebug' if role == 'shielded' else role
            exact(roles['binaries'][label]['sha256'], stamp['sha256'], label + ' synchronized binary')
    # The debug-provider run is intentionally not an equality witness.
    abandoned = load(root / 'censored/3.json')
    prior = load(root / 'censored/2.json')
    exact([abandoned['status'], abandoned['reason']], ['operational', 'shielded timeout'], 'censoring class')
    transport.unpublished('censored', prior, abandoned)
    limited = load(root / 'censored/command.json')['programs']['shielded']
    debug = load(root / 'providers/builds/nu8-shielded.json')['outputs']['shielded']
    exact(limited['sha256'], debug['sha256'], 'censored binary identity')
    require(programs['shielded']['sha256'] != limited['sha256'], 'wrong realization label')
    _censored_selection(root / 'censored/selection', inputs, limited['sha256'])
    _fault_pool(root / 'faults', inputs)
    result = {'audit': _audit(root / 'audit', source, audit.REVIEWED_ROOTS, audit.REVIEWED_PATHS),
              'vectors': _vectors(root / 'scripts', root / 'legacy.jsonl', programs),
              'sites': scripts.retained(inputs / 'Campaign'), 'faults': faults}
    compared = history.check(inputs, root / 'products', paired, issued_contract=root / 'issued-contract.json')
    selected = selection.check(inputs, root / 'selection')
    spend = batch.check(root / 'spend', paired, list(batch.trials(paired / 'older-native-serial')))
    result.update(sessions=list(compared['sessions']), maxLive=compared['maximumObservedLive'],
                  replacement=selected['privateRefusal'], spendSamples=len(spend['samples']),
                  unsupported=spend['refused'], discrepancies=sum(s['discrepancies'] for s in spend['samples']))
    return result, _costs(compared, selected, spend)


def authenticate(root, seal):
    manifest = root / 'manifest.json'
    exact(digest(manifest), seal, 'untrusted distribution')
    descriptor = load(manifest)
    inventory = descriptor['files']
    exact(archive_files(root) - {'manifest.json'}, set(inventory), 'distribution inventory')
    for name, expected in inventory.items():
        exact(info(root / name), expected, 'distribution member ' + name)
    return descriptor


def checked(root, seal):
    authenticate(root, seal)
    result, costs = review(root / 'evidence')
    exact(load(root / 'matrix.json'), costs, 'cost matrix')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bundle', type=Path)
    parser.add_argument('--manifest-sha256', required=True)
    args = parser.parse_args()
    print(json.dumps(checked(args.bundle.resolve(), args.manifest_sha256), sort_keys=True))


if __name__ == '__main__':
    main()
