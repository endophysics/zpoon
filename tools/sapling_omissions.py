"""Distinguishing controls at the actual consumer boundary, never consensus verdicts."""
from copy import deepcopy
import json

from historical_v5_bytes import _strict_equal
from qualification import QualificationError, require
import sapling_boundary as boundary
import sapling_components as components
import sapling_context as context
import sapling_evidence as retained
import sapling_replay as replay


def compare(reports, expected, cases, families, additional, counts):
    """Compare both decoded summaries *after* identity checks to independent wire replay."""
    history, forks = reports
    _strict_equal(cases, history['cases'] + forks['cases'] + additional, 'Sapling outer cases')
    _strict_equal(families, history['families'] | forks['families'] | counts, 'Sapling outer families')
    _strict_equal(history, expected[0], 'Sapling primary replay')
    _strict_equal(forks, expected[1], 'Sapling checked replay')


def challenge(reports, expected, cases, families, additional, counts, artifacts, original, stage, native, runtime,
              *, legacy_linux=False):
    compare(reports, expected, cases, families, additional, counts)
    results = []

    def reject(name, action, reason):
        try:
            action()
        except ValueError as exc:
            require(reason in str(exc), f'{name}: incidental refusal: {exc}')
            results.append({'id': name, 'class': 'evidence-consumer-refusal', 'reason': str(exc)})
            return
        raise QualificationError(name + ': accepted unsupported Sapling evidence')

    items = replay.roles(artifacts, original, legacy_linux=legacy_linux)
    for name, submission in (
        ('three-summary-artifacts-only', [items[k] for k in (replay.HISTORY, replay.FORKS, replay.SEAL)]),
        ('missing-role', [a for a in artifacts if a != items['checked/sapling-context-native.stdout.raw']]),
        ('duplicate-role', [*artifacts, artifacts[0]]),
        *((('missing-discovery', [a for a in artifacts if a != items['retained/test_sapling_evidence.discovery.stdout.log']]),)
          if not legacy_linux else ()),
        ('missing-checked-work', [a for a in artifacts if a != items['checked/' + context.HISTORIES[1] + '.stdout.log']]),
        ('missing-boundary-execution', [a for a in artifacts if a != items['sapling-boundary.stdout.log']])):
        reject(name, lambda: replay.roles(submission, original, legacy_linux=legacy_linux), 'evidence role')

    # Alter the decoded child reports and construct matching outer rows. These
    # probes must reach semantic comparison, not fail at a stale checksum.
    for name, reason in (
        ('zero-tests-and-nonzero-test-exit', 'Sapling primary replay'),
        ('context-test-zero', 'Sapling checked replay'),
        *((('substituted-test-owner', 'passedTestIds'), ('failed-context-discovery', 'discovery.exitCode'))
          if not legacy_linux else ()),
        ('context-negative-rejected-at-queue-not-batch', 'failureStage'),
        ('stale-checked-observation-hashes', 'checkedObservationSha256'),
        ('v4-positive-downgraded-to-structural-summary', 'key set differs'),
        ('different-valid-exchange', 'frames.native'),
        ('changed-source-same-verdict', 'raw.sha256'),
        ('changed-context-same-verdict', 'coin.value'),
        ('missing-known-anchor-prerequisite', 'key set differs'),
        ('missing-checked-installation', 'installation: JSON key set differs'),
        ('foreign-equal-net-installation', 'installation.transactions'),
        ('foreign-equal-net-output-only', 'installation.transactions'),
        ('wrong-live-installation', 'installation.live.after'),
        ('wrong-checked-installation', 'installation.checked.after'),
        ('lost-refusal-parent', 'retainedSaplingValueBalance'),
        ('zero-native-work', 'executions'), ('zero-checked-work', 'executions')):
        changed = deepcopy(reports)
        outer = changed[0]['cases'] + changed[1]['cases'] + additional
        by_id = {c['id']: c for c in outer}
        fork = by_id[context._ACCEPT]
        if name == 'zero-tests-and-nonzero-test-exit':
            for key in (retained._TEST, context._CONTROLS):
                by_id[key].update(testsRun=0, exitCode=1)
        elif name == 'context-test-zero':
            by_id[context._CONTROLS].update(testsRun=0, exitCode=1)
        elif name == 'substituted-test-owner':
            ids = by_id[retained._TEST]['passedTestIds']
            ids[0] = 'test_sapling_evidence.Foreign.' + ids[0].rsplit('.', 1)[-1]
        elif name == 'failed-context-discovery':
            by_id[context._CONTROLS]['discovery']['exitCode'] = 1
        elif name == 'context-negative-rejected-at-queue-not-batch':
            for variant in context._VARIANTS:
                by_id[context._PREFIX + 'native-' + variant]['failureStage'] = 'queue'
        elif name == 'stale-checked-observation-hashes':
            for case in changed[1]['cases']:
                if 'checkedObservationSha256' in case:
                    case['checkedObservationSha256'] = '0' * 64
        elif name == 'v4-positive-downgraded-to-structural-summary':
            v4 = by_id[retained._SOURCES[retained._V4]]
            for key in set(v4) - {'id', 'receiptLevel', 'executions'}:
                del v4[key]
        elif name == 'different-valid-exchange':
            fork['frames']['native'] = fork['frames']['retry']
        elif name == 'changed-source-same-verdict':
            fork['raw']['sha256'] = by_id[retained._SOURCES[429]]['raw']['sha256']
        elif name == 'changed-context-same-verdict':
            fork['origins']['inputs'][0]['coin']['value'] += 1
        elif name == 'missing-known-anchor-prerequisite':
            del by_id[retained._NEGATIVE]['unchangedParent']
        elif name == 'missing-checked-installation':
            del fork['installation']['checked']
        elif name == 'foreign-equal-net-installation':
            fork['installation']['transactions'][2]['bundle'] = by_id[context._V6]['installation']['transactions'][1]['bundle']
        elif name == 'foreign-equal-net-output-only':
            by_id[context._INSTALL_IDS[426]]['installation']['transactions'][2]['bundle'] = (
                by_id[context._INSTALL_IDS[425]]['installation']['transactions'][1]['bundle'])
        elif name == 'wrong-live-installation':
            fork['installation']['live']['after'] += 1
        elif name == 'wrong-checked-installation':
            by_id[context._V6]['installation']['checked']['after'] += 1
        elif name == 'lost-refusal-parent':
            by_id[context._ANCHOR]['retainedSaplingValueBalance'] -= 1
        elif name == 'zero-native-work':
            by_id[retained._SOURCES[429]]['executions'] = 0
        else:
            by_id[context._V6]['executions'] = 0
        reject(name, lambda: compare(changed, expected, outer, families, additional, counts), reason)

    for test in list(components.NATIVE_TESTS)[:2]:
        for fault in ('missing', 'zero', 'ignored', 'old-binary'):
            report = deepcopy(native)
            result = next(r for r in report['results'] if r['test'] == test)
            if fault == 'missing':
                report['results'].remove(result)
                report['executedTests'].remove(test)
                reason = 'mandatory native tests'
            elif fault == 'old-binary':
                report['executable']['sha256'] = '0' * 64
                reason = 'Rust test binary'
            else:
                result['stdout'] = ('running 0 tests\n' if fault == 'zero' else
                                    result['stdout'].replace(' ... ok', ' ... ignored'))
                reason = 'one successful native test'
            reject(test + ':' + fault, lambda: components.native_cases(stage, report), reason)
    matrix = (runtime / 'sapling-boundary.stdout.log').read_text().splitlines()
    reject('one-line-boundary-summary', lambda: boundary._rows('{"status":"passed"}'), 'invalid Sapling boundary row')
    for case in ('negative-net', 'cofactor-kernel', 'plan-pure-staged'):
        changed = [next(line for line in matrix if json.loads(line)['id'] == 'subgroup')
                   if json.loads(line)['id'] == case else line for line in matrix]
        reject('replace-' + case, lambda: boundary._rows('\n'.join(changed)), 'duplicate Sapling boundary row')
    for family in sorted(boundary.FAMILIES):
        subset = '\n'.join(line for line in matrix if json.loads(line)['family'] != family)
        reject('omit-' + family, lambda: boundary._rows(subset), 'incomplete Sapling boundary matrix')
    return results
