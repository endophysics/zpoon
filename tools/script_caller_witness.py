"""One fixed, supplied-state composition witness from the checked Script history."""
from copy import deepcopy
import json

from historical_v5_bytes import _strict_equal
from observations import sha256
from review_transport import load, require, unique
from script_vm_composed import consumer

WITNESS = 'lean/Tests/ScriptCallerWitness.lean'
PREFIX = 'history/fork-worker.stdin.raw'
INPUT = 'history/script-history.input.jsonl'
OUTPUT = 'history/script-history.stdout.jsonl'
PROVIDERS = ('sha', 'blake', 'native')
FAILURE = dict(transaction=2, input=0, failure='falseTop')
BASELINE = 'baseline'
TARGETS = {'absent-interpreter-caller': 'finish', 'absent-staged-interpreter-caller': 'finishM'}


def selected(path, names):
    found = {}
    with path.open('rb') as stream:
        for line in stream:
            row = json.loads(line, object_pairs_hook=unique)
            name = row.get('request', {}).get('id')
            if name in names:
                require(name not in found, 'duplicate caller input: ' + name)
                found[name] = row
    require(found.keys() == set(names), 'missing caller input')
    return [found[name] for name in names]


def inputs(output):
    frame, = selected(output / INPUT, ['original-426'])
    good, bad = selected(output / OUTPUT, ['original-426', 'challenge-wrong-result'])
    receipts = frame['finalize']['receipts']
    request = frame['request']
    require(request['start'] == 0 and request['limit'] == len(bytes.fromhex(request['sourceHex'])) and
            request['parentHistoryRoot'] is None and good['status'] == 'ok' and good['before']['height'] == 425 and
            good['installed']['height'] == 426 and all(r['ok'] is True for r in receipts), 'wrong caller candidate')
    _strict_equal([good['request'], good['receivedAt'], good['preparedJobs']],
                  [request, frame['receivedAt'], [r['job'] for r in receipts]], 'caller candidate and native jobs')
    _strict_equal([bad['before'], bad['installed'], bad['request']['sourceHex'], bad['preparedJobs']],
                  [good['before'], good['before'], request['sourceHex'], good['preparedJobs']], 'caller negative context')
    trace = good['scriptTrace']
    consumer(good, trace, 'ok')
    consumer(bad, trace, FAILURE, challenge='wrong-result')
    require(bad['status'] == 'refused' and bad['kind'] == 'script' and bad['code'] == 'evaluation' and
            bad['retained'] is True and good['noteTreeTrace'] and good['historyTrace'], 'wrong caller control stage')
    return frame, good, bad


def binding(output, source, witness):
    deps = load(output / 'dependencies.json')
    return {'schema': 'zpoon.script-callers.v1', 'sourceSha256': source,
            'historySourceSha256': deps['sourceSha256'], 'contractDigest': deps['contractDigest'],
            'witnessSha256': sha256(witness),
            'inputs': {name: sha256(output / name) for name in (PREFIX, INPUT, OUTPUT, 'dependencies.json')},
            'providers': {key: deps['programs'][key] for key in PROVIDERS},
            'scope': 'Compatibility parent, original H426, native receipts intact; one synthetic verification result.'}


def expected(good, bad, name):
    def state(row):
        return {key: row[key] for key in ('height', 'tip', 'historyRoot')}
    parent = state(good['before'])
    success = dict(outcome='accepted', published=state(good['installed']))
    refusal = dict(outcome=FAILURE, published=parent)
    target = TARGETS.get(name)
    pairs = []
    for ordinal, row in enumerate((good, bad), 1):
        negative = row is bad
        staged_accepts = not negative or target == 'finishM'
        notes = deepcopy(good['noteTreeTrace']) if staged_accepts else []
        # The local provider owns a fresh job sequence. All other coordinates,
        # echoed inputs, results and the history calls are the original ones.
        for round_ in notes:
            round_['request']['job'] = ordinal
            reply, = round_['replies']
            reply['request']['job'] = ordinal
        verdict = FAILURE if negative else 'ok'
        pairs.append(dict(checked=row['scriptCheck']['checked'], check=verdict, checkM=verdict,
                          finish=success if not negative or target == 'finish' else refusal,
                          finishM=success if staged_accepts else refusal,
                          consumed=0 if target == 'finishM' else len(good['scriptCheck']['batches']),
                          historyTrace=good['historyTrace'] if staged_accepts else [], noteTreeTrace=notes))
    return dict(before=parent, preparedJobs=good['preparedJobs'], cases=pairs)


def classification(name):
    if name == BASELINE:
        return {'proof': 'elaborated', 'execution': 'positive and Script refusal'}
    return {'proof': 'expected proof failure', 'execution': 'behavioral distinction', 'caller': TARGETS[name]}
