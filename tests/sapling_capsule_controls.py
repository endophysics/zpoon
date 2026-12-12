"""Exercise relocated evidence with an actual, valid exchange from another Sapling selection."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from historical_capture import records
from mixed_block_context import _load
from observations import identity
from qualification import QualificationError, require
import sapling_capsule as capsule
from sapling_qualification import context, replay, consume


def exchange(directory):
    report = _load(directory / replay.FORKS, 'Sapling positive')
    positive, = [c for c in report['cases'] if c['id'] == context._ACCEPT]
    ref = positive['frames']['native']
    result = {}
    for key, side in (('request', 'stdin'), ('response', 'stdout')):
        item = ref[key]
        with (directory / 'checked' / (ref['session'] + '.' + side + '.raw')).open('rb') as stream:
            stream.seek(item['offset'])
            value = stream.read(item['bytes'])
        require(sha256(value).hexdigest() == item['sha256'], 'foreign exchange hash differs')
        result[key], = records(value)
    receipts = result['response']['receipts']
    require(receipts and all(r['ok'] is True for r in receipts) and result['request']['jobs'] == [r['job'] for r in receipts],
            'foreign exchange is not a successful native execution')
    selection = _load(directory / replay.SEAL, 'frame authority')
    return {**ref, 'stageSha256': selection['authority']['sha256']}, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--capsule', type=Path, required=True)
    parser.add_argument('--expected-manifest-sha256', required=True)
    parser.add_argument('--other-runtime', type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    directory = args.capsule.resolve(strict=True)
    print(json.dumps(capsule.verify(root, directory, args.expected_manifest_sha256)))
    base = directory / capsule.GATE / 'runtime'
    stage_path = directory / capsule.LANE / capsule.OBSERVATION
    gate = _load(directory / capsule.GATE / capsule.OBSERVATION, 'selection')
    peer, previous = exchange(args.other_runtime)
    live, current = exchange(base)
    # A deterministic fixture can produce byte-identical requests and replies
    # on different runs. Its stage association must still be distinguishing.
    require(peer['stageSha256'] == identity(args.other_runtime / capsule.OBSERVATION)['sha256'] and
            peer['stageSha256'] != live['stageSha256'], 'expected a separately sealed exchange')
    print(json.dumps({'foreignAuthority': peer['stageSha256'], 'sameExchangeBytes': previous == current}))
    for name, reason in [('foreign-valid-exchange', 'frames.native'), ('rehashed-batch-to-queue', 'failureStage')]:
        with TemporaryDirectory() as temp:
            runtime = Path(temp).resolve()
            for role in replay.ROLES:
                if role != replay.FORKS:
                    (runtime / role).parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(base / role, runtime / role)
            receipt = _load(base / 'receipt.json', 'outer receipt')
            child = _load(base / replay.FORKS, 'child report')
            for report in (receipt, child):
                for case in report['cases']:
                    if name == 'foreign-valid-exchange' and case['id'] == context._ACCEPT:
                        case['frames']['native'] = peer
                    elif name == 'rehashed-batch-to-queue' and case['id'].startswith('sapling-context-native-'):
                        case['failureStage'] = 'queue'
            path = runtime / replay.FORKS
            path.write_text(json.dumps(child, sort_keys=True))
            artifact, = [f for f in receipt['artifacts'] if f['path'].endswith('/' + replay.FORKS)]
            artifact.update(replay.identified(path, artifact['path']))
            (runtime / 'receipt.json').write_text(json.dumps(receipt, sort_keys=True))
            outer = _load(runtime / 'receipt.json', name)
            try:
                consume(outer['cases'], outer['families'], outer['artifacts'], gate['sourceSha256'], gate['contractSha256'],
                        stage_path, _load(stage_path, capsule.LANE), gate['executables'], gate['command'], runtime, root,
                        gate['toolchains'])
            except QualificationError as exc:
                require(reason in str(exc), f'{name}: incidental refusal: {exc}')
                print(json.dumps({'id': name, 'class': 'evidence-consumer-refusal', 'reason': str(exc),
                                  'changedReceiptSha256': identity(runtime / 'receipt.json')['sha256']}))
            else:
                raise QualificationError(name + ': accepted foreign or changed evidence')


if __name__ == '__main__':
    main()
