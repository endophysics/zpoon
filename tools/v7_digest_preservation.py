"""Small live V5/V6 digest and NU8 boundary preservation controls.

The retained stdout is data, never executable code. Verification reconstructs the
required named observations and checks the source identities and exact artifacts;
it does not run Lean or import the producer's output as an oracle.
"""
import hashlib
import json
from pathlib import Path
import subprocess


SOURCES = {
    'v5': 'lean/Tests/Zip244History.lean',
    'v6': 'lean/Tests/Zip229Prepared.lean',
    'boundary': 'lean/Tests/V7DigestPreservation.lean',
}
FILES = {'v5.stdout', 'v6.stdout', 'boundary.stdout', 'record.json'}
V5 = {
    ('uses', 'zip244-prepared-sapling-spend-index-1'): 'accepted',
    ('uses', 'zip244-prepared-orchard-action-index-1'): 'accepted',
    ('refusals', 'zip244-prepared-sapling-spend-index-2-missing-authorization'): 'missing-authorization',
    ('context', 'zip244-prepared-prefix-identity-refusal'): 'predecessor-mismatch-1',
}
V6 = {
    'zip229-prepared-v6-same-block-transparent': 'accepted',
    'zip229-prepared-v6-ironwood-action': 'accepted',
    'zip229-prepared-v6-staged-ideal': 'accepted',
    'zip229-prepared-v6-missing-authorization': 'missing-authorization',
    'zip229-prepared-v6-transparent-suffix-refused': 'request-suffix',
}
BOUNDARY = {
    'fee-removal-positive': 'passed',
    'fee-empty-direction': 'passed',
    'fee-transparent-refused': 'passed',
    'complete-nu8-refused': 'passed',
}


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _digest(path):
    _require(path.is_file() and not path.is_symlink(), 'missing or indirect file: ' + str(path))
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _json_no_duplicates(text):
    def pairs(items):
        result = {}
        for key, value in items:
            _require(key not in result, 'duplicate JSON key: ' + key)
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=pairs)


def _line_report(path, prefix):
    lines = path.read_text(encoding='utf-8').splitlines()
    selected = [line[len(prefix):] for line in lines if line.startswith(prefix)]
    _require(len(selected) == 1, 'missing or duplicate report ' + prefix)
    return _json_no_duplicates(selected[0])


def _rows(rows):
    _require(isinstance(rows, list), 'expected case list')
    by_id = {}
    for row in rows:
        _require(isinstance(row, dict) and set(row) == {'id', 'expected', 'outcome', 'passed'},
                 'invalid control row')
        ident = row['id']
        _require(isinstance(ident, str) and ident not in by_id, 'duplicate control id')
        _require(row['passed'] is True and row['outcome'] == row['expected'], 'failed control: ' + ident)
        by_id[ident] = row['outcome']
    return by_id


def _observations(directory):
    report5 = _line_report(directory / 'v5.stdout', 'ZIP244_PREPARED_USE_GUARDS ')
    _require(set(report5) == {'aggregate', 'uses', 'refusals', 'context'}, 'invalid V5 report')
    groups = {name: _rows(rows) for name, rows in report5.items()}
    result = {}
    for (group, ident), outcome in V5.items():
        _require(groups[group].get(ident) == outcome, 'missing or wrong V5 control: ' + ident)
        result[ident] = outcome
    report6 = _line_report(directory / 'v6.stdout', 'ZIP229_PREPARED ')
    _require(set(report6) == {'cases'}, 'invalid V6 report')
    rows6 = _rows(report6['cases'])
    for ident, outcome in V6.items():
        _require(rows6.get(ident) == outcome, 'missing or wrong V6 control: ' + ident)
        _require(ident not in result, 'duplicate selected control')
        result[ident] = outcome
    lines = (directory / 'boundary.stdout').read_text(encoding='utf-8').splitlines()
    _require(lines == [key + '=' + value for key, value in BOUNDARY.items()], 'boundary controls differ')
    for ident, outcome in BOUNDARY.items():
        _require(ident not in result, 'duplicate selected control')
        result[ident] = outcome
    return dict(sorted(result.items()))


def verify(root: Path, directory: Path) -> dict:
    root, directory = Path(root), Path(directory)
    _require(directory.is_dir() and not directory.is_symlink(), 'missing preservation directory')
    _require({p.name for p in directory.iterdir()} == FILES, 'unexpected preservation artifacts')
    _require((directory / 'record.json').is_file() and not (directory / 'record.json').is_symlink(),
             'missing or indirect preservation record')
    record = _json_no_duplicates((directory / 'record.json').read_text(encoding='utf-8'))
    _require(set(record) == {'schema', 'sources', 'stdout', 'outcomes'} and
             record['schema'] == 'zpoon.v7-digest-preservation.v1', 'invalid preservation record')
    _require(record['sources'] == {path: _digest(root / path) for path in SOURCES.values()},
             'preservation source changed')
    _require(record['stdout'] == {name + '.stdout': _digest(directory / (name + '.stdout'))
                                  for name in SOURCES}, 'preservation output changed')
    outcomes = _observations(directory)
    _require(record['outcomes'] == outcomes, 'preservation outcomes differ')
    return outcomes


def run(root: Path, directory: Path) -> dict:
    root, directory = Path(root).resolve(), Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    _require(not directory.is_symlink() and not any(directory.iterdir()), 'preservation directory not empty')
    for name, source in SOURCES.items():
        completed = subprocess.run(['lake', 'env', 'lean', str(Path(source).relative_to('lean'))],
                                   cwd=root / 'lean', stdin=subprocess.DEVNULL,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   timeout=300, check=False)
        _require(completed.returncode == 0 and not completed.stderr,
                 name + ' Lean control failed: ' + completed.stderr.decode('utf-8', 'replace') +
                 completed.stdout.decode('utf-8', 'replace'))
        (directory / (name + '.stdout')).write_bytes(completed.stdout)
    outcomes = _observations(directory)
    record = {'schema': 'zpoon.v7-digest-preservation.v1',
              'sources': {path: _digest(root / path) for path in SOURCES.values()},
              'stdout': {name + '.stdout': _digest(directory / (name + '.stdout')) for name in SOURCES},
              'outcomes': outcomes}
    (directory / 'record.json').write_text(json.dumps(record, sort_keys=True, indent=2) + '\n', encoding='utf-8')
    return verify(root, directory)
