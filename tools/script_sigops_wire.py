"""Numeric transport observations only. A decoded frame is not an accepted block."""
from copy import deepcopy
from pathlib import Path

from historical_capture import records, require
from historical_v5_bytes import _strict_equal
from observations import identity
from qualification import run_process
from script_sigops_exchange import SCHEMA, wire


# The adapter uses u64 internally; its *count* is still a u32 on this wire.
# Exercise a real u64 receipt field independently, not by widening sigops.
CASES = {
    'sigops': (0, 19999, 20000, 20001, 80_000_000, 2**32-1, 2**32, 2**64-1, 2**64, -1, 1.5, True),
    'leafCount': (0, 2**32, 2**64-1, 2**64, -1, 1.5),
}
COUNT = sum(map(len, CASES.values()))


def witnesses(output):
    frame, = records((output / 'p2sh/header.healthy.jsonl').read_bytes())
    for key, values in CASES.items():
        kind, width = (0, 32) if key == 'sigops' else (9, 64)
        base, = (r for r in frame['receipts'] if r['job']['kind'] == kind)
        for value in values:
            row = deepcopy(base)
            if key == 'sigops':
                row[key] = value
            else:
                row['history'][key] = value
            if type(value) is not int or value < 0:
                verdict = {'malformed': 'unsigned integer expected'}
            elif value >= 1 << width:
                verdict = {'malformed': f'u{width} out of range'}
            else:
                result = {k: row[k] for k in ('job', 'ok', 'code', 'sigops')}
                result[key] = value
                verdict = {'receipts': [result]}
            yield dict(**SCHEMA, command='finalize', receipts=[row]), verdict


def legacy_roles(adapter):
    # A failed authorization stops before count agreement. The four successful
    # transactions reach checkRows for each of the three SDK drivers.
    for i, name in enumerate(('p2sh-success', 'ordered-prevouts', 'non-p2sh', 'coinbase')):
        source = adapter['cases'][name]
        additional = int(name in ('p2sh-success', 'ordered-prevouts'))
        for label in ('native', 'mutant', 'unguarded'):
            frame = dict(**SCHEMA, command='finalize', receipts=[adapter[label][i]])
            wrong = (label == 'mutant' and additional == 1) or (label == 'unguarded' and name == 'non-p2sh')
            yield (dict(transaction=source['transaction'], ordinal=source['job']['txIndex'], finalize=frame),
                   dict(additional=additional, agrees=not wrong))


def observations(output, adapter):
    if adapter is None:
        return 'receipt-wire', witnesses(output)
    return 'legacy-role', legacy_roles(adapter)


def check_evidence(output, probe, launch, adapter=None):
    label, pairs = observations(output, adapter)
    _strict_equal([launch['command'], launch['exitCode'], launch['timedOut']],
                  [[str(probe), '--' + label], 0, False], label + ' reader launch')
    for key, suffix in (('stdin', 'input.jsonl'), ('stdout', 'stdout.log'), ('stderr', 'stderr.log')):
        path = output / f'{label}.{suffix}'
        require(identity(path) == launch[key], f'{label}: evidence changed')
    inputs, expected = zip(*pairs)
    _strict_equal(records(Path(launch['stdin']['path']).read_bytes()), list(inputs), label + ' input')
    _strict_equal(records(Path(launch['stdout']['path']).read_bytes()), list(expected), label + ' result')


def run(root, output, probe, adapter=None):
    label, pairs = observations(output, adapter)
    path = output / f'{label}.input.jsonl'
    path.write_bytes(b''.join(wire(frame) for frame, _ in pairs))
    launches = []
    run_process(root, output, label, [str(probe), '--' + label], launches, stdin=path, timeout=30)
    check_evidence(output, probe, launches[0], adapter)
    return launches[0]
