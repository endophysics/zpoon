"""Supplement *pinned pre-change* Script receipts for supplied-receipt replay.

These reconstructed calls and plaintext are independent reference results, not
fresh native observations. The sealed capture is never modified. No API accepts
an arbitrary frame for repair: selection occurs only after authenticating the
entire original capsule file against its pinned descriptor.
"""
from copy import deepcopy
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

from sapling_recovery_reference import recover_output, source_outputs
from historical_v5_bytes import _strict_equal
from utxo_provenance_reference import read_original

SCRIPT_AUTHORITY = 'b77442ec93db2bfe8c956cb5fdcf275ae6d7b8166cc175597e3e8b48fa696b6a'
_FILES = ('script-history.input.jsonl', 'script-fork.input.jsonl')


def _require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=256)
def expected_recovery(raw: bytes):
    """Return independently reconstructed modern head traces and projections."""
    traces, records = [], []
    for row in source_outputs(raw):
        trace, record = recover_output(bytes.fromhex(row['output']), raw_sha256=row['rawSha256'],
            branch_id=row['branchId'], format=row['format'], output_index=row['outputIndex'], start=row['start'])
        traces.append(trace)
        records.append(record)
    return traces, records


def _supplement(frame):
    receipts = frame['finalize']['receipts']
    selected = [r for r in receipts if r['job']['kind'] == 10]
    if not selected:
        return frame
    _require(len(selected) == 1 and all(r['ok'] is True and r['code'] == 'ok' for r in receipts),
             'not an exact successful historical frame')
    receipt, = selected
    request = frame['request']
    raw = bytes.fromhex(request['sourceHex'])
    _require(request['start'] == 0 and request['limit'] == len(raw), 'historical source extent')
    block = read_original(raw)
    _require(block.transactions and block.transactions[0].coinbase, 'historical source head')
    job = receipt['job']
    _require(job['txIndex'] == 0 and job['joinSplitIndex'] == 0 and
             job['rawSha256'] == block.raw_sha256 and job['blockHash'] == block.block_hash and
             job['parentHash'] == block.parent_hash, 'historical recovery job source')
    if block.transactions[0].version not in (5, 6):
        _require('saplingRecovery' not in receipt, 'unexpected historical recovery trace')
        return frame
    _require('saplingRecovery' not in receipt, 'historical frame already contains recovery trace')
    traces, records = expected_recovery(raw)
    _strict_equal(receipt['recoveredOutputs'], records, 'historical recovery DTO disagrees with source')
    result = deepcopy(frame)
    target, = [r for r in result['finalize']['receipts'] if r['job']['kind'] == 10]
    target['saplingRecovery'] = deepcopy(traces)
    return result


def load_pinned_script_frames(directory, filename='script-history.input.jsonl', *, descriptor='script-vm-capsule.json'):
    """Load authenticated capture frames, supplementing only original success frames.

    ``directory`` contains the original descriptor and the named original file;
    ``descriptor='script-capsule.raw'`` supports the retained-tree copy. The
    returned extra field is supplemental reference evidence, not native evidence.
    Other frames (including challenged/failed frames) remain byte-for-byte data
    equivalents of the authenticated capture.
    """
    _require(filename in _FILES, 'unsupported pinned Script file')
    directory = Path(directory)
    manifest_bytes = (directory / descriptor).read_bytes()
    _require(sha256(manifest_bytes).hexdigest() == SCRIPT_AUTHORITY, 'wrong Script capture authority')
    manifest = json.loads(manifest_bytes)
    content = (directory / filename).read_bytes()
    role = manifest['roles']['output/history/' + filename]
    _require(len(content) == role['bytes'] and sha256(content).hexdigest() == role['sha256'],
             'pinned Script input changed')
    frames = [json.loads(line) for line in content.splitlines()]
    result = []
    for frame in frames:
        name = frame['request']['id']
        # Both signed files contain original prefix frames. Never supplement a
        # challenge or a failed fork, even when it shares the same source.
        original = name.startswith('original-') and name.removeprefix('original-').isdigit()
        eligible = original or (filename == _FILES[1] and name == 'fork-valid-accepted')
        result.append(_supplement(frame) if eligible else frame)
    return result


def load_pinned_script_frame(directory, frame_id, filename='script-history.input.jsonl', *, descriptor='script-vm-capsule.json'):
    """Return exactly one identified pinned frame with supplemental recovery."""
    matches = [f for f in load_pinned_script_frames(directory, filename, descriptor=descriptor)
               if f['request']['id'] == frame_id]
    _require(len(matches) == 1, 'pinned Script frame identity/cardinality')
    return matches[0]
