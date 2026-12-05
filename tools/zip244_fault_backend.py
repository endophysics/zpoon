#!/usr/bin/env python3
"""Selectable adversarial primitive provider for ZIP 244 staged transport checks."""
from copy import deepcopy
import hashlib
import json
import os
import sys


# First-layer batch edits use the header selector and their original ordinals.
FAULTS = {
    'job': 'request-mismatch', 'occurrence': 'request-mismatch',
    'request': 'request-mismatch', 'index': 'request-mismatch',
    'stage': 'request-mismatch', 'personalization': 'request-mismatch',
    'input': 'request-mismatch', 'reordered': 'request-mismatch',
    'missing': 'wrong-cardinality', 'duplicate': 'request-mismatch',
    'surplus': 'wrong-cardinality', 'wrong-width': 'digest-width',
    'exact-echo-wrong-digest': 'independent-comparison',
}

# These modes require a stage/ordinal selector. They deliberately leave every
# preceding exchange untouched: each provider process sees exactly one layer.
STAGED_FAULTS = {
    'stale': 'request-mismatch',
    'missing': 'wrong-cardinality',
    'duplicate': 'request-mismatch',
    'reordered': 'request-mismatch',
    'wrong-association': 'request-mismatch',
    'replay': 'request-mismatch',
    'wrong-width': 'digest-width',
    'drop-version': 'request-mismatch',
    'orchard-for-ironwood': 'request-mismatch',
    'authorization-for-signature': 'request-mismatch',
    'exact-echo-wrong-digest': 'independent-comparison',
}

_FAULT = 'ZPOON_ZIP244_TRANSPORT_FAULT'
_STAGE = 'ZPOON_ZIP244_TRANSPORT_STAGE'
_ORDINAL = 'ZPOON_ZIP244_TRANSPORT_ORDINAL'
_REPLAY = 'ZPOON_ZIP244_TRANSPORT_REPLAY_REPLY'


def flip(wire: str) -> str:
    data = bytes.fromhex(wire)
    return bytes((data[0] ^ 1,)).hex() + wire[2:]


def _selector(requests: list[dict[str, object]]) -> int | None:
    """Locate one exact reply slot, or leave this batch truthful."""
    stage = os.environ.get(_STAGE, 'v5Header')
    ordinal_text = os.environ.get(_ORDINAL, '0')
    try:
        ordinal = int(ordinal_text)
    except ValueError as error:
        raise ValueError(f'{_ORDINAL} is not a decimal ordinal') from error
    if ordinal < 0:
        raise ValueError(f'{_ORDINAL} is negative')
    matching = [index for index, request in enumerate(requests) if request.get('stage') == stage]
    if not matching:
        return None
    if ordinal >= len(requests) or requests[ordinal].get('stage') != stage:
        raise ValueError(f'fault selector {stage!r}/{ordinal} does not name this batch')
    if matching != [ordinal]:
        raise ValueError(f'fault selector {stage!r}/{ordinal} is not unique in this batch')
    return ordinal


def _replay_reply() -> dict[str, object]:
    raw = os.environ.get(_REPLAY)
    if raw is None:
        raise ValueError(f'replay mode requires {_REPLAY}')
    try:
        replay = json.loads(raw)
    except json.JSONDecodeError as error:
        raise ValueError(f'{_REPLAY} is not JSON') from error
    if not isinstance(replay, dict):
        raise ValueError(f'{_REPLAY} is not a reply object')
    return replay


def _mutate(fault: str, replies: list[dict[str, object]], selected: int) -> None:
    if fault == 'stale':
        job = replies[selected]['job']
        if not isinstance(job, int) or isinstance(job, bool) or job == 0:
            raise ValueError('stale reply needs a positive job coordinate')
        replies[selected]['job'] = job - 1
    elif fault == 'missing':
        replies.pop(selected)
    elif fault == 'duplicate':
        if len(replies) < 2:
            raise ValueError('duplicate reply needs a sibling')
        sibling = selected + 1 if selected + 1 < len(replies) else selected - 1
        replies[selected] = deepcopy(replies[sibling])
    elif fault == 'reordered':
        if len(replies) < 2:
            raise ValueError('reordered reply needs a sibling')
        sibling = selected + 1 if selected + 1 < len(replies) else selected - 1
        replies[selected], replies[sibling] = replies[sibling], replies[selected]
    elif fault == 'wrong-association':
        replies[selected]['input'] = flip(str(replies[selected]['input']))
    elif fault == 'replay':
        # The caller provides a reply captured from a separate truthful signing
        # request. Do not synthesize or repair its original association metadata.
        replies[selected] = _replay_reply()
    elif fault == 'wrong-width':
        replies[selected]['digest'] = str(replies[selected]['digest'])[2:]
    elif fault == 'drop-version':
        if replies[selected].pop('version') != 6:
            raise ValueError('version substitution requires a real ZIP 229 request')
    elif fault == 'orchard-for-ironwood':
        if replies[selected]['stage'] != 'v6Ironwood':
            raise ValueError('pool substitution requires the Ironwood parent')
        replies[selected]['stage'] = 'v6Orchard'
    elif fault == 'authorization-for-signature':
        if replies[selected]['stage'] != 'v6Signature':
            raise ValueError('root substitution requires the V6 signature root')
        replies[selected]['stage'] = 'v6Auth'
    elif fault == 'exact-echo-wrong-digest':
        replies[selected]['digest'] = flip(str(replies[selected]['digest']))
    else:
        raise ValueError(f'not a targeted ZIP 244 transport experiment: {fault}')


def _legacy_mutate(fault: str, replies: list[dict[str, object]]) -> None:
    if len(replies) < 2 or 'request' not in replies[0] or not replies[0]['input']:
        raise ValueError('transport fixture lacks two ordered replies or a signing ordinal')
    if fault in {'job', 'occurrence', 'request', 'index'}:
        replies[0][fault] += 1
    elif fault == 'stage':
        replies[0]['stage'] = 'v5Auth'
    elif fault in {'personalization', 'input'}:
        replies[0][fault] = flip(replies[0][fault])
    elif fault == 'reordered':
        replies[0], replies[1] = replies[1], replies[0]
    elif fault == 'missing':
        replies.pop()
    elif fault == 'duplicate':
        replies[1] = deepcopy(replies[0])
    elif fault == 'surplus':
        replies.append(deepcopy(replies[-1]))
    elif fault == 'wrong-width':
        replies[0]['digest'] = replies[0]['digest'][2:]
    else:
        replies[0]['digest'] = flip(replies[0]['digest'])


def main() -> None:
    fault = os.environ[_FAULT]
    if fault not in {*FAULTS, *STAGED_FAULTS, 'truthful'}:
        raise ValueError(f'not a ZIP 244 transport experiment: {fault}')
    requests = json.load(sys.stdin)
    if not isinstance(requests, list) or not all(isinstance(request, dict) for request in requests):
        raise ValueError('primitive provider requires a request array')
    replies = [{**request, 'digest': hashlib.blake2b(bytes.fromhex(request['input']),
                  digest_size=32, person=bytes.fromhex(request['personalization'])).hexdigest()}
               for request in requests]
    targeted = _STAGE in os.environ or _ORDINAL in os.environ
    selected = None if fault == 'truthful' else _selector(requests)
    if targeted and fault in STAGED_FAULTS and selected is not None:
        _mutate(fault, replies, selected)
    elif fault in FAULTS and selected is not None:
        _legacy_mutate(fault, replies)
    print(json.dumps(replies, separators=(',', ':')))


if __name__ == '__main__':
    main()
