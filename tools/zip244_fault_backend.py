#!/usr/bin/env python3
"""One adversarial primitive provider for the ZIP 244 qualification gate."""
from copy import deepcopy
import hashlib
import json
import os
import sys


FAULTS = {
    'job': 'request-mismatch', 'occurrence': 'request-mismatch',
    'request': 'request-mismatch', 'index': 'request-mismatch',
    'stage': 'request-mismatch', 'personalization': 'request-mismatch',
    'input': 'request-mismatch', 'reordered': 'request-mismatch',
    'missing': 'wrong-cardinality', 'duplicate': 'request-mismatch',
    'surplus': 'wrong-cardinality', 'wrong-width': 'digest-width',
    'exact-echo-wrong-digest': 'independent-comparison',
}


def flip(wire: str) -> str:
    data = bytes.fromhex(wire)
    return bytes((data[0] ^ 1,)).hex() + wire[2:]


def main() -> None:
    fault = os.environ['ZPOON_ZIP244_TRANSPORT_FAULT']
    if fault not in FAULTS:
        raise ValueError(f'not a ZIP 244 transport experiment: {fault}')
    requests = json.load(sys.stdin)
    replies = [{**request, 'digest': hashlib.blake2b(bytes.fromhex(request['input']),
                  digest_size=32, person=bytes.fromhex(request['personalization'])).hexdigest()}
               for request in requests]
    # The header is a leaf in exactly the first round of the selected signing
    # witness. Stay truthful after that round if an exact-echo lie propagates.
    if any(request['stage'] == 'v5Header' for request in requests):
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
    print(json.dumps(replies, separators=(',', ':')))


if __name__ == '__main__':
    main()
