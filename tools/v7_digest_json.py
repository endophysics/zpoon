"""Type-preserving JSON operations for digest qualification evidence."""
import json
import math
from pathlib import Path

from review_transport import unique


def encoded(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), allow_nan=False).encode() + b'\n'


def loads(data):
    def number(value):
        result = float(value)
        if not math.isfinite(result):
            raise ValueError('non-finite JSON number: ' + value)
        return result

    return json.loads(data, object_pairs_hook=unique, parse_float=number, parse_constant=number)


def load(path):
    return loads(Path(path).read_bytes())


def equal(a, b):
    return encoded(a) == encoded(b)
