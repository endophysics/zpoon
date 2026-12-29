"""Offline delivery adapter for the original owned NU8 batch packet."""
from pathlib import Path
import sys


def check(root, packet, source):
    root = Path(root)
    source = root / source
    sys.path.insert(0, str(source / 'tools'))
    try:
        from nu8_parallel_batch_session import check as check_pilot
        return check_pilot(root / packet, source)
    finally:
        sys.path.pop(0)
