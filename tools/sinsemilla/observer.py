#!/usr/bin/env python3
"""Qualification-only child launcher: never provide native Orchard compression."""

import os
import sys


if __name__ == '__main__':
    with open('sinsemilla.children', 'a', encoding='utf8') as log:
        log.write(' '.join(sys.argv[1:]) + '\n')
    if sys.argv[1:] not in (['--script-primitive-lines'], ['--sapling-tree-lines']):
        sys.exit('unexpected native provider on local compression route')
    binary = os.environ['ZPOON_SINSEMILLA_REFERENCE']
    os.execl(binary, binary, sys.argv[1])
