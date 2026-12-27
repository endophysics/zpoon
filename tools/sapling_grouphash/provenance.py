"""Read scoped Git trees and an exact text delta without a checkout or Git."""
from hashlib import sha1
from pathlib import Path
import re

from review_transport import archive_files, relative, require

HEX = re.compile(r'[0-9a-f]{40}')
FILE = {'100644', '100755'}


def object_id(kind, data):
    return sha1(f'{kind} {len(data)}\0'.encode() + data, usedforsecurity=False).hexdigest()


def commit_tree(data, revision):
    require(object_id('commit', data) == revision, 'wrong commit object: ' + revision)
    head = data.split(b'\n', 1)[0].decode('ascii')
    require(head.startswith('tree ') and HEX.fullmatch(head[5:]), 'invalid commit tree header')
    return head[5:]


class Trees:
    def __init__(self, load):
        self.load = load
        self.seen = {}

    def entries(self, tree):
        if tree is None:
            return {}
        if tree not in self.seen:
            require(HEX.fullmatch(tree), 'invalid tree reference')
            raw = self.load(tree)
            require(object_id('tree', raw) == tree, 'wrong tree object: ' + tree)
            result = {}
            pos = 0
            while pos < len(raw):
                end = raw.index(b'\0', pos)
                mode, name = raw[pos:end].decode().split(' ', 1)
                after = end + 21
                require(after <= len(raw) and len(relative(name).parts) == 1 and name not in result,
                        'invalid tree entry')
                result[name] = (mode, raw[end + 1:after].hex())
                pos = after
            self.seen[tree] = result
        return self.seen[tree]

    def leaf(self, tree, name):
        *parents, file = relative(name).parts
        for parent in parents:
            mode, tree = self.entries(tree)[parent]
            require(mode == '40000', 'source path crosses a non-tree: ' + name)
        mode, sha = self.entries(tree)[file]
        require(mode in FILE, 'source path is not a regular Git blob: ' + name)
        return mode, sha

    def bind(self, tree, name, data):
        _, sha = self.leaf(tree, name)
        require(object_id('blob', data) == sha, 'source blob mismatch: ' + name)

    def changes(self, old, new, prefix=''):
        if old == new:
            return
        before, after = self.entries(old), self.entries(new)
        for name in sorted(before.keys() | after.keys()):
            left, right = before.get(name), after.get(name)
            if left == right:
                continue
            mode, _ = left or right
            if mode == '40000':
                require(left is None or left[0] == '40000', 'scope changed directory type')
                require(right is None or right[0] == '40000', 'scope changed directory type')
                yield from self.changes(left and left[1], right and right[1], prefix + name + '/')
            else:
                require((left is None or left[0] in FILE) and (right is None or right[0] in FILE),
                        'non-regular blob in selected source delta')
                yield prefix + name, (left, right)


def verify_delta(delta, changes, base_source, source):
    # The scoped package has only regular UTF-8 text additions and edits.
    # Check the complete tree-derived roster and apply each hunk to the actual
    # base blob, not a reconstruction taken from the proposed patch itself.
    headers = list(re.finditer(rb'^diff --git a/([^\r\n ]+) b/\1\n', delta, re.M))
    names = [h[1].decode() for h in headers]
    require(headers and headers[0].start() == 0 and len(names) == len(set(names)) and
            set(names) == changes.keys(), 'source delta inventory mismatch')
    for i, (name, header) in enumerate(zip(names, headers, strict=True)):
        old, new = changes[name]
        require(new is not None, 'selected delta unexpectedly deletes a file')
        text = delta[header.end():headers[i+1].start() if i+1 < len(headers) else len(delta)]
        a, b = (base_source / name).read_bytes() if old else b'', (source / name).read_bytes()
        old_id = old[1] if old else '0'*40
        metadata = ((f'new file mode {new[0]}\n' if not old else '') +
                    f'index {old_id}..{new[1]}' + (f' {new[0]}' if old else '') + '\n' +
                    ('--- a/' + name if old else '--- /dev/null') + '\n+++ b/' + name + '\n').encode()
        require(text.startswith(metadata) and (not old or old[0] == new[0]), 'wrong source delta blob headers: ' + name)
        contents = text[len(metadata):].splitlines(keepends=True)
        lines = a.splitlines(keepends=True)
        out, cursor, at = [], 0, 0
        require(contents, 'empty text delta: ' + name)
        while at < len(contents):
            hunk = re.fullmatch(rb'@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@[^\n]*\n', contents[at])
            require(hunk, 'invalid source delta hunk: ' + name)
            left, old_len, right, new_len = (int(x or b'1') for x in hunk.groups())
            left -= int(old_len != 0)
            right -= int(new_len != 0)
            require(cursor <= left <= len(lines), 'invalid old source hunk range: ' + name)
            out.extend(lines[cursor:left])
            require(len(out) == right, 'invalid new source hunk range: ' + name)
            cursor, at, seen_old, seen_new = left, at+1, 0, 0
            while at < len(contents) and not contents[at].startswith(b'@@'):
                mark, line = contents[at][:1], contents[at][1:]
                at += 1
                require(mark in (b' ', b'+', b'-'), 'invalid source delta line: ' + name)
                if at < len(contents) and contents[at] == b'\\ No newline at end of file\n':
                    require(line.endswith(b'\n'), 'invalid source delta newline marker: ' + name)
                    line = line[:-1]
                    at += 1
                if mark != b'+':
                    require(cursor < len(lines) and lines[cursor] == line, 'wrong old source hunk: ' + name)
                    cursor += 1
                    seen_old += 1
                if mark != b'-':
                    out.append(line)
                    seen_new += 1
            require((seen_old, seen_new) == (old_len, new_len), 'source hunk row count: ' + name)
        require(b''.join(out + lines[cursor:]) == b, 'source delta does not produce archived blob: ' + name)


def verify(root, revisions):
    base, observed, public = (commit_tree((root / p).read_bytes(), revisions[rev]) for p, rev in (
        ('base-source-object.txt', 'base'), ('source-object.txt', 'observation'), ('public-source-object.txt', 'public')))
    objects = root / 'git-trees'
    trees = Trees(lambda sha: (objects / sha).read_bytes())
    source, before, earlier = (root / name for name in ('source', 'base-source', 'public-source'))
    changes = dict(trees.changes(base, observed))
    require(archive_files(before) == {n for n, (left, _) in changes.items() if left}, 'base delta content inventory')
    for folder, tree in ((source, observed), (before, base), (earlier, public)):
        for name in archive_files(folder):
            trees.bind(tree, name, (folder / name).read_bytes())
    verify_delta((root / 'source-delta.patch').read_bytes(), changes, before, source)
    return trees, public