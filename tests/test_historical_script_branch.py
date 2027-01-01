"""Isolated branch reader controls; these synthetic records are NOT validation evidence."""
from copy import deepcopy
import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import historical_script_branch as branch
from historical_script_history_builder import _tx
from script_sigops_route import source_request
from utxo_provenance_reference import NULL, read_original, replay_original


ZERO = '00' * 32
PROFILE = dict(profileId='controls', profileSha256='ab'*32, zebraCompatible=False,
               consensus=dict(activations=dict(sapling=None)))


def block(parent, n):
    # Header target 0x2007ffff gives 32 work; one live output per block.
    raw = (b'\x04\0\0\0' + bytes.fromhex(parent)[::-1] + bytes(64) + n.to_bytes(4, 'little') +
           bytes.fromhex('ffff0720') + bytes(33) + b'\x01' + _tx(NULL, n.to_bytes(2, 'little'), n, b'\x51'))
    return read_original(raw)


def state(trace, h):
    blocks = trace.blocks[:h+1]
    identity = dict(height=h, tip=blocks[-1].block_hash, profileSha256=PROFILE['profileSha256'])
    metadata = dict(**identity, profileId='controls', chainWork=str(32*(h+1)), era='sprout', history=None,
                    inactiveComponents=['orchard', 'ironwood'], nsmValueBalance=0, deferredValueBalance=0,
                    transparentValueBalance=sum(trace.deltas[:h+1]))
    for pool in ('sapling', 'sprout'):
        for field, value in [('Root', ZERO), ('Frontier', '00'), ('LeafCount', 0), ('ValueBalance', 0)]:
            metadata[pool+field] = value
    entries = dict(headers=[dict(hash=b.block_hash, time=int.from_bytes(b.raw[100:104], 'little'),
                                 nBits=0x2007ffff) for b in blocks],
                   utxos=[c.record() for c in trace.boundary(h)], sproutAnchors=[], sproutNullifiers=[],
                   saplingAnchors=[], saplingNullifiers=[], historyPeaks=[],
                   prefix=[dict(height=i, blockHash=b.block_hash, rawSha256=b.raw_sha256) for i, b in enumerate(blocks)])
    snapshot = [dict(schemaVersion=2, outcome='snapshot_begin', state=metadata, storedNsmValueBalance=0),
                *[dict(schemaVersion=2, outcome='snapshot_page', component=k, ordinal=0, entries=v)
                  for k, v in entries.items() if v],
                dict(schemaVersion=2, outcome='snapshot_end', counts={k:len(v) for k,v in entries.items()})]
    pools = {p:dict(active=False, root=ZERO, frontier='00', leafCount=0, valueBalance=0) for p in ('orchard','ironwood')}
    counts = {p+s:0 for p in pools for s in ('Anchors','Nullifiers')}
    modern = dict(**identity, schemaVersion=2, pools=pools, counts=counts, pages=[])
    maps = {k:[] for k in (*counts, 'sproutAnchors', 'sproutNullifiers', 'saplingAnchors', 'saplingNullifiers')}
    maps['utxos'] = [[list(c.point), c.record()] for c in trace.boundary(h)]
    maps['prefix'] = [[i, dict(p)] for i,p in enumerate(entries['prefix'])]
    return dict(snapshot=snapshot, modern=modern, maps=maps, profile=PROFILE, headerWork=[32]*(h+1),
                nsmRaw=0, saplingActive=False)


class BranchControls(unittest.TestCase):
    def test_rebound_substitutions(self):
        h = 102
        chain = [block(ZERO, 0)]
        for i in range(1, h+1):
            chain.append(block(chain[-1].block_hash, i))
        def trace(blocks):
            return replay_original([b.raw for b in blocks], genesis=chain[0].raw, maturity=100, max_money=10**12)
        original = trace(chain)
        bad, good = (block(chain[h-1].block_hash, i) for i in (315, 316))
        other = trace([*chain[:h], good])
        def frame(name, n, b):
            failed = b == bad
            height = n if name.startswith('original-') else h
            job = dict(kind=1, txIndex=2, height=height, blockHash=b.block_hash, rawSha256=b.raw_sha256,
                       parentHash=b.parent_hash, profileSha256=PROFILE['profileSha256'])
            receipt = dict(job=job, ok=not failed, code='script' if failed else 'ok')
            return dict(request=source_request(name, n, b.raw), receivedAt=7, finalize=dict(receipts=[receipt]))
        frames = [frame(f'original-{n}', n, b) for n,b in enumerate(chain[1:], 1)]
        fork = [frame('sibling-invalid', h, bad), frame('sibling-valid', h+1, good)]
        commands = deepcopy(branch.commands('fast', frames, fork))
        def row(n, b, observed, head, refused=False):
            occurrence = dict(issued=head, receivedAt=7, sourceHex=b.raw.hex()) if observed and head else None
            selected = dict(invocation=n, generation=n, height=min(n,h), tip=b.block_hash, head=head)
            progress = int(n > 0 and not refused)
            status = 'refused' if refused else ('ok' if n else 'initialized')
            code = 'finish' if refused else 'ok'
            attempts = []
            if n:
                command = commands[n-1]
                attempted, = command['blocks']
                receipts = attempted['finalize']['receipts']
                job = receipts[0]['job']
                identity = dict(invocation=n, owner=[n-1], operation=command['op'])
                mode = dict(hash='native', script='native', action='native', localSapling=False,
                            localSprout=False, joinSplitSignatures=None)
                normalized = [dict(r, scriptExecution=dict(job=r['job'], version=1, branch=0, inputs=[]))
                              for r in receipts]
                attempts = [dict(**identity, kind='attempt', mode=mode, generation=n-1, height=min(n,h),
                                 parent=job['parentHash'], profile=PROFILE['profileId'],
                                 profileSha256=PROFILE['profileSha256'], receivedAt=7,
                                 sourceHex=attempted['request']['sourceHex'], supplied=receipts,
                                 status='refused' if refused else 'checked', reason=code,
                                 localAuthorization=None if refused else dict(sapling=None, action=None),
                                 normalized=None if refused else normalized),
                            dict(**identity, kind='decision', status=status, progress=progress, committed=bool(progress),
                                 reason=code, selected=selected, pending=None, captured=None)]
            return dict(status=status, generation=n, head=head, tip=b.block_hash, height=min(n,h),
                        progress=progress, code=code, pending=None, captured=None, jobs=None, issued=[],
                        state=observed, occurrence=occurrence, stage=None, attempts=attempts,
                        diagnostics=dict(retained=len(attempts), dropped=0,
                                         retainedBytes=len(attempts), spoolBytes=len(attempts)),
                        publication=selected if progress else None)
        rows = [row(i, b, state(original,i) if i in (0,h-1,h) else None, i or None) for i,b in enumerate(chain)]
        rows += [row(h+1, good, state(other,h), h+1), row(h+2, good, state(other,h), h+1, True),
                 row(h+3, chain[-1], state(original,h), h+3)]
        def verify(requests, replies):
            branch.check(requests, replies, 'fast', frames, original, PROFILE, 7, fork, other)
        verify(commands, rows)
        refused = branch.controls(commands, rows, verify)
        self.assertTrue({'failed-switch-dropped-utxo', 'failed-switch-state-null', 'restored-empty-utxos',
                         'wrong-original-prefix-tip', 'restored-height-wrong', 'restored-state-null',
                         'restored-pending-set', 'wrong-source', 'same-count-wrong-value', 'wrong-undo',
                         'failed-switch-accounting', 'restored-frontier'} <= refused.keys())
        failure = rows[-2]
        changed = deepcopy(failure)
        changed['attempts'].pop(0)
        changed['diagnostics'].update(retained=1, retainedBytes=1, spoolBytes=1)
        with self.subTest(case='missing-refused-attempt'), self.assertRaisesRegex(ValueError, r'\.diagnostics\.retained'):
            verify(commands, branch.RowOverlay(rows, -2, changed))
        changed = deepcopy(failure)
        changed['attempts'][0]['sourceHex'] = fork[1]['request']['sourceHex']
        with self.subTest(case='refusal-borrows-incumbent-source'), self.assertRaisesRegex(ValueError, r'\.sourceHex'):
            verify(commands, branch.RowOverlay(rows, -2, changed))
        changed = deepcopy(rows[1])
        changed['publication']['head'] = 0
        with self.subTest(case='foreign-publication-head'), self.assertRaisesRegex(ValueError, r'\.publication\.head'):
            verify(commands, branch.RowOverlay(rows, 1, changed))
        rows[-1]['state']['maps']['prefix'][0][0] = 1
        with self.assertRaisesRegex(ValueError, 'duplicate key'):
            verify(commands, rows)
