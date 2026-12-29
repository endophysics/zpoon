"""Exercise the explicit comparison route on the first original V4 Output."""

from copy import deepcopy
from hashlib import blake2b, sha256
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import delivery_combined as history


def favorable_binding(frame, header):
    """The provider verdict is adversarial. Change the actual V4 signature, not just its echo."""
    challenged = deepcopy(frame)
    request = challenged['request']
    rows = challenged['finalize']['receipts']
    header_row, _, auth, _, _, _, reset = rows
    payload = auth['saplingV4Authorization']
    raw = bytearray.fromhex(request['sourceHex'])
    digest = lambda b: sha256(sha256(b).digest()).digest()
    history.equal([raw[1487], raw[36:68].hex(), raw[-64:].hex(), auth['ok'], payload['queued'], payload['validated']],
                  [1, digest(raw[1488:]).hex(), payload['bindingSignature'], True, True, True], 'original signed H8')
    raw[-32] ^= 1
    payload['bindingSignature'] = raw[-64:].hex()
    raw[36:68] = digest(raw[1488:])
    header_row['merkleRoot'] = raw[36:68][::-1].hex()
    # The supplied Equihash solution was mined on this exact TxID root.
    history.equal([sha256(header).hexdigest(), header[:108].hex()],
                  ['bc334ffa918960fe81e8060a01a25c9c748ef8fe19ddfb5dc2ce36eef6f0defa', raw[:108].hex()], 're-mined H8')
    original = digest(raw[:1487])
    raw[:1487] = header
    block = digest(header)
    request.update(id='favorable-bad-binding', job=10, sourceHex=raw.hex())
    source = sha256(raw).hexdigest()
    for row in rows:
        row['job'].update(rawSha256=source, blockHash=block[::-1].hex())
    # Activation reset: one leaf, with exactly 147 bytes of node data.
    state = reset['history']
    peak, = state['peaks']
    entry = bytearray.fromhex(peak['entry'])
    person = b'ZcashHistory' + state['branchId'].to_bytes(4, 'little')
    def root():
        return blake2b(entry[1:148], person=person, digest_size=32).digest()[::-1].hex()
    history.equal([entry[1:33].hex(), root()], [original.hex(), state['root']], 'original H8 history')
    entry[1:33] = block
    state['root'], peak['entry'] = root(), entry.hex()
    return challenged


def controls(packet, output, mined):
    runtime = history.load(packet / 'runtime.json')
    launch = history.load(packet / 'local/launch.json')
    actor, sha, blake, *_, init, tree, native = launch['argv']
    before = [actor, sha, blake]
    after = [init, tree, native]
    for conflict in (['--local-sapling'], ['--local-redjubjub'], ['--local-groth16'],
                     ['--concrete-sha-history', '--concrete-blake-history']):
        proc = subprocess.run(before + ['--local-sapling'] + conflict + after, cwd=launch['cwd'],
                              stdin=subprocess.DEVNULL, capture_output=True, timeout=30)
        history.equal([proc.returncode, proc.stdout == b'', proc.stderr.startswith(b'usage:')],
                      [2, True, True], 'did not reject contradictory options: ' + str(conflict))
    frames = history.inputs(packet)[:8]
    v4 = frames[-1]
    changed = deepcopy(v4)
    receipt, = (r for r in changed['finalize']['receipts'] if r['job']['kind'] == 6)
    receipt['saplingV4Authorization']['bindingKey'] = '00' * 32
    retry = deepcopy(v4)
    changed['request'].update(id='wrong-v4-key', job=9)
    adversary = favorable_binding(v4, mined.read_bytes())
    retry['request'].update(job=11)
    history.run(output, before + ['--local-groth16'] + after,
                [*frames[:-1], history.without_batch(v4), changed, adversary, retry], Path(launch['cwd']),
                history.dependencies(packet, runtime))
    *prefix, missing, displaced, disputed, healthy = history.records(output / 'stdout.jsonl')
    history.equal([row['installed']['height'] for row in prefix], list(range(8)), 'checked V4 prefix')
    for failure in missing, displaced, disputed:
        history.equal([failure['status'], failure['installed']], ['refused', prefix[-1]['installed']],
                      'comparison refused without moving parent')
    history.equal([disputed['kind'], disputed['code'], disputed['detail']],
                  ['disagreement', 'binding', dict(txIndex=0, spend=None)], 'favorable verdict cannot replace Binding')
    history.equal(displaced['code'], 'sapling-batch-discrepancy', 'mismatched comparison')
    expected, = history.expected_authorization(v4, 8, history.load(Path(init)), (packet / 'profile.json').read_bytes())
    history.equal([healthy['status'], healthy['installed']['height'], healthy['redJubjub']],
                  ['ok', 8, [expected | {'nativeComparison': 'matched-combined-sapling-batch'}]],
                  'healthy V4 comparison after refusal')
    print('H8 comparison:', missing['code'], displaced['code'], disputed['code'], healthy['installed']['tip'])


if __name__ == '__main__':
    controls(*(Path(p).resolve() for p in sys.argv[1:]))
