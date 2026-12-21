"""Mine H603 with genuine public-test-key Sapling and Orchard historical spends.

The native factory reconstructs the original H599 note witnesses and generates
real proofs. Results are mined candidates until accepted by the main endpoint.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import nu8_shielded_fixtures as shielded
import nu8_suffix as suffix
import typed_coin_cases as coin
import v7_legacy_reference as legacy
import v7_reference as wire
import v7_transparent_cases as transparent
import zip244_reference as zip244


def validate_corpus(corpus, template):
    """Bind the recovered notes and header template to the frozen corpus index."""
    index = (corpus / 'prefix.index.jsonl').read_bytes()
    if hashlib.sha256(index).hexdigest() != 'f4acad296ec1812158b6421c61854ced08553f3568d0b8ccef3e7d9ecc8cac2b':
        raise ValueError('historical corpus index changed')
    records = [json.loads(line) for line in index.splitlines()]
    if len(records) < 604:
        raise ValueError('historical corpus index is incomplete')
    for height, record in enumerate(records[:604]):
        name = f'blocks/{height:010}.raw'
        if record['height'] != height or record['path'] != name:
            raise ValueError('historical corpus index order changed')
        original = (corpus / name).read_bytes()
        if hashlib.sha256(original).hexdigest() != record['rawSha256']:
            raise ValueError(f'historical original H{height} changed')
        if height == 603 and original != template:
            raise ValueError('H603 header template is not from the selected corpus')


class HistoricalFactory:
    def __init__(self, executable, corpus, transcript):
        self.process = subprocess.Popen([str(executable), str(corpus)], stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, text=True, bufsize=1)
        self.transcript = transcript
    def fixture(self, name, messages):
        request = {'fixture':name, 'messages':messages}
        self.process.stdin.write(json.dumps(request, separators=(',',':')) + '\n')
        self.process.stdin.flush()
        line = self.process.stdout.readline()
        if not line:
            raise RuntimeError('historical proof factory closed stdout')
        response = json.loads(line)
        self.transcript.write(json.dumps({'request':request,'response':response}, separators=(',',':')) + '\n')
        self.transcript.flush()
        if 'error' in response:
            raise ValueError(response)
        return response
    def close(self):
        self.process.stdin.close()
        result = self.process.wait()
        self.process.stdout.close()
        if result:
            raise RuntimeError(f'historical proof factory exited {result}')


def main():
    p = argparse.ArgumentParser()
    for flag in ('parent', 'h602', 'history', 'projection', 'original-h603', 'miner', 'factory', 'corpus', 'output'):
        p.add_argument('--' + flag, type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    a = p.parse_args()
    old = json.loads(a.parent.read_bytes())['state']['snapshot'][0]['state']
    validate_corpus(a.corpus, a.original_h603.read_bytes())
    raw602 = a.h602.read_bytes()
    parent_hash = hashlib.sha256(hashlib.sha256(raw602[:1487]).digest()).digest()
    history = json.loads(a.history.read_bytes())
    if history['blockHash'] != parent_hash[::-1].hex():
        raise ValueError('H602 history belongs to a different block')
    previous = json.loads(a.projection.read_bytes())
    economy = suffix.configured_economics(603, 1_250_000_000, previous['economics']['reserve'], [11], [])
    cb = suffix.old_coinbase(6, legacy.EPOCH, 603,
                            [transparent.legacy(economy['subsidy'] + economy['minerFees'], b'\x51')])
    def build(parts):
        return (bytes.fromhex('050000800a27a726') + legacy.EPOCH.to_bytes(4, 'little')
                + bytes(4) + (603).to_bytes(4, 'little') + b'\x00\x01'
                + transparent.legacy(50000 + 723380 - 11, b'\x51')
                + parts['sapling'] + parts['orchard'])
    def digest(raw):
        parsed = zip244.parse(raw)
        site = {'target':'shielded','inputIndex':None,'hashType':None,'previousOutputs':[]}
        return bytes.fromhex(zip244.signature_tree(parsed, site)['digest'])
    shielded.FIXTURE_POOLS['sapling-historical'] = 'sapling'
    shielded.FIXTURE_POOLS['orchard-historical'] = 'orchard'
    a.output.mkdir(parents=True, exist_ok=True)
    with (a.output/'h603-factory-transcript.jsonl').open('w') as transcript:
        factory = HistoricalFactory(a.factory, a.corpus, transcript)
        try:
            tx, fixtures = shielded.sign_legacy(factory,
                {'sapling':'sapling-historical','orchard':'orchard-historical'}, build, digest)
        finally:
            factory.close()
    (a.output/'h603-notes-authorization.json').write_text(json.dumps({
        'scope':'source-bound-proof-factory-not-acceptance', 'shieldedDigest':digest(tx).hex(),
        'fixtures':fixtures}, indent=2)+'\n')
    entries = [coin._entry(dict(c, creator=None)) for c in previous['transparent']['inventory']]
    projection = suffix.transparent_projection(entries, [cb,tx], legacy.EPOCH, 603)
    hdr = bytearray(a.original_h603.read_bytes()[:140]); hdr[4:36] = parent_hash
    if int.from_bytes(hdr[100:104],'little') != int.from_bytes(raw602[100:104],'little')+75:
        raise ValueError('foreign original timestamp context')
    cut = {'profile':old['profileSha256'], 'revision':wire.SOURCE, 'activation':'600',
           'maxSubsidy':'1250000000', 'parentId':parent_hash.hex(), 'parent':'602', 'height':'603'}
    header = bytes(hdr) + b'\xfd\x40\x05' + bytes(1344)
    candidate, observation = suffix.block_candidate(header, [cb,tx], history['history']['root'], legacy.EPOCH, cut)
    (a.output/'h603-candidate.raw').write_bytes(candidate)
    (a.output/'h603-projection.json').write_text(json.dumps({
        'scope':'source-derived-mined-candidate-not-acceptance','economics':economy,
        'transparent':projection,'saplingBalance':50000,'orchardBalance':723380,
        'parentHistoryRoot':history['history']['root'],
        'roots':{k:observation[k] for k in ('transactionRoot','authorizationRoot','combinedCommitment')},
    },indent=2)+'\n')
    result=subprocess.run([str(a.miner),candidate[:140].hex(),str(a.workers)],check=True,
                          stdout=subprocess.PIPE,text=True)
    mined_header=bytes.fromhex(result.stdout.strip())
    if mined_header[:108]!=candidate[:108] or len(mined_header)!=1487:
        raise ValueError('miner returned a foreign header')
    raw=mined_header+candidate[1487:]
    (a.output/'h603.raw').write_bytes(raw)
    (a.output/'h603-mined.json').write_text(json.dumps({
        'scope':'mined-candidate-not-acceptance','sha256':hashlib.sha256(raw).hexdigest(),
        'headerHash':hashlib.sha256(hashlib.sha256(mined_header).digest()).digest()[::-1].hex(),
        'receivedAt':int.from_bytes(mined_header[100:104],'little')},indent=2)+'\n')


if __name__ == '__main__':
    main()
