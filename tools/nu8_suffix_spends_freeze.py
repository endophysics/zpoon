"""Freeze H603 original bytes and public historical witness provenance."""
import argparse
import hashlib
import json
from pathlib import Path


def identity(path):
    raw=path.read_bytes()
    return {'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}


def main():
    p=argparse.ArgumentParser()
    for flag in ('evidence','corpus','output'):
        p.add_argument('--'+flag,type=Path,required=True)
    a=p.parse_args();d=a.evidence
    raw=(d/'h603.raw').read_bytes(); meta=json.loads((d/'h603-mined.json').read_bytes())
    if hashlib.sha256(raw).hexdigest()!=meta['sha256']:raise ValueError('H603 original changed')
    scan=json.loads((d/'h599-note-scan.json').read_bytes())
    sap,=[n for n in scan['sapling'] if n['seed']==244 and n['position']==120 and not n['spent']]
    orchard,=[n for n in scan['orchard'] if n['seed']==208 and n['position']==21 and not n['spent']]
    for name,note in (('sapling',sap),('orchard',orchard)):
        row=json.loads((d/f'h603-{name}.json').read_bytes())['blocks'][-1]
        if (row['sha256']!=meta['sha256'] or note['nullifierWire'] not in row['nullifiersWire']
                or row['parent']['root']!=note['anchorWire']
                or not row['freshAgainstRetainedParentAndEarlierBlocks']):
            raise ValueError(f'{name} witness is not bound to the frozen original')
    calls=json.loads((d/'h603-native-shielded.json').read_bytes())
    if (len(calls['responses'])!=2 or
            any(q['scope']['rawSha256']!=meta['sha256'] for q in calls['requests']) or
            any(set(r) != {'request', 'derived', 'calls'} or r['request'] != q or
                not all(c['accepted'] for c in r['calls'])
                for q, r in zip(calls['requests'], calls['responses'], strict=True))):
        raise ValueError('native source-bound verification evidence failed')
    paths=['h599-note-scan.json','h603-factory-transcript.jsonl','h603-notes-authorization.json',
           'h603-native-shielded.json','h603-sapling.json','h603-orchard.json','h603-projection.json','h603-mined.json']
    result={'schema':'configured-nu8-historical-spends-v1',
        'scope':'original mined H603 with independently checked component evidence',
        'notice':'All deterministic fixture seeds and keys are public nonproduction material.',
        'parent':'h602','parentHeaderHash':raw[4:36][::-1].hex(),'height':603,
        'rawHex':raw.hex(),'sha256':meta['sha256'],'headerHash':meta['headerHash'],'receivedAt':meta['receivedAt'],
        'historicalCorpusIndexSha256':identity(a.corpus/'prefix.index.jsonl')['sha256'],
        'historicalSourceBlocks':{str(h):identity(a.corpus/f'blocks/{h:010}.raw') for h in (426,483,599,603)},
        'saplingNote':sap,'orchardNote':orchard,
        'nativeVerification':[{'pool':q['pool'],'calls':len(r['calls']),
                               'allAccepted':all(c['accepted'] for c in r['calls'])}
                              for q,r in zip(calls['requests'],calls['responses'],strict=True)],
        'externalEvidence':{name:identity(d/name) for name in paths},
        'generationSources':['tools/nu8_suffix_spends_build.sh','tools/nu8_suffix_spends_scan.rs',
             'tools/nu8_suffix_spends_factory.rs','tools/nu8_suffix_spends_generate.py',
             'tools/nu8_suffix_spends_verify.py','tools/nu8_suffix_spends_tree.py'],
        'generationInputs':['byte-checked configured-regtest-nu7 original corpus H0-H603',
             'checked H599 parent snapshot','mined H602 original and history/projection',
             'Equihash 200,9 miner','native shielded verifier','native note-tree provider'],
        'reproduction':[
            'From the worktree root, set DEPS to the release/deps directory from an offline-native build using rustc 1.91.0, RAND to its rand 0.10.3 rlib, OUT to an external evidence directory, and CORPUS to the frozen configured-regtest-nu7 corpus directory.',
            'sh tools/nu8_suffix_spends_build.sh "$DEPS" "$RAND" "$OUT"',
            '"$OUT/nu8-suffix-spends-scan" "$CORPUS" "$OUT/h599-note-scan.json"',
            'python3 tools/nu8_suffix_spends_generate.py --parent "$H599_JSON" --h602 "$H602_RAW" --history "$H602_HISTORY_JSON" --projection "$H602_PROJECTION_JSON" --original-h603 "$CORPUS/blocks/0000000603.raw" --miner "$MINER" --factory "$OUT/nu8-suffix-spends-factory" --corpus "$CORPUS" --output "$OUT" --workers 2',
            'python3 tools/nu8_suffix_spends_verify.py --block "$OUT/h603.raw" --provider "$SHIELDED_NATIVE" --output "$OUT/h603-native-shielded.json"',
            'python3 tools/nu8_suffix_spends_tree.py --parent "$H599_JSON" --blocks "$H600_RAW" "$H601_RAW" "$H602_RAW" "$OUT/h603.raw" --provider "$HISTORICAL_NATIVE" --output "$OUT"',
            'python3 tools/nu8_suffix_spends_freeze.py --evidence "$OUT" --corpus "$CORPUS" --output "$OUT/suffix-spends.json"'],
        'reproducibility':'The original bytes are frozen above. Regenerated Equihash nonce may differ; compare source-bound semantics and proofs rather than requiring identical mined header bytes.'}
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':main()
