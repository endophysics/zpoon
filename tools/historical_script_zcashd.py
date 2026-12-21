"""Isolated pinned zcashd 2.0.7 SignatureHash/VerifyScript observer.

Usage: python tools/historical_script_zcashd.py build EVIDENCE
       python tools/historical_script_zcashd.py compare EVIDENCE [CASE-ID ...]
Build emits plain and separately instrumented executables and provenance. Compare
imports historical_script_reference.cases and retains exact JSONL requests/results.
The instrumented writer duplicates the bytes sent to the actual hash writer; it
is not an independent serializer. Plain results are the authoritative control.
"""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCES = Path(os.environ.get('ZPOON_ZCASHD_SOURCES', ROOT/'artifacts/sources')).resolve()
PIN = '0512e9eb00f97172346e0fac854625d59771e4f7'
SRC = SOURCES / ('zcash-' + PIN) / 'src'
DEPS = Path(os.environ.get('ZPOON_ZCASHD_DEPS', ROOT/'artifacts/sigops/follow-legacy')).resolve()
OPENSSL = Path(os.environ.get('OPENSSL_DIR', '/opt/homebrew/opt/openssl@3'))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f'instrumentation anchor count {text.count(old)}: {old}')
    return text.replace(old, new, 1)

HEADER = r'''
#include "streams.h"
extern std::vector<unsigned char> observer_preimage;
template<class Writer> class ObserverWriter {
    Writer& writer;
    CDataStream bytes;
public:
    explicit ObserverWriter(Writer& w) : writer(w), bytes(SER_GETHASH, 0) {}
    template<class T> ObserverWriter& operator<<(const T& v) { writer << v; bytes << v; return *this; }
    uint256 GetHash() { observer_preimage.assign(bytes.begin(),bytes.end()); return writer.GetHash(); }
};
'''

def build(directory):
    directory.mkdir(parents=True, exist_ok=True)
    original = SRC / 'script/interpreter.cpp'
    text = original.read_text()
    text = replace_once(text, 'using namespace std;', HEADER + '\nusing namespace std;')
    text = replace_once(text, '        CBLAKE2bWriter ss(SER_GETHASH, 0, personalization);',
                        '        CBLAKE2bWriter writer(SER_GETHASH, 0, personalization);\n        ObserverWriter<CBLAKE2bWriter> ss(writer);')
    text = replace_once(text, '    CHashWriter ss(SER_GETHASH, 0);\n    ss << txTmp << nHashType;',
                        '    CHashWriter writer(SER_GETHASH, 0);\n    ObserverWriter<CHashWriter> ss(writer);\n    ss << txTmp << nHashType;')
    instrumented = directory / 'interpreter-instrumented.cpp'
    instrumented.write_text(text)
    includes = [SRC, SRC/'script', DEPS/'boost_1_70_0', DEPS/'libsodium-1.0.15/src/libsodium/include', DEPS/'librustzcash-06da3b9ac8f278e5d4ae13088cf0a4c03d2c13f5/librustzcash/include', SRC/'secp256k1/include', SRC/'univalue/include', ROOT/'crates/historical-native/eras', OPENSSL/'include']
    files = ['script/script.cpp','primitives/transaction.cpp','consensus/upgrades.cpp','consensus/params.cpp','chainparamsbase.cpp','utiltime.cpp','uint256.cpp','utilstrencodings.cpp','support/cleanse.cpp','pubkey.cpp','crypto/sha256.cpp','crypto/sha1.cpp','crypto/ripemd160.cpp','univalue/lib/univalue.cpp','univalue/lib/univalue_read.cpp','univalue/lib/univalue_write.cpp']
    objects = [DEPS/name for name in ['util.o','secp.o','blake2b-ref.o','blake2b-compress-ref.o','generichash_blake2b.o','utils.o','core.o']]
    cpp = ROOT/'tests/historical_script_zcashd.cpp'
    commands=[]
    for variant, interpreter in [('plain',original),('instrumented',instrumented)]:
        cmd=['c++','-std=c++14','-w','-O1','-ffunction-sections','-fdata-sections','-Wl,-dead_strip']
        cmd += [arg for path in includes for arg in ('-I',str(path))]
        cmd += ['-DHAVE_DECL_STRNLEN=1'] + (['-DOBSERVER_INSTRUMENTED'] if variant == 'instrumented' else [])
        cmd += [str(cpp),str(interpreter)] + [str(SRC/f) for f in files] + [str(p) for p in objects]
        cmd += ['-L'+str(DEPS/'boost_1_70_0/stage/lib'),'-lboost_filesystem','-lboost_system','-lboost_thread','-lboost_chrono','-lboost_atomic','-lboost_date_time','-L'+str(OPENSSL/'lib'),'-lcrypto','-o',str(directory/variant)]
        commands.append(cmd)
        result=subprocess.run(cmd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (directory/(variant+'-build.log')).write_text(result.stdout)
        (directory/'build-commands.json').write_text(json.dumps(commands,indent=2)+'\n')
        if result.returncode: raise RuntimeError(f'{variant} build failed; see {variant}-build.log')
    paths=[cpp,original,instrumented,*[SRC/f for f in files],*objects]
    identity={'pin':PIN,'archive':sha(SOURCES/('zcash-'+PIN+'.tar.gz')),'files':{str(p):sha(p) for p in paths},'binaries':{v:sha(directory/v) for v in ('plain','instrumented')},'compiler':subprocess.check_output(['c++','--version'],text=True)}
    (directory/'identity.json').write_text(json.dumps(identity,indent=2)+'\n')

def compare(directory, selected):
    from historical_script_reference import cases
    rows=cases()
    if selected:
        rows=[r for r in rows if r['id'] in selected]
        missing=set(selected)-{r['id'] for r in rows}
        if missing: raise ValueError(f'unknown cases: {sorted(missing)}')
    requests=''.join(json.dumps(r,separators=(',',':'))+'\n' for r in rows)
    (directory/'requests.jsonl').write_text(requests)
    replies={}
    for variant in ('plain','instrumented'):
        p=subprocess.run([str((directory/variant).resolve())],input=requests,text=True,capture_output=True)
        (directory/(variant+'-results.jsonl')).write_text(p.stdout)
        (directory/(variant+'-run.stderr')).write_text(p.stderr)
        if p.returncode: raise RuntimeError(f'{variant} exited {p.returncode}')
        replies[variant]=[json.loads(s) for s in p.stdout.splitlines()]
        if len(replies[variant])!=len(rows): raise RuntimeError(f'{variant} response count mismatch')
    report = observations(rows, replies)
    (directory/'comparison.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
    return not report['failures']


def observations(rows, replies):
    from historical_script_reference import raw_digest
    from script_vm_reference import valid_der
    failures=[]
    for row, plain, inst in zip(rows,replies['plain'],replies['instrumented'], strict=True):
        errors=[]
        if 'observerError' in plain or 'observerError' in inst: errors.append('observer error')
        def stripped(v):
            if isinstance(v,dict): return {k:stripped(x) for k,x in v.items() if k!='preimage'}
            if isinstance(v,list): return [stripped(x) for x in v]
            return v
        if stripped(inst)!=plain: errors.append('plain/instrumented disagreement')
        if row['family'] in ('execution', 'mode'):
            if plain.get('valid') != row['valid']: errors.append('verdict')
            expected=row['inputs']; actual=plain.get('inputs',[])
            if [x['inputIndex'] for x in actual]!=[x['inputIndex'] for x in expected]: errors.append('input prefix')
            for want, got, captured in zip(expected,actual,inst.get('inputs',[])):
                if got['valid'] != (want['status']=='ok'):
                    errors.append(f"input {want['inputIndex']} verdict")
                attempts=[e for e in want['events'] if e['kind']=='attempt'
                          and (not e['operand'] or valid_der(bytes.fromhex(e['operand'])))]
                actual_attempts=[(c['signature'],c['pubkey'],c['scriptCode']) for c in got['calls']]
                expected_attempts=[(e['operand'],e['key'],e['program']) for e in attempts]
                if actual_attempts!=expected_attempts:
                    errors.append(f"input {want['inputIndex']} checker calls")
                ev=[e for e in want['events'] if e['kind']=='verify']
                calls=[c for c in got['calls'] if 'digest' in c]
                observed=[(c['signature'],c['pubkey'],c['scriptCode'],c['digest'],c['verify']) for c in calls]
                target=[(e['operand'],e['key'],e['program'],e['digest'],e['result']) for e in ev]
                if observed!=target: errors.append(f"input {want['inputIndex']} ECDSA trials")
                instrumented_calls=[c for c in captured['calls'] if 'digest' in c]
                for event, call in zip(ev,instrumented_calls):
                    index=want['inputIndex']
                    preimage, _, error=raw_digest(row['format'],bytes.fromhex(row['raw']),index,
                                                  bytes.fromhex(event['program']),
                                                  row['previousOutputs'][index]['value'],
                                                  event['tag'],row['branch'])
                    if error or call.get('preimage')!=preimage:
                        errors.append(f"input {index} trial preimage")
        else:
            if row.get('error'):
                translations={'invalid-index':'input index is out of range','missing-single':'no matching output for SIGHASH_SINGLE','sentinel-acp-domain':'sentinel-acp-domain'}
                if plain.get('error')!=translations[row['error']]: errors.append('error')
            else:
                if plain.get('digest')!=row['digest']: errors.append('digest')
                if inst.get('preimage')!=row['preimage']: errors.append('preimage')
        if errors: failures.append({'id':row['id'],'errors':errors})
    report={'cases':len(rows),'failures':failures,'scope':'plain entrypoint verdict, digest, checker calls and actual ECDSA trials; instrumented preimages; VM hash events and encoding-rejected attempts not observed'}
    return report

if __name__=='__main__':
    if len(sys.argv)<3 or sys.argv[1] not in ('build','compare'):
        raise SystemExit(__doc__)
    destination=Path(sys.argv[2]).resolve()
    if sys.argv[1]=='build': build(destination)
    else: raise SystemExit(0 if compare(destination,sys.argv[3:]) else 1)
