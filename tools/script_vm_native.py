"""Genuine V5/V6 Script fixtures and separately instrumented native observations.

The independent ZIP 244/229 constructors select fixture digests; C++ traces are
read only from the separately built interpreter, never reconstructed from them.
The original corpus API verifies the selected block transaction's actual span.
"""
from __future__ import annotations

from copy import deepcopy
import hashlib
import hmac
import json
from pathlib import Path
import subprocess
import tempfile
from typing import Any

import zip244_reference
import zip229_reference
import v6_reference
import v4_signature_digest_cases as zip243
from historical_v5_bytes import _strict_equal

Json = dict[str, Any]
TAGS = (1, 2, 3, 0x81, 0x82, 0x83)
BRANCHES = (('overwinter', 0x5ba81b19), ('sapling', 0x76b809bb), ('blossom', 0x2bb40e60),
            ('heartwood', 0xf5b9230b), ('canopy', 0xe9ff75a6), ('nu5', 0xc2d6d0b4),
            ('nu6', 0xc8e71055), ('nu6_1', 0x4dec4df0), ('nu6_2', 0x5437f330),
            ('nu6_3', 0x37a5165b), ('nu7', 0x77190ad9))
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def _point(a: tuple[int, int] | None, b: tuple[int, int] | None) -> tuple[int, int] | None:
    if a is None: return b
    if b is None: return a
    x, y = a; u, v = b
    if x == u and (y + v) % P == 0: return None
    slope = ((3*x*x * pow(2*y, -1, P)) if a == b else ((v-y)*pow((u-x) % P,-1,P))) % P
    z = (slope*slope-x-u) % P
    return z, (slope*(x-z)-y) % P


def _multiply(k: int) -> tuple[int, int]:
    point, result = G, None
    while k:
        if k & 1: result = _point(result, point)
        point = _point(point, point)
        k >>= 1
    assert result is not None
    return result


def _key(k: int) -> bytes:
    x, y = _multiply(k)
    return bytes([2 + (y & 1)]) + x.to_bytes(32, 'big')


def _integer(x: int) -> bytes:
    b = x.to_bytes((x.bit_length()+7)//8 or 1, 'big')
    if b[0] & 0x80: b = b'\0'+b
    return b'\x02'+bytes([len(b)])+b


def _sign(digest: bytes, secret: int = 1) -> bytes:
    """RFC 6979 deterministic low-S ECDSA; used only to manufacture test inputs."""
    key = secret.to_bytes(32,'big'); h = (int.from_bytes(digest,'big') % N).to_bytes(32,'big')
    k = b'\0'*32; v = b'\1'*32
    k = hmac.new(k,v+b'\0'+key+h,hashlib.sha256).digest(); v = hmac.new(k,v,hashlib.sha256).digest()
    k = hmac.new(k,v+b'\1'+key+h,hashlib.sha256).digest(); v = hmac.new(k,v,hashlib.sha256).digest()
    while True:
        v = hmac.new(k,v,hashlib.sha256).digest(); nonce = int.from_bytes(v,'big')
        if 1 <= nonce < N:
            r = _multiply(nonce)[0] % N
            s = (pow(nonce,-1,N)*(int.from_bytes(digest,'big')+r*secret)) % N
            if r and s:
                body = _integer(r)+_integer(min(s,N-s))
                return b'\x30'+bytes([len(body)])+body
        k = hmac.new(k,v+b'\0',hashlib.sha256).digest(); v = hmac.new(k,v,hashlib.sha256).digest()


def _compact(n: int) -> bytes:
    return zip244_reference._compact(n)


def _push(b: bytes) -> bytes:
    if len(b) < 76: return bytes([len(b)])+b
    if len(b) <= 255: return b'\x4c'+bytes([len(b)])+b
    raise ValueError('fixture push too large')


def _transaction(version: int, unlock: bytes, outputs: int = 1, *, second_input: bool = False,
                 lock_time: int = 0, sequence: int = 0xfffffffe) -> bytes:
    group, branch = (0x26a7270a,0xc2d6d0b4) if version == 5 else (0xd884b698,0x37a5165b)
    header = (0x80000000+version).to_bytes(4,'little')+group.to_bytes(4,'little')+branch.to_bytes(4,'little')+lock_time.to_bytes(4,'little')+b'\0'*4
    txin = b'\x21'*32 + (7).to_bytes(4,'little') + _compact(len(unlock))+unlock + sequence.to_bytes(4,'little')
    txout = (9000).to_bytes(8,'little')+b'\x01\x51'
    other = b'\x22'*32 + (8).to_bytes(4,'little') + b'\0' + b'\xfd\xff\xff\xff'
    return header+bytes([2 if second_input else 1])+txin+(other if second_input else b'')+_compact(outputs)+txout*outputs+b'\0'*(3 if version == 5 else 4)


def _digest(raw: bytes, version: int, tag: int, previous: list[Json], index: int = 0) -> str:
    ref = zip244_reference if version == 5 else zip229_reference
    tx = ref.parse(raw)
    return ref.signature_tree(tx, {'target':'transparent','inputIndex':index,'hashType':tag,'previousOutputs':previous})['digest']


def _hash160(b: bytes) -> bytes:
    return hashlib.new('ripemd160', hashlib.sha256(b).digest()).digest()


def _request(name: str, raw: bytes, version: int, previous: list[Json]) -> Json:
    return {'id':name,'sourceHex':raw.hex(),'start':0,'limit':len(raw),'occurrence':0,'inputIndex':0,
            'upgrade':'nu5' if version == 5 else 'nu6_3','previousOutputs':deepcopy(previous)}


def _site(kind: str, phase: str, program: bytes, pc: int, ordinal: int, opcode: int, **extra: Any) -> Json:
    return {'kind':kind,'phase':phase,'program':program.hex(),'pc':pc,'opcode':opcode,'ordinal':ordinal,**extra}


def _sig_events(phase: str, program: bytes, pc: int, ordinal: int, sig: bytes, key: bytes,
                digest: str | None, result: bool, key_index: int = 0, opcode: int = 0xac) -> list[Json]:
    fields = {'signatureIndex':0,'keyIndex':key_index,'operand':sig.hex(),'key':key.hex()}
    attempt = _site('attempt',phase,program,pc,ordinal,opcode,**fields)
    verify = _site('verify',phase,program,pc,ordinal,opcode,**fields,der=sig[:-1].hex(),tag=sig[-1],digest=digest,result=result)
    return [attempt, verify]


def fixture_requests() -> list[Json]:
    """Return deterministic source-complete cases and hand-specified expected native traces.

    ``digest: None`` marks the intentional random-callback discrepancy and is
    the only wildcard; the observed 32 bytes are retained, never predicted.
    """
    cases = []
    good, bad = _key(1), _key(2)
    for version in (5,6):
        for tag in TAGS:
            lock = _push(good)+b'\xac'
            prev = [{'value':10000,'scriptPubKey':lock.hex()}]
            unsigned = _transaction(version,b'')
            digest = _digest(unsigned,version,tag,prev)
            sig = _sign(bytes.fromhex(digest))+bytes([tag])
            unlock = _push(sig)+b'\x51\x75'  # last byte is not the hash type
            raw = _transaction(version,unlock)
            req = _request(f'v{version}-tag-{tag:02x}',raw,version,prev)
            cases.append({'request':req,'valid':True,'events':_sig_events('lock',lock,34,1,sig,good,digest,True),'family':'permitted-tag'})
        # Same message, the other valid S representative. Low-S is not a
        # consensus requirement on this route, and the dummy need not be zero.
        digest = _digest(_transaction(version, b''), version, 1, prev)
        low = _sign(bytes.fromhex(digest))
        r_end = 4 + low[3]
        high_body = low[2:r_end] + _integer(N - int.from_bytes(low[r_end+2:], 'big'))
        high = b'\x30' + bytes([len(high_body)]) + high_body + b'\x01'
        cases.append({'request':_request(f'v{version}-high-s',_transaction(version,_push(high)),version,prev),
                      'valid':True,'events':_sig_events('lock',lock,34,1,high,good,digest,True),
                      'family':'high-s'})
        # A correctly encoded signature from another key must be consumed as a
        # failed verification rather than accepted from its tag or copied digest.
        lock = _push(good)+b'\xac'
        prev = [{'value':10000,'scriptPubKey':lock.hex()}]
        unsigned = _transaction(version,b'')
        digest = _digest(unsigned,version,1,prev)
        foreign_sig = _sign(bytes.fromhex(digest),2)+b'\x01'
        raw = _transaction(version,_push(foreign_sig))
        cases.append({'request':_request(f'v{version}-foreign-signature',raw,version,prev),'valid':False,
                      'events':_sig_events('lock',lock,34,1,foreign_sig,good,digest,False),
                      'family':'signature-substitution'})
        # P2SH: one failed key trial followed by success, then another successful CHECKSIG.
        redeem = _push(good)+_push(bad)+b'\x52\xae\x69'+_push(good)+b'\xac'
        lock = b'\xa9\x14'+_hash160(redeem)+b'\x87'
        prev = [{'value':10000,'scriptPubKey':lock.hex()}]
        unsigned = _transaction(version,b'')
        digest = _digest(unsigned,version,1,prev)
        sig = _sign(bytes.fromhex(digest))+b'\x01'
        unlock = _push(sig)+b'\x52'+_push(sig)+b'\x51'+_push(redeem)
        raw = _transaction(version,unlock)
        event = _site('hash','lock',lock,0,0,0xa9,algorithm='hash160',input=redeem.hex(),output=_hash160(redeem).hex())
        events = [event]+_sig_events('redeem',redeem,69,3,sig,bad,digest,False,0,0xae)+_sig_events('redeem',redeem,69,3,sig,good,digest,True,1,0xae)+_sig_events('redeem',redeem,105,6,sig,good,digest,True)
        cases.append({'request':_request(f'v{version}-p2sh-multisig-followup',raw,version,prev),'valid':True,'events':events,'family':'p2sh-trials-followup'})
        # A two-input signature commits the ordered prevout vector, including the
        # unselected output. Reordering it changes both selected and aggregate data.
        lock = _push(good)+b'\xac'
        prev = [{'value':10000,'scriptPubKey':lock.hex()}, {'value':11000,'scriptPubKey':lock.hex()}]
        unsigned = _transaction(version,b'',second_input=True)
        digest = _digest(unsigned,version,1,prev)
        sig = _sign(bytes.fromhex(digest))+b'\x01'
        raw = _transaction(version,_push(sig),second_input=True)
        cases.append({'request':_request(f'v{version}-ordered-prevouts',raw,version,prev),'valid':True,
                      'events':_sig_events('lock',lock,34,1,sig,good,digest,True),'family':'ordered-prevouts'})
        # The same two-input bytes have a valid first input and an empty
        # unlocking program at the second, which fails CHECKSIG preflight.
        second = _request(f'v{version}-second-input-fails',raw,version,prev)
        second['inputIndex'] = 1
        cases.append({'request':second,'valid':False,'events':[],'failure':'underflow',
                      'family':'second-input-failure'})
        swapped = list(reversed(prev))
        cases.append({'request':_request(f'v{version}-reordered-prevouts',raw,version,swapped),'valid':False,
                      'events':_sig_events('lock',lock,34,1,sig,good,_digest(raw,version,1,swapped),False),
                      'family':'reordered-prevouts'})
        # Well-formed DER with R=S=0 is false for every dummy digest, including random ones.
        for suffix, outputs, label in ((4,1,'undefined'),(3,0,'single-missing')):
            lock = _push(good)+b'\xac\x91'
            prev = [{'value':10000,'scriptPubKey':lock.hex()}]
            sig = bytes.fromhex('3006020100020100')+bytes([suffix])
            raw = _transaction(version,_push(sig),outputs)
            cases.append({'request':_request(f'v{version}-{label}-not',raw,version,prev),'valid':True,
                          'events':_sig_events('lock',lock,34,1,sig,good,None,False),
                          'family':'normative-native-discrepancy','normativeFailure':label})
    # Amount and script substitutions are distinct source contexts, never claimed original prevouts.
    for original in list(cases):
        if original['family'] != 'permitted-tag' or not original['request']['id'].endswith('-01'): continue
        for field in ('value','scriptPubKey'):
            row = deepcopy(original); row['request']['id'] += '-substitute-'+field
            if field == 'value': row['request']['previousOutputs'][0]['value'] += 1
            else: row['request']['previousOutputs'][0]['scriptPubKey'] += '61'
            row['valid'] = False; row['family'] = 'previous-output-substitution'
            event = row['events'][-1]; event['result'] = False
            req = row['request']; ver = 5 if req['upgrade']=='nu5' else 6
            event['digest'] = _digest(bytes.fromhex(req['sourceHex']),ver,1,req['previousOutputs'])
            if field == 'scriptPubKey':
                for e in row['events']: e['program'] = req['previousOutputs'][0]['scriptPubKey']
            cases.append(row)
    return cases


def program_request(row: Json, expected: Json) -> Json:
    """Embed a schedule-free witness in the real transaction and callback route."""
    if row['inputIndex'] != 0 or row['results'] or expected['status'] in ('hashType', 'single'):
        raise ValueError('not an independent no-signature-schedule comparison')
    raw = _transaction(5, bytes.fromhex(row['unlock']), row['outputCount'],
                       lock_time=row['lockTime'], sequence=row['sequence'])
    previous = [{'value':10000, 'scriptPubKey':row['lock']}]
    return dict(request=_request('v5-program-' + row['id'], raw, 5, previous),
                valid=expected['status'] == 'ok', failure=expected['status'],
                events=expected['events'], family='native-program')


def refusal_requests() -> list[Json]:
    """Parent-policy mismatches, for comparison as operational refusals."""
    rows = []
    for case in fixture_requests():
        request = case['request']
        if request['id'] not in ('v5-tag-01','v6-tag-01'):
            continue
        changed = deepcopy(request)
        changed['id'] += '-wrong-parent-branch'
        changed['upgrade'] = 'nu6' if request['upgrade'] == 'nu5' else 'nu7'
        rows.append(changed)
    return rows


def compare_refusals(requests: list[Json], plain: Json, instrumented: Json, build_identity: Json) -> Json:
    """Require both separately built paths to reject a parent/encoded branch mismatch."""
    if plain['instrumented'] or not instrumented['instrumented'] or build_identity['binarySha256'] != instrumented['binarySha256']:
        raise ValueError('incorrect native routes or instrumentation identity')
    if len(requests) != len(plain['observations']) or len(requests) != len(instrumented['observations']):
        raise ValueError('refusal count differs')
    for request, a, b in zip(requests, plain['observations'], instrumented['observations'], strict=True):
        if a['request'] != request or b['request'] != request or a['response'] != b['response']:
            raise ValueError('refusal request or response differs')
        if a['response'] != {'id':request['id'],'status':'refused','error':'encoded branch differs from selected parent upgrade'}:
            raise ValueError('wrong parent branch was not rejected at the source boundary')
        if a['events'] or b['events']:
            raise ValueError('refused source unexpectedly reached interpreter')
    return {'status':'passed','requests':deepcopy(requests),'instrumentedBuild':deepcopy(build_identity)}


def original_request(block: bytes, occurrence: int, input_index: int, previous_outputs: list[Json], upgrade: str, *, id: str) -> Json:
    """Locate the selected original occurrence by parsing the supplied block itself."""
    observed = v6_reference.observe({'id':id,'mode':'block','bytes':block.hex(),'start':0,'limit':len(block)})
    if observed['status'] != 'ok': raise ValueError('original block did not parse')
    txs = observed['view']['transactions']
    if type(occurrence) is not int or not 0 <= occurrence < len(txs): raise ValueError('original occurrence outside block')
    selected = txs[occurrence]
    if selected['classification'] not in ('v4','v5','v6'): raise ValueError('outside Zebra Script overlap')
    start, stop = selected['location']
    return {'id':id,'sourceHex':block.hex(),'start':start,'limit':stop,'occurrence':occurrence,
            'inputIndex':input_index,'upgrade':upgrade,'previousOutputs':deepcopy(previous_outputs)}


def _identity(binary: Path) -> str:
    return hashlib.sha256(binary.read_bytes()).hexdigest()


def run_observations(binary: str | Path, requests: list[Json], *, trace: bool = False) -> Json:
    """Run each native request in isolation; a trace binary must be explicitly selected."""
    binary = Path(binary).resolve(strict=True)
    observations = []
    for request in requests:
        with tempfile.TemporaryDirectory(prefix='zpoon-script-trace-') as tmp:
            env = dict(__import__('os').environ)
            path = Path(tmp)/'trace.jsonl'
            if trace: env['ZPOON_SCRIPT_TRACE'] = str(path)
            else: env.pop('ZPOON_SCRIPT_TRACE',None)
            result = subprocess.run([str(binary)], input=json.dumps(request)+'\n', text=True,
                                    capture_output=True, check=True, env=env)
            lines = result.stdout.splitlines()
            if len(lines) != 1: raise ValueError('native observer returned wrong response count')
            row = json.loads(lines[0])
            events = [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []
            observations.append({'request':deepcopy(request),'response':row,'events':events})
    return {'binary':str(binary),'binarySha256':_identity(binary),'instrumented':trace,'observations':observations}


def compare(cases: list[Json], plain: Json, instrumented: Json, build_identity: Json) -> Json:
    """Compare independent expectations to distinct, source-identified native runs."""
    if plain['instrumented'] or not instrumented['instrumented']: raise ValueError('incorrect observation routes')
    if build_identity['binarySha256'] != instrumented['binarySha256']:
        raise ValueError('instrumented executable does not match build identity')
    if plain['binarySha256'] == instrumented['binarySha256']:
        raise ValueError('plain and instrumented executables are identical')
    if len(cases) != len(plain['observations']) or len(cases) != len(instrumented['observations']): raise ValueError('observation count differs')
    checked = []
    for case, a, b in zip(cases,plain['observations'],instrumented['observations'],strict=True):
        request = case['request']
        _strict_equal(a['request'], request, 'plain request occurrence')
        _strict_equal(b['request'], request, 'instrumented request occurrence')
        _strict_equal(a['response'], b['response'], request['id'] + ': native verdict/source')
        response = a['response']
        _strict_equal(response['id'], request['id'], 'native transaction identity')
        _strict_equal(response['valid'], case['valid'], 'native verdict: ' + request['id'])
        expected_source = {'start':request['start'],'stop':request['limit'],
                           'wireHex':request['sourceHex'][request['start']*2:request['limit']*2], 'occurrence':request['occurrence']}
        if response.get('status') != 'ok' or response.get('valid') != case['valid'] or response.get('source') != expected_source:
            raise ValueError(f"{request['id']}: native outcome/source differs")
        if response['previousOutputs'] != request['previousOutputs']: raise ValueError('ordered previous outputs differ')
        raw = bytes.fromhex(expected_source['wireHex'])
        version = int.from_bytes(raw[:4], 'little') & 0x7fffffff
        if version == 4:
            tx = zip243.parse_transaction(raw)
            selected = tx.inputs[request['inputIndex']]
            script = selected.script_sig
            branch = dict(BRANCHES)[request['upgrade']]
            if request['upgrade'] not in ('nu5','nu6','nu6_1','nu6_2','nu6_3'):
                raise ValueError('V4 outside Zebra Script overlap')
        else:
            ref = zip244_reference if version == 5 else zip229_reference
            tx = ref.parse(raw)
            selected = tx.inputs[request['inputIndex']]
            field = selected.script_sig_field
            width = 1 if field[0] < 253 else {253:3, 254:5, 255:9}[field[0]]
            script = field[width:]
            branch = int.from_bytes(tx.branch,'little')
        if (response.get('inputIndex') != request['inputIndex']
            or response.get('upgrade') != request['upgrade']
            or response.get('branch') != branch
            or response.get('unlock') != script.hex()
            or response.get('lock') != request['previousOutputs'][request['inputIndex']]['scriptPubKey']
            or response.get('lockTime') != int.from_bytes(tx.lock_time,'little')
            or response.get('sequence') != int.from_bytes(selected.sequence,'little')
            or response.get('outputCount') != len(tx.outputs)):
            raise ValueError(f"{request['id']}: native script or transaction context differs")
        got, want = b['events'], case['events']
        if len(got) != len(want): raise ValueError(f"{request['id']}: trace length differs: {got}")
        for actual, expected in zip(got,want,strict=True):
            expected = expected.copy()
            if expected.get('kind') == 'verify' and expected['digest'] is None:
                digest = actual.get('digest')
                if not isinstance(digest,str) or len(bytes.fromhex(digest)) != 32: raise ValueError('invalid native dummy digest')
                expected['digest'] = digest
            _strict_equal(actual, expected, request['id'] + ': native trace')
        checked.append({'id':request['id'],'family':case['family'],'response':response,'events':got})
    return {'status':'passed','plainBinarySha256':plain['binarySha256'],
            'instrumentedBinarySha256':instrumented['binarySha256'],
            'instrumentedBuild':deepcopy(build_identity),'cases':checked}


def compare_original(request: Json, expected_valid: bool, expected_events: list[Json],
                     plain: Json, instrumented: Json, build_identity: Json) -> Json:
    """Compare a caller's exact original-occurrence trace, checking every legal digest.

    ``request`` should be produced by :func:`original_request` with the actual
    resolver's ordered outputs. Digest checks use the independent ZIP constructors
    *after* observing the C++ operands, never to manufacture a native trace.
    """
    source = bytes.fromhex(request['sourceHex'])
    rebound = original_request(source, request['occurrence'], request['inputIndex'],
                               request['previousOutputs'], request['upgrade'], id=request['id'])
    if rebound != request:
        raise ValueError('request does not select the original block occurrence')
    result = compare([{'request':request, 'valid':expected_valid, 'events':expected_events,
                       'family':'original-corpus'}], plain, instrumented, build_identity)
    raw = source[request['start']:request['limit']]
    version = int.from_bytes(raw[:4], 'little') & 0x7fffffff
    for event in result['cases'][0]['events']:
        if event['kind'] == 'verify':
            try:
                if version == 4:
                    index = request['inputIndex']
                    ctx = zip243.transparent(dict(BRANCHES)[request['upgrade']], event['tag'], index,
                                             bytes.fromhex(event['program']), request['previousOutputs'][index]['value'])
                    digest = zip243.reference(raw, ctx)['digest']
                else:
                    digest = _digest(raw,version,event['tag'],request['previousOutputs'],request['inputIndex'])
            except (zip244_reference.ContextError, zip229_reference.ContextError) as error:
                raise ValueError('original C++ trace contains a prohibited digest request') from error
            if event['digest'] != digest:
                raise ValueError('native digest differs from original transaction and ordered prevouts')
    return result
